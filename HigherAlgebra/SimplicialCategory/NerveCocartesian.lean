module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import HigherAlgebra.SimplicialCategory.NerveToOrdinary
public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherAlgebra.SimplicialSet.KanSigmaPi
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
-- The isomorphism `coherentNerveOpIso` and the edge `CoherentNerveEdge.op` have no public formulas,
-- and `isCocartesianEdge_toNerve` needs their compatibility with simplicial functors.
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams

/-!
# CoCartesian edges of the nerve of a simplicial category over an ordinary category

Let `C` be a simplicial category whose mapping spaces are Kan complexes, and let `P` be a simplicial
functor from `C` to an ordinary category `E`. It gives the map `toNerve P` from the nerve of `C` to
the nerve of `E`.

Let `m` be a vertex of a mapping space from `A` to `B`. The predicate `IsDegreewiseCocartesian P m`
says that `m` has the universal property of a coCartesian morphism for the simplices of each degree
of the mapping spaces. Then the edge of the nerve given by `m` is coCartesian for `toNerve P`
(`isCocartesianLift_toNerve`).

For the proof we pass to the opposite categories and use the criterion for Cartesian edges of
coherent nerves. It asks for homotopy Cartesian squares of mapping spaces. By assumption the squares
are pullbacks. The mapping spaces of `E` are constant, and every map from a Kan complex to a
constant simplicial set is a Kan fibration. So the squares are homotopy Cartesian.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite
open HigherAlgebra.Quasicategory (EdgeOver IsCocartesianLift)
open HigherToposTheory.NativeCoherentOpposite (opHom)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra

namespace CoherentNerve

/-! ### Maps to constant simplicial sets -/

private theorem fibration_to_const {X : SSet.{u}} [X.KanComplex] {A : Type u}
    (g : X ⟶ (SimplicialObject.const (Type u)).obj A) : HomotopicalAlgebra.Fibration g := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {top bottom} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling top
  refine CommSq.HasLift.mk' ⟨l, hl.symm, ?_⟩
  -- maps from a simplex to a constant simplicial set are determined by their value at one vertex
  have h : Λ[n + 1, i].ι ≫ l ≫ g = Λ[n + 1, i].ι ≫ bottom := by
    rw [← sq.w, hl, Category.assoc]
  rw [SSet.stdSimplex.hom_to_const_eq bottom, SSet.stdSimplex.hom_to_const_eq (l ≫ g)] at h ⊢
  exact congrArg SSet.const (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌))
    (SSet.horn.distinguishedVertex i))

variable {E : Type u} [SmallCategory E]

/-- The mapping spaces of an ordinary category are constant. -/
private def homIso (x y : discreteSimplicialCategory (Cat.of E)) : (x ⟶[SSet.{u}] y) ≅
    (SimplicialObject.const (Type u)).obj ((show E from x) ⟶ (show E from y)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun k ↦
    ConcreteCategory.hom_ext _ _ fun f ↦ discreteSimplicialHom_restrict (C := Cat.of E) k f

private theorem kanComplex_hom (x y : discreteSimplicialCategory (Cat.of E)) :
    (x ⟶[SSet.{u}] y).KanComplex :=
  SSet.KanComplex.of_bijective (fun _ ↦ (homIso x y).inv.app _)
    (fun _ ↦ ConcreteCategory.bijective_of_isIso _)
    (fun s f ↦ NatTrans.naturality_apply (homIso x y).inv s f)
    (kanComplex_const ((show E from x) ⟶ (show E from y)))

private theorem fibration_to_hom {X : SSet.{u}} [X.KanComplex]
    {x y : discreteSimplicialCategory (Cat.of E)} (g : X ⟶ (x ⟶[SSet.{u}] y)) :
    HomotopicalAlgebra.Fibration g := by
  have h := fibration_to_const (g ≫ (homIso x y).hom)
  have : HomotopicalAlgebra.Fibration (homIso x y).inv :=
    (HomotopicalAlgebra.fibration_iff _).2 ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
  have e : g = (g ≫ (homIso x y).hom) ≫ (homIso x y).inv := by simp
  rw [e]
  infer_instance

/-! ### The universal property in each degree -/

variable {C : SmallSimplicialCategory.{u}} (P : C ⟶ discreteSimplicialCategory (Cat.of E))

/-- Composition of simplices of mapping spaces of the same degree. -/
abbrev comp {A B D : C} {n : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{u}] B).obj n)
    (g : (B ⟶[SSet.{u}] D).obj n) : (A ⟶[SSet.{u}] D).obj n :=
  (eComp SSet.{u} A B D).app n (f, g)

/-- The degenerate simplex of degree `n` on a vertex `m`. -/
abbrev constSimplex {K : SSet.{u}} (m : K _⦋0⦌) (n : SimplexCategoryᵒᵖ) : K.obj n :=
  K.map (n.unop.const ⦋0⦌ 0).op m

/-- The vertex `m` of a mapping space from `A` to `B` has the universal property of a coCartesian
morphism for the simplices of each degree. -/
def IsDegreewiseCocartesian {A B : C} (m : (A ⟶[SSet.{u}] B) _⦋0⦌) : Prop :=
  ∀ (D : C) (n : SimplexCategoryᵒᵖ) (g : baseObj P B ⟶ baseObj P D) (ψ : (A ⟶[SSet.{u}] D).obj n),
    baseMap P ψ = baseMap P m ≫ g →
      ∃! χ : (B ⟶[SSet.{u}] D).obj n, baseMap P χ = g ∧ comp (constSimplex m n) χ = ψ

variable {P}

private theorem isPullback_of_isDegreewiseCocartesian {A B : C} {m : (A ⟶[SSet.{u}] B) _⦋0⦌}
    (h : IsDegreewiseCocartesian P m) (D : C) :
    let l := (A ⟶[SSet.{u}] B).unitHomEquiv.symm m
    IsPullback (enrichedHomPostcompose (C := NativeCoherentOpposite.O C) (op D) (b := op B)
        (c := op A) l)
      ((opHom P).map (op D) (op B)) ((opHom P).map (op D) (op A))
      (enrichedHomPostcompose ((opHom P).obj (op D)) (l ≫ (opHom P).map (op B) (op A))) := by
  intro l
  have sq := enrichedHomPostcompose_commSq (C := NativeCoherentOpposite.O C) (opHom P) (op D)
    (b := op B) (c := op A) l
  have h1 (n : SimplexCategoryᵒᵖ) (g : (B ⟶[SSet.{u}] D).obj n) :
      (enrichedHomPostcompose (C := NativeCoherentOpposite.O C) (op D) (b := op B)
        (c := op A) l).app n g = comp (constSimplex m n) g :=
    (congrArg (fun k : (B ⟶[SSet.{u}] D) ⟶ (A ⟶[SSet.{u}] D) ↦ k.app n g)
      (enrichedHomPostcompose_formula (C := NativeCoherentOpposite.O C) (op D) (b := op B)
        (c := op A) l)).trans rfl
  have h2 (n : SimplexCategoryᵒᵖ) (g : baseObj P B ⟶ baseObj P D) :
      (enrichedHomPostcompose ((opHom P).obj (op D))
        (l ≫ (opHom P).map (op B) (op A))).app n g = baseMap P m ≫ g := by
    refine (congrArg (fun k : (P.obj B ⟶[SSet.{u}] P.obj D) ⟶ (P.obj A ⟶[SSet.{u}] P.obj D) ↦
      k.app n g) (enrichedHomPostcompose_formula ((opHom P).obj (op D))
        (l ≫ (opHom P).map (op B) (op A)))).trans ?_
    exact congrArg (· ≫ g) (baseMap_map P (n.unop.const ⦋0⦌ 0).op m)
  refine IsPullback.of_forall_isPullback_app fun n ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app sq.w _, fun χ χ' h' ↦ ?_, fun ψ g h' ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := h'
    have w := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) χ'
    refine (h D n (baseMap P χ') (comp (constSimplex m n) χ') ?_).unique
      ⟨h₂, (h1 n χ).symm.trans (h₁.trans (h1 n χ'))⟩ ⟨rfl, rfl⟩
    exact (congrArg (baseMap P) (h1 n χ')).symm.trans (w.trans (h2 n _))
  · obtain ⟨χ, ⟨h4, h5⟩, -⟩ := h D n g ψ (h'.trans (h2 n g))
    exact ⟨χ, (h1 n χ).trans h5, h4⟩

/-- If the mapping spaces of `C` are Kan complexes and a vertex `m` of a mapping space has the
universal property in each degree, then the edge of the nerve given by `m` is coCartesian. -/
theorem isCocartesianEdge_toNerve (hC : ∀ A B : C, (A ⟶[SSet.{u}] B).KanComplex) {A B : C}
    (e : CoherentNerveEdge A B)
    (h : IsDegreewiseCocartesian P (coherentNerveEdgeEquiv A B e)) :
    IsCocartesianEdge (toNerve P) e.val := by
  let l := (A ⟶[SSet.{u}] B).unitHomEquiv.symm (coherentNerveEdgeEquiv A B e)
  have h1 : e.op = coherentNerveEdgeOfPoint (C := NativeCoherentOpposite.O C) (b := op B)
      (c := op A) l := by
    refine Eq.trans ?_ (coherentNerveEdgeOfPoint_eq (C := NativeCoherentOpposite.O C) (b := op B)
      (c := op A) l).symm
    refine (Equiv.eq_symm_apply _).2 ((coherentNerveEdgeEquiv_op e).trans ?_)
    exact (Equiv.apply_symm_apply (A ⟶[SSet.{u}] B).unitHomEquiv _).symm
  have hF (x y : NativeCoherentOpposite.O C) :
      HomotopicalAlgebra.Fibration ((opHom P).map x y) :=
    have : (y.unop ⟶[SSet.{u}] x.unop).KanComplex := hC y.unop x.unop
    fibration_to_hom (P.map y.unop x.unop)
  have h2 : IsCartesianEdge (simplicialNerveFunctor.map (opHom P)) e.op.val := by
    rw [h1]
    refine (isPCartesianEdge_coherentNerveEdgeOfPoint_iff (opHom P)
      (fun x y ↦ hC y.unop x.unop) (fun x y ↦ kanComplex_hom y.unop x.unop) hF
      (b := op B) (c := op A) l).2 fun D ↦ ?_
    have := hF D (op A)
    exact isHomotopyCartesian_of_isPullback (isPullback_of_isDegreewiseCocartesian h D.unop)
  have natural : SSet.opFunctor.map (simplicialNerveFunctor.map P) ≫ (coherentNerveOpIso _).hom =
      (coherentNerveOpIso C).hom ≫ simplicialNerveFunctor.map (opHom P) := rfl
  have hp : SSet.opFunctor.map (toNerve P) = (coherentNerveOpIso C).hom ≫
      simplicialNerveFunctor.map (opHom P) ≫ (coherentNerveOpIso _).inv ≫
        SSet.opFunctor.map (discreteSimplicialNerveIso E).inv := by
    rw [← reassoc_of% natural, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  unfold IsCocartesianEdge
  rw [hp]
  exact isCartesianEdge_comp _ _ _ (isCartesianEdge_of_isIso _ _)
    (isCartesianEdge_comp _ _ _ h2 (isCartesianEdge_of_isIso _ _))

/-- The vertex of a mapping space given by an edge of the nerve. -/
noncomputable abbrev edgeMap {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} (e : SSet.Edge x y) :
    (coherentNerveVertexEquiv C x ⟶[SSet.{u}] coherentNerveVertexEquiv C y) _⦋0⦌ :=
  coherentNerveEdgeEquiv _ _ e.toCoherentNerveEdge

variable (P) in
/-- An edge of the nerve lies over the morphism of `E` under its vertex of the mapping space. -/
theorem edgeOver_toNerve_iff {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} (e : SSet.Edge x y)
    {M N : E} (f : M ⟶ N) : EdgeOver (toNerve P) e f ↔
      ComposableArrows.mk₁ (baseMap P (edgeMap e)) = ComposableArrows.mk₁ f := by
  have h := toNerve_app_yonedaEquiv P e.toCoherentNerveEdge
  have h' : SSet.yonedaEquiv e.toCoherentNerveEdge.val = e.edge := Equiv.apply_symm_apply _ _
  rw [h'] at h
  exact iff_of_eq (congrArg (· = ComposableArrows.mk₁ f) h)

/-- If the mapping spaces of `C` are Kan complexes, then an edge of the nerve is a coCartesian lift
of `f` if its vertex of the mapping space lies over `f` and has the universal property in each
degree. -/
theorem isCocartesianLift_toNerve (hC : ∀ A B : C, (A ⟶[SSet.{u}] B).KanComplex)
    {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} (e : SSet.Edge x y) {M N : E} {f : M ⟶ N}
    (hf : ComposableArrows.mk₁ (baseMap P (edgeMap e)) = ComposableArrows.mk₁ f)
    (h : IsDegreewiseCocartesian P (edgeMap e)) : IsCocartesianLift (toNerve P) e f :=
  ⟨(edgeOver_toNerve_iff P e f).2 hf, isCocartesianEdge_toNerve hC e.toCoherentNerveEdge h⟩

end CoherentNerve

end HigherAlgebra
