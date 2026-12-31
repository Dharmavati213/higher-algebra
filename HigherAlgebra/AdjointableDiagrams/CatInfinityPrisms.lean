module

public import HigherAlgebra.AdjointableDiagrams.DiagramSubcategories
public import HigherAlgebra.Quasicategories.AdjointableSquarePasting
public import HigherAlgebra.SimplicialCategory.NerveLowSimplices
import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.SimplicialSubcategoryNerve
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
-- The interval path that belongs to a triangle of a coherent nerve is not exposed.
import all HigherToposTheory.Chapter4.IdempotentCoherence

/-!
# Squares and prisms of ∞-categories

The simplices of `Cat∞` are simplices of a coherent nerve. We describe the simplices of dimension
2 and 3, and the squares and prisms, by functors and homotopies.

* Every 2-simplex comes from three functors and one homotopy, which are unique and which consist of
  equivalences (`exists_isTriangle`, `IsTriangle.sigma_eq`, `IsTriangle.isIso_natTransHom`).
* The four homotopies of a 3-simplex satisfy one equation for every object
  (`IsTriangle.homMk_comp_eq_of_tetrahedron`).
* Every square is represented by a unique square of functors that commutes up to an isomorphism
  (`exists_represents`, `Represents.sigma_eq`).
* The third square of a prism `Δ[1] ⊗ Δ[2] ⟶ Cat∞` is the composite of the other two squares, up to
  isomorphisms between the vertical functors (`exists_prism`).

A simplex of the mapping space from `C` to `D` acts on simplices of `C`. The equation for a
3-simplex is the image of the two chains `{0, 3} ⊆ {0, 1, 3} ⊆ {0, 1, 2, 3}` and
`{0, 3} ⊆ {0, 2, 3} ⊆ {0, 1, 2, 3}` of paths from `0` to `3` under this action. The equation for a
prism is the combination of the equations of its three 3-simplices.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory.catInfinity (homInclusion homVertexEquiv)
open HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

attribute [local instance] quasicategory_coe

variable {C D E : SmallQuasicategory.{u}} {n m : SimplexCategoryᵒᵖ}

/-- The evaluation of the mapping space from `C` to `D` at `C`. -/
private noncomputable def actMap (C D : SmallQuasicategory.{u}) :
    catInfinity.lift C ⊗ (C ⟶[SSet.{u + 1}] D) ⟶ catInfinity.lift D :=
  catInfinity.lift C ◁ homInclusion C D ≫ (ihom.ev (catInfinity.lift C)).app (catInfinity.lift D)

/-- The value of a simplex of the mapping space from `C` to `D` at a simplex of `C`. -/
private noncomputable def act (a : (C ⟶[SSet.{u + 1}] D).obj n) (x : C.1.obj n) : D.1.obj n :=
  ((actMap C D).app n (ULift.up x, a)).down

private theorem map_act (θ : n ⟶ m) (a : (C ⟶[SSet.{u + 1}] D).obj n) (x : C.1.obj n) :
    D.1.map θ (act a x) = act ((C ⟶[SSet.{u + 1}] D).map θ a) (C.1.map θ x) :=
  congrArg ULift.down (NatTrans.naturality_apply (actMap C D) θ
    ((ULift.up x, a) : (catInfinity.lift C ⊗ (C ⟶[SSet.{u + 1}] D)).obj n)).symm

private theorem act_eComp (a : (C ⟶[SSet.{u + 1}] D).obj n) (b : (D ⟶[SSet.{u + 1}] E).obj n)
    (x : C.1.obj n) :
    act ((eComp SSet.{u + 1} C D E).app n (a, b)) x = act b (act a x) := by
  have h : catInfinity.lift C ◁ eComp SSet.{u + 1} C D E ≫ actMap C E =
      (α_ _ _ _).inv ≫ actMap C D ▷ _ ≫ actMap D E := by
    simp only [actMap]
    rw [← whiskerLeft_comp_assoc, catInfinity.eComp_homInclusion, whiskerLeft_comp_assoc,
      ← uncurry_eq, MonoidalClosed.comp, uncurry_curry, compTranspose]
    simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_middle_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    rfl
  exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h n)
    ((ULift.up x, (a, b)) : (catInfinity.lift C ⊗ (_ ⊗ _)).obj n))

private theorem act_vertex (f : C.1 ⟶ D.1) (x : C.1.obj n) :
    act ((C ⟶[SSet.{u + 1}] D).map (n.unop.const ⦋0⦌ 0).op ((homVertexEquiv C D).symm f)) x =
      f.app n x := by
  have h : (homInclusion C D).app n ((C ⟶[SSet.{u + 1}] D).map (n.unop.const ⦋0⦌ 0).op
      ((homVertexEquiv C D).symm f)) =
      (curry' ((SSet.uliftFunctor.{u + 1, u}).map f)).app n PUnit.unit := by
    rw [NatTrans.naturality_apply, catInfinity.homInclusion_app_vertex, Equiv.apply_symm_apply]
    exact (NatTrans.naturality_apply (curry' ((SSet.uliftFunctor.{u + 1, u}).map f))
      (n.unop.const ⦋0⦌ 0).op PUnit.unit).symm
  have h' : catInfinity.lift C ◁ curry' ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
      (ihom.ev (catInfinity.lift C)).app (catInfinity.lift D) =
      (ρ_ _).hom ≫ (SSet.uliftFunctor.{u + 1, u}).map f := by
    rw [← uncurry_eq, curry', uncurry_curry]
  refine (congrArg (fun a ↦ (((ihom.ev (catInfinity.lift C)).app (catInfinity.lift D)).app n
    ((ULift.up x, a) : (catInfinity.lift C ⊗ catInfinity.funSpace C D).obj n)).down) h).trans ?_
  exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h' n)
    ((ULift.up x, PUnit.unit) : (catInfinity.lift C ⊗ 𝟙_ _).obj n))

open HigherAlgebra.CoherentNerve

/-- An edge of `Cat∞` determines its source, its target and its functor. -/
theorem edgeEquiv_symm_injective {C' D' : SmallQuasicategory.{u}} {f : C.1 ⟶ D.1}
    {f' : C'.1 ⟶ D'.1}
    (h : ((catInfinity.edgeEquiv C D).symm f).val = ((catInfinity.edgeEquiv C' D').symm f').val) :
    (⟨C, D, f⟩ : Σ C D : SmallQuasicategory.{u}, C.1 ⟶ D.1) = ⟨C', D', f'⟩ := by
  obtain ⟨e, he⟩ := (catInfinity.edgeEquiv C D).surjective f
  obtain ⟨e', he'⟩ := (catInfinity.edgeEquiv C' D').surjective f'
  subst he he'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  obtain ⟨e, h₀, h₁⟩ := e
  obtain ⟨e', h₀', h₁'⟩ := e'
  obtain rfl : e = e' := h
  dsimp only at h₀ h₁ h₀' h₁'
  obtain rfl := h₀.symm.trans h₀'
  obtain rfl := h₁.symm.trans h₁'
  rfl

/-- The path of a triangle of `Cat∞` in the mapping space is the edge `filler`. -/
private theorem trianglePath_eq (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    SSet.yonedaEquiv (coherentNerveTrianglePath τ) = filler (SSet.yonedaEquiv τ) := by
  unfold coherentNerveTrianglePath
  refine (SSet.yonedaEquiv_comp _ _).trans (congrArg _ ?_)
  exact nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun i ↦ by
    fin_cases i <;> rfl)

/-- The interior edge of a 2-simplex of `Cat∞` is the edge `filler` of the coherent nerve. -/
theorem twoSimplexEquiv_edge_heq_filler {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1} {k : C₀.1 ⟶ C₂.1}
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) (hf hg hk) :
    (catInfinity.twoSimplexEquiv (f := f) (g := g) (h := k) ((boundary 2).ι ≫ τ) hf hg hk
      ⟨τ, rfl⟩).edge ≍ filler (SSet.yonedaEquiv τ) := by
  refine (catInfinity.twoSimplexEquiv_apply_edge_heq _ hf hg hk ⟨τ, rfl⟩).trans ?_
  obtain ⟨h, h'⟩ := coherentNerveTriangleEdge_path ((boundary 2).ι ≫ τ) ⟨τ, rfl⟩
  have h₁ : (coherentNerveTriangleEdge ((boundary 2).ι ≫ τ) ⟨τ, rfl⟩).edge =
      SSet.yonedaEquiv (simplicialIntervalCubeIso.hom ≫
        (CoherentNerveBoundaryFillers.fillerEquiv ((boundary 2).ι ≫ τ) ⟨τ, rfl⟩).val) := by
    rw [CoherentNerveBoundaryFillers.fillerEquiv_apply]
    rfl
  rw [← h₁, ← trianglePath_eq]
  have key : ∀ {X Y : SSet.{u + 1}} (e : X = Y) (a : Δ[1] ⟶ X) (b : Δ[1] ⟶ Y),
      b = a ≫ eqToHom e → SSet.yonedaEquiv b ≍ SSet.yonedaEquiv a := by
    rintro X _ rfl a b rfl
    rw [eqToHom_refl, Category.comp_id]
  refine HEq.trans ?_ (key h _ _ h')
  rw [Equiv.apply_symm_apply]

open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open SSet.HomotopyCategory (homMk mk homMk_comp_homMk homMk_id)
open HigherAlgebra.Quasicategory (nonempty_compStruct_iff)

private theorem homEdge_edge {K Y : SSet.{u}} {f g : K ⟶ Y} (H : SSet.Homotopy f g) (x : K _⦋0⦌) :
    (homEdge H x).edge = H.h.app (op ⦋1⦌) (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
      SSet.yonedaEquiv (𝟙 _)) :=
  (SSet.yonedaEquiv.symm_apply_eq.1 (homEdge_yoneda H x)).trans rfl

private theorem act_of_homInclusion_eq {a : (C ⟶[SSet.{u + 1}] D).obj n}
    {φ : ((ihom C.1).obj D.1).obj n}
    (h : (homInclusion C D).app n a =
      (simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app n (ULift.up φ)) (x : C.1.obj n) :
    act a x = ((ihom.ev C.1).app D.1).app n (x, φ) := by
  have h' : catInfinity.lift C ◁ simplicialULiftExpComparison.{u, u + 1} C.1 D.1 ≫
      (ihom.ev (catInfinity.lift C)).app (catInfinity.lift D) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} C.1 ((ihom C.1).obj D.1) ≫
        SSet.uliftFunctor.{u + 1, u}.map ((ihom.ev C.1).app D.1) := by
    rw [← uncurry_eq, simplicialULiftExpComparison, uncurry_curry]
  let z : (catInfinity.lift C ⊗ SSet.uliftFunctor.{u + 1, u}.obj ((ihom C.1).obj D.1)).obj n :=
    (ULift.up x, ULift.up φ)
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h' n) z
  refine (congrArg (fun a ↦ (((ihom.ev (catInfinity.lift C)).app (catInfinity.lift D)).app n
    ((ULift.up x, a) : (catInfinity.lift C ⊗ catInfinity.funSpace C D).obj n)).down) h).trans ?_
  refine congrArg ULift.down (h₂.trans (congrArg
    ((SSet.uliftFunctor.{u + 1, u}.map ((ihom.ev C.1).app D.1)).app n)
      (a₂ := ULift.up ((x, φ) : (C.1 ⊗ (ihom C.1).obj D.1).obj n)) (ULift.ext (Prod.ext ?_ ?_))))
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_fst SSet.uliftFunctor.{u + 1, u} C.1 ((ihom C.1).obj D.1)) n) z)
  · exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Functor.Monoidal.μ_snd SSet.uliftFunctor.{u + 1, u} C.1 ((ihom C.1).obj D.1)) n) z)

private theorem act_eq_homEdge {t : (C ⟶[SSet.{u + 1}] D) _⦋1⦌} {k l : C.1 ⟶ D.1}
    {h : SSet.Homotopy k l} (H : (homInclusion C D).app (op ⦋1⦌) t =
      (simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (curry h.h)))) (x : C.1 _⦋0⦌) :
    act t (C.1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = (homEdge h x).edge := by
  rw [act_of_homInclusion_eq H, homEdge_edge]
  let z : (C.1 ⊗ Δ[1]) _⦋1⦌ := (C.1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
    SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app ((uncurry_eq (curry h.h)).symm.trans
    (uncurry_curry h.h)) (op ⦋1⦌)) z
  refine Eq.trans ?_ h'
  rfl

/-- The functor that belongs to an edge of a simplex of `Cat∞` is the vertex `arrow` of the mapping
space. -/
theorem heq_arrow_of_edgeEquiv_symm {l : ℕ} (s : catInfinity.{u} _⦋l⦌) (θ : ⦋1⦌ ⟶ ⦋l⦌)
    {e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C.1 ⟶ D.1}
    (he : e = ((catInfinity.edgeEquiv C D).symm f).val)
    (hs : SSet.yonedaEquiv e = catInfinity.{u}.map θ.op s) :
    C = obj s (θ.toOrderHom 0) ∧ D = obj s (θ.toOrderHom 1) ∧
      (homVertexEquiv C D).symm f ≍
        arrow s (θ.toOrderHom 0) (θ.toOrderHom 1) (θ.toOrderHom.monotone (by decide)) := by
  obtain ⟨e', h₁, h₂⟩ := exists_coherentNerveEdge_of_simplex s θ
  have h₃ : ((catInfinity.edgeEquiv C D).symm f).val =
      ((catInfinity.edgeEquiv _ _).symm (catInfinity.edgeEquiv _ _ e')).val := by
    rw [Equiv.symm_apply_apply, h₁, ← he, ← hs, Equiv.symm_apply_apply]
  have h₄ := edgeEquiv_symm_injective h₃
  have key : ∀ {C D C' D' : SmallQuasicategory.{u}} {f : C.1 ⟶ D.1} {f' : C'.1 ⟶ D'.1},
      (⟨C, D, f⟩ : Σ C D : SmallQuasicategory.{u}, C.1 ⟶ D.1) = ⟨C', D', f'⟩ →
        C = C' ∧ D = D' ∧ (homVertexEquiv C D).symm f ≍ (homVertexEquiv C' D').symm f' := by
    intro C D C' D' f f' h
    cases h
    exact ⟨rfl, rfl, HEq.rfl⟩
  obtain ⟨h₅, h₆, h₇⟩ := key h₄
  refine ⟨h₅, h₆, h₇.trans (heq_of_eq ?_)⟩
  exact (Equiv.symm_apply_eq _).2 (congrArg (homVertexEquiv _ _) h₂)

private theorem IsTriangle.exists_filler {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    {k : C₀.1 ⟶ C₂.1} {h : SSet.Homotopy k (f ≫ g)} (H : IsTriangle τ f g k h)
    {s : catInfinity.{u} _⦋2⦌} (hs : SSet.yonedaEquiv τ = s) :
    C₀ = obj s 0 ∧ C₁ = obj s 1 ∧ C₂ = obj s 2 ∧
      (homVertexEquiv C₀ C₁).symm f ≍ arrow s 0 1 (by decide) ∧
      (homVertexEquiv C₁ C₂).symm g ≍ arrow s 1 2 (by decide) ∧
      (homVertexEquiv C₀ C₂).symm k ≍ arrow s 0 2 (by decide) ∧
      ∃ t : (C₀ ⟶[SSet.{u + 1}] C₂) _⦋1⦌, t ≍ filler s ∧ ∀ x : C₀.1 _⦋0⦌,
        act t (C₀.1.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = (homEdge h x).edge := by
  subst hs
  obtain ⟨hf, hg, hk, H⟩ := H
  have hι (i : Fin 3) : SSet.yonedaEquiv (boundary.ι i ≫ (boundary 2).ι ≫ τ) =
      catInfinity.{u}.map (SimplexCategory.δ i).op (SSet.yonedaEquiv τ) := by
    rw [← Category.assoc, boundary.ι_ι]
    exact (SSet.yonedaEquiv_naturality _ _).symm
  obtain ⟨h₀, h₁, hf'⟩ := heq_arrow_of_edgeEquiv_symm _ _ hf (hι 2)
  obtain ⟨-, h₂, hg'⟩ := heq_arrow_of_edgeEquiv_symm _ _ hg (hι 0)
  obtain ⟨-, -, hk'⟩ := heq_arrow_of_edgeEquiv_symm _ _ hk (hι 1)
  refine ⟨h₀, h₁, h₂, hf', hg', hk', _, twoSimplexEquiv_edge_heq_filler τ hf hg hk, fun x ↦ ?_⟩
  exact act_eq_homEdge H x

private abbrev Th (l : ℕ) := SimplicialThickening (ULift.{u + 1} (Fin (l + 1)))

private abbrev nd {l : ℕ} (i : Fin (l + 1)) : Th.{u} l := ⟨⟨i⟩⟩

private theorem map_comp_app {l : ℕ} (s : catInfinity.{u} _⦋l⦌) {x y z : Th.{u} l}
    (p : (nerve (x ⟶ y)).obj n) (q : (nerve (y ⟶ z)).obj n) :
    (s.map x z).app n ((eComp SSet.{u + 1} x y z).app n (p, q)) =
      (eComp SSet.{u + 1} _ _ _).app n ((s.map x y).app n p, (s.map y z).app n q) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (s.map_comp x y z) n)
    ((p, q) : ((x ⟶[SSet.{u + 1}] y) ⊗ (y ⟶[SSet.{u + 1}] z)).obj n)

/-- The value of a chain of paths. -/
private noncomputable def val {l : ℕ} (s : catInfinity.{u} _⦋l⦌) {i j : Fin (l + 1)}
    (p : (nerve (nd.{u} i ⟶ nd j)).obj n) (x : (obj s i).1 _⦋0⦌) : (obj s j).1.obj n :=
  act ((s.map (nd i) (nd j)).app n p) ((obj s i).1.map (n.unop.const ⦋0⦌ 0).op x)

private theorem map_val {l : ℕ} (s : catInfinity.{u} _⦋l⦌) {i j : Fin (l + 1)}
    (p : (nerve (nd.{u} i ⟶ nd j)).obj n) (x : (obj s i).1 _⦋0⦌) (θ : n ⟶ m) :
    (obj s j).1.map θ (val s p x) = val s ((nerve (nd.{u} i ⟶ nd j)).map θ p) x := by
  refine (map_act (C := obj s i) (D := obj s j) θ _ _).trans
    (congrArg₂ act (NatTrans.naturality_apply (s.map (nd i) (nd j)) θ p).symm ?_)
  exact (Functor.map_comp_apply (obj s i).1 _ _ x).symm

private theorem val_comp {l : ℕ} (s : catInfinity.{u} _⦋l⦌) {i j k : Fin (l + 1)}
    (p : (nerve (nd.{u} i ⟶ nd j)).obj n) (q : (nerve (nd.{u} j ⟶ nd k)).obj n)
    (x : (obj s i).1 _⦋0⦌) :
    val s ((eComp SSet.{u + 1} (nd.{u} i) (nd j) (nd k)).app n (p, q)) x =
      act ((s.map (nd j) (nd k)).app n q) (val s p x) := by
  refine Eq.trans (congrArg (act · _) (map_comp_app s p q)) (act_eComp _ _ _)

/-- The inclusion of the path from `i` to `k` into the path through `j`. -/
private abbrev detour {l : ℕ} (i j k : Fin (l + 1)) (h : i ≤ j) (h' : j ≤ k) :
    path.{u + 1} i k (h.trans h') ⟶ path i j h ≫ path j k h' :=
  InducedCategory.homMk (homOfLE (by rintro _ (rfl | rfl) <;>
    simp [path, SimplicialThickening.comp_I, thickeningEndpointPath]))

private theorem filler_map {l : ℕ} (s : catInfinity.{u} _⦋l⦌) (θ : ⦋2⦌ ⟶ ⦋l⦌) :
    filler (catInfinity.{u}.map θ.op s) =
      (s.map (nd (θ.toOrderHom 0)) (nd (θ.toOrderHom 2))).app (op ⦋1⦌) (ComposableArrows.mk₁
        (detour (θ.toOrderHom 0) (θ.toOrderHom 1) (θ.toOrderHom 2)
          (θ.toOrderHom.monotone (by decide)) (θ.toOrderHom.monotone (by decide)))) := by
  refine congrArg ((s.map (nd (θ.toOrderHom 0)) (nd (θ.toOrderHom 2))).app (op ⦋1⦌)) ?_
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun i ↦ ?_)
  fin_cases i
  · refine SimplicialThickening.Path.ext ?_
    change (fun a : ULift.{u + 1} (Fin 3) ↦ (⟨θ.toOrderHom a.down⟩ : ULift.{u + 1} (Fin (l + 1))))
      '' {⟨0⟩, ⟨2⟩} = {⟨θ.toOrderHom 0⟩, ⟨θ.toOrderHom 2⟩}
    simp only [Set.image_insert_eq, Set.image_singleton]
  · refine SimplicialThickening.Path.ext ?_
    change (fun a : ULift.{u + 1} (Fin 3) ↦ (⟨θ.toOrderHom a.down⟩ : ULift.{u + 1} (Fin (l + 1))))
      '' ({⟨0⟩, ⟨1⟩} ∪ {⟨1⟩, ⟨2⟩}) = {⟨θ.toOrderHom 0⟩, ⟨θ.toOrderHom 1⟩} ∪
        {⟨θ.toOrderHom 1⟩, ⟨θ.toOrderHom 2⟩}
    simp only [Set.image_insert_eq, Set.image_singleton, Set.image_union]

private theorem arrow_map {l l' : ℕ} (s : catInfinity.{u} _⦋l⦌) (θ : ⦋l'⦌ ⟶ ⦋l⦌)
    (i j : Fin (l' + 1)) (h : i ≤ j) :
    arrow (catInfinity.{u}.map θ.op s) i j h =
      arrow s (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) := by
  refine congrArg ((s.map (nd (θ.toOrderHom i)) (nd (θ.toOrderHom j))).app (op ⦋0⦌)) ?_
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun a ↦ ?_)
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine SimplicialThickening.Path.ext ?_
  change (fun a : ULift.{u + 1} (Fin (l' + 1)) ↦
    (⟨θ.toOrderHom a.down⟩ : ULift.{u + 1} (Fin (l + 1)))) '' {⟨i⟩, ⟨j⟩} =
      {⟨θ.toOrderHom i⟩, ⟨θ.toOrderHom j⟩}
  simp only [Set.image_insert_eq, Set.image_singleton]

/-- The inclusion of the path from `0` to `3` through `1` into the longest path. -/
private abbrev detour₁ : path.{u + 1} (n := 3) 0 1 (by decide) ≫ path 1 3 (by decide) ⟶
    path 0 1 (by decide) ≫ path 1 2 (by decide) ≫ path 2 3 (by decide) :=
  InducedCategory.homMk (homOfLE (by
    simp only [SimplicialThickening.comp_I]
    exact Set.union_subset_union_right _ (leOfHom (detour 1 2 3 _ _).hom)))

/-- The inclusion of the path from `0` to `3` through `2` into the longest path. -/
private abbrev detour₂ : path.{u + 1} (n := 3) 0 2 (by decide) ≫ path 2 3 (by decide) ⟶
    path 0 1 (by decide) ≫ path 1 2 (by decide) ≫ path 2 3 (by decide) :=
  InducedCategory.homMk (homOfLE (by
    simp only [SimplicialThickening.comp_I, ← Set.union_assoc]
    exact Set.union_subset_union_left _ (leOfHom (detour 0 1 2 _ _).hom)))

private theorem homMk_comp_eq {X : SSet.{u}} {a b b' c : X _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {f' : Edge a b'} {g' : Edge b' c} (A B : X _⦋2⦌) (h : X.δ 1 A = X.δ 1 B)
    (h₂ : X.δ 2 A = f.edge) (h₀ : X.δ 0 A = g.edge) (h₂' : X.δ 2 B = f'.edge)
    (h₀' : X.δ 0 B = g'.edge) : homMk f ≫ homMk g = homMk f' ≫ homMk g' := by
  let e : Edge a c := Edge.mk (X.δ 1 A)
    (by
      rw [← f.src_eq, ← h₂]
      exact (ConcreteCategory.congr_hom (X.δ_comp_δ (i := 1) (j := 1) le_rfl) A).symm)
    (by
      rw [← g.tgt_eq, ← h₀]
      exact ConcreteCategory.congr_hom (X.δ_comp_δ (i := 0) (j := 0) le_rfl) A)
  rw [homMk_comp_homMk (e₀₂ := e) (Edge.CompStruct.mk A h₂ h₀ rfl),
    homMk_comp_homMk (e₀₂ := e) (Edge.CompStruct.mk B h₂' h₀' h.symm)]

private theorem val_const {l : ℕ} (s : catInfinity.{u} _⦋l⦌) {i j : Fin (l + 1)} (h : i ≤ j)
    (h' : ∀ k, i < k → ¬ k < j) (p : (nerve (nd.{u} i ⟶ nd j)).obj n) (y : (obj s i).1.obj n)
    {f : (obj s i).1 ⟶ (obj s j).1} (hf : (homVertexEquiv _ _).symm f = arrow s i j h) :
    act ((s.map (nd i) (nd j)).app n p) y = f.app n y := by
  refine Eq.trans (congrArg (act · y) ((map_app_eq_arrow s h h' p).trans ?_)) (act_vertex f y)
  rw [hf]
  rfl

private theorem nerve_ext {l k : ℕ} {i j : Fin (l + 1)} {p q : (nerve (nd.{u} i ⟶ nd j)) _⦋k⦌}
    (h : ∀ a, p.obj a = q.obj a) : p = q :=
  nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext h)

private theorem val_comp_left {l : ℕ} (s : catInfinity.{u} _⦋l⦌) {i j k : Fin (l + 1)}
    (h : i ≤ j) (h' : ∀ k, i < k → ¬ k < j) {r : (nerve (nd.{u} i ⟶ nd k)) _⦋1⦌}
    (q : (nerve (nd.{u} j ⟶ nd k)) _⦋1⦌) (x : (obj s i).1 _⦋0⦌)
    {f : (obj s i).1 ⟶ (obj s j).1} (hf : (homVertexEquiv _ _).symm f = arrow s i j h)
    (hr : ∀ a, r.obj a = path.{u + 1} i j h ≫ q.obj a) :
    val s r x = act ((s.map (nd j) (nd k)).app _ q)
      ((obj s j).1.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op (f.app _ x)) := by
  let p : (nerve (nd.{u} i ⟶ nd j)) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 (path i j h))
  have hr' : r = (eComp SSet.{u + 1} (nd.{u} i) (nd j) (nd k)).app (op ⦋1⦌) (p, q) :=
    nerve_ext fun a ↦ (hr a).trans (by fin_cases a <;> rfl)
  rw [hr']
  exact (val_comp s p q x).trans (congrArg (act _)
    ((val_const s h h' p _ hf).trans (NatTrans.naturality_apply f _ x)))

private theorem val_comp_right {l : ℕ} (s : catInfinity.{u} _⦋l⦌) {i j k : Fin (l + 1)}
    (h : j ≤ k) (h' : ∀ i, j < i → ¬ i < k) {r : (nerve (nd.{u} i ⟶ nd k)) _⦋1⦌}
    (p : (nerve (nd.{u} i ⟶ nd j)) _⦋1⦌) (x : (obj s i).1 _⦋0⦌)
    {f : (obj s j).1 ⟶ (obj s k).1} (hf : (homVertexEquiv _ _).symm f = arrow s j k h)
    (hr : ∀ a, r.obj a = p.obj a ≫ path.{u + 1} j k h) :
    val s r x = f.app _ (val s p x) := by
  let q : (nerve (nd.{u} j ⟶ nd k)) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 (path j k h))
  have hr' : r = (eComp SSet.{u + 1} (nd.{u} i) (nd j) (nd k)).app (op ⦋1⦌) (p, q) :=
    nerve_ext fun a ↦ (hr a).trans (by fin_cases a <;> rfl)
  rw [hr']
  exact (val_comp s p q x).trans (val_const s h h' q _ hf)

/-- The two ways to go through a 3-simplex of `Cat∞` agree on every object of its first vertex. -/
theorem IsTriangle.homMk_comp_eq_of_tetrahedron {C₀ C₁ C₂ C₃ : SmallQuasicategory.{u}}
    (ρ : (Δ[3] : SSet.{u + 1}) ⟶ catInfinity.{u}) {f₀₁ : C₀.1 ⟶ C₁.1} {f₁₂ : C₁.1 ⟶ C₂.1}
    {f₂₃ : C₂.1 ⟶ C₃.1} {f₀₂ : C₀.1 ⟶ C₂.1} {f₁₃ : C₁.1 ⟶ C₃.1} {f₀₃ : C₀.1 ⟶ C₃.1}
    {h₀₁₂ : SSet.Homotopy f₀₂ (f₀₁ ≫ f₁₂)} {h₁₂₃ : SSet.Homotopy f₁₃ (f₁₂ ≫ f₂₃)}
    {h₀₁₃ : SSet.Homotopy f₀₃ (f₀₁ ≫ f₁₃)} {h₀₂₃ : SSet.Homotopy f₀₃ (f₀₂ ≫ f₂₃)}
    (H₀₁₂ : IsTriangle (stdSimplex.δ 3 ≫ ρ) f₀₁ f₁₂ f₀₂ h₀₁₂)
    (H₁₂₃ : IsTriangle (stdSimplex.δ 0 ≫ ρ) f₁₂ f₂₃ f₁₃ h₁₂₃)
    (H₀₁₃ : IsTriangle (stdSimplex.δ 2 ≫ ρ) f₀₁ f₁₃ f₀₃ h₀₁₃)
    (H₀₂₃ : IsTriangle (stdSimplex.δ 1 ≫ ρ) f₀₂ f₂₃ f₀₃ h₀₂₃) (x : C₀.1 _⦋0⦌) :
    homMk (homEdge h₀₁₃ x) ≫ homMk (homEdge h₁₂₃ (f₀₁.app _ x)) =
      homMk (homEdge h₀₂₃ x) ≫ homMk ((homEdge h₀₁₂ x).map f₂₃) := by
  let s := SSet.yonedaEquiv ρ
  have hs (i : Fin 4) : SSet.yonedaEquiv (stdSimplex.δ i ≫ ρ) =
      catInfinity.{u}.map (SimplexCategory.δ i).op s := (SSet.yonedaEquiv_naturality _ _).symm
  obtain ⟨e₀, e₁, e₂, a₀₁, a₁₂, -, t₀₁₂, ht₀₁₂, H₀₁₂⟩ := H₀₁₂.exists_filler (hs 3)
  obtain ⟨-, -, e₃, -, a₂₃, -, t₁₂₃, ht₁₂₃, H₁₂₃⟩ := H₁₂₃.exists_filler (hs 0)
  obtain ⟨-, -, -, -, -, -, t₀₁₃, ht₀₁₃, H₀₁₃⟩ := H₀₁₃.exists_filler (hs 2)
  obtain ⟨-, -, -, -, -, -, t₀₂₃, ht₀₂₃, H₀₂₃⟩ := H₀₂₃.exists_filler (hs 1)
  replace e₀ : C₀ = obj s 0 := e₀
  replace e₁ : C₁ = obj s 1 := e₁
  replace e₂ : C₂ = obj s 2 := e₂
  replace e₃ : C₃ = obj s 3 := e₃
  subst e₀ e₁ e₂ e₃
  replace ht₀₁₂ := (eq_of_heq ht₀₁₂).trans (filler_map s (SimplexCategory.δ 3))
  replace ht₁₂₃ := (eq_of_heq ht₁₂₃).trans (filler_map s (SimplexCategory.δ 0))
  replace ht₀₁₃ := (eq_of_heq ht₀₁₃).trans (filler_map s (SimplexCategory.δ 2))
  replace ht₀₂₃ := (eq_of_heq ht₀₂₃).trans (filler_map s (SimplexCategory.δ 1))
  replace a₀₁ := (eq_of_heq a₀₁).trans (arrow_map s (SimplexCategory.δ 3) 0 1 _)
  replace a₂₃ := (eq_of_heq a₂₃).trans (arrow_map s (SimplexCategory.δ 0) 1 2 _)
  let a : (nerve (nd.{u} (l := 3) 0 ⟶ nd 3)) _⦋2⦌ :=
    ComposableArrows.mk₂ (detour 0 1 3 (by decide) (by decide)) detour₁
  let b : (nerve (nd.{u} (l := 3) 0 ⟶ nd 3)) _⦋2⦌ :=
    ComposableArrows.mk₂ (detour 0 2 3 (by decide) (by decide)) detour₂
  refine homMk_comp_eq (val s a x) (val s b x) ?_ ?_ ?_ ?_ ?_
  · refine (map_val s a x _).trans (Eq.trans (congrArg (val s · x) (nerve_ext fun i ↦ ?_))
      (map_val s b x _).symm)
    fin_cases i <;> rfl
  · refine (map_val s a x _).trans (Eq.trans ?_ (H₀₁₃ x))
    rw [ht₀₁₃]
    refine congrArg (val s · x) (nerve_ext fun i ↦ ?_)
    fin_cases i <;> rfl
  · refine (map_val s a x _).trans (Eq.trans ?_ (H₁₂₃ _))
    rw [ht₁₂₃]
    refine val_comp_left s (j := 1) (by decide) (by decide) _ x a₀₁ fun i ↦ ?_
    fin_cases i <;> rfl
  · refine (map_val s b x _).trans (Eq.trans ?_ (H₀₂₃ x))
    rw [ht₀₂₃]
    refine congrArg (val s · x) (nerve_ext fun i ↦ ?_)
    fin_cases i <;> rfl
  · refine (map_val s b x _).trans ((val_comp_right s (by decide) (by decide)
      (ComposableArrows.mk₁ (detour 0 1 2 (by decide) (by decide))) x a₂₃
        fun i ↦ ?_).trans (congrArg (f₂₃.app (op ⦋1⦌)) (Eq.trans ?_ (H₀₁₂ x))))
    · fin_cases i
      · rfl
      · exact (Category.assoc _ _ _).symm
    · rw [ht₀₁₂]
      rfl

private theorem exists_edge_functor (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    ∃ (C D : SmallQuasicategory.{u}) (f : C.1 ⟶ D.1),
      e = ((catInfinity.edgeEquiv C D).symm f).val :=
  ⟨_, _, catInfinity.edgeEquiv _ _ ⟨e, rfl, rfl⟩, by rw [Equiv.symm_apply_apply]⟩

private theorem uncurry_symm_app {X Y : SSet.{u}} {k : ℕ} (φ : ((ihom X).obj Y) _⦋k⦌)
    (x : X.obj n) (θ : n.unop ⟶ ⦋k⦌) :
    (uncurry (SSet.yonedaEquiv.symm φ)).app n (x, stdSimplex.objEquiv.symm θ) =
      ((ihom.ev X).app Y).app n (x, ((ihom X).obj Y).map θ.op φ) := by
  rw [uncurry_eq]
  rfl

private theorem map_app_up {K : SSet.{u}} {L : SSet.{u + 1}}
    (α : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ L) (θ : n ⟶ m) (φ : K.obj n) :
    L.map θ (α.app n (ULift.up φ)) = α.app m (ULift.up (K.map θ φ)) :=
  let φ' : (SSet.uliftFunctor.{u + 1, u}.obj K).obj n := ULift.up φ
  (NatTrans.naturality_apply α θ φ').symm

/-- Every 2-simplex of `Cat∞` comes from three functors and a homotopy. -/
theorem exists_isTriangle (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    ∃ (C₀ C₁ C₂ : SmallQuasicategory.{u}) (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1) (k : C₀.1 ⟶ C₂.1)
      (h : SSet.Homotopy k (f ≫ g)), IsTriangle τ f g k h := by
  have hι (i : Fin 3) : SSet.yonedaEquiv (boundary.ι i ≫ (boundary 2).ι ≫ τ) =
      catInfinity.{u}.map (SimplexCategory.δ i).op (SSet.yonedaEquiv τ) := by
    rw [← Category.assoc, boundary.ι_ι]
    exact (SSet.yonedaEquiv_naturality _ _).symm
  obtain ⟨C₀, C₁, f, hf⟩ := exists_edge_functor (boundary.ι 2 ≫ (boundary 2).ι ≫ τ)
  obtain ⟨C₁', C₂, g, hg⟩ := exists_edge_functor (boundary.ι 0 ≫ (boundary 2).ι ≫ τ)
  obtain ⟨C₀', C₂', k, hk⟩ := exists_edge_functor (boundary.ι 1 ≫ (boundary 2).ι ≫ τ)
  obtain ⟨h₀, h₁, -⟩ := heq_arrow_of_edgeEquiv_symm _ _ hf (hι 2)
  obtain ⟨h₁', h₂, -⟩ := heq_arrow_of_edgeEquiv_symm _ _ hg (hι 0)
  obtain ⟨h₀', h₂', -⟩ := heq_arrow_of_edgeEquiv_symm _ _ hk (hι 1)
  obtain rfl : C₁ = C₁' := h₁.trans h₁'.symm
  obtain rfl : C₀ = C₀' := h₀.trans h₀'.symm
  obtain rfl : C₂ = C₂' := h₂.trans h₂'.symm
  let t := catInfinity.twoSimplexEquiv _ hf hg hk ⟨τ, rfl⟩
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1
  obtain ⟨⟨φ⟩, hφ⟩ := (ConcreteCategory.bijective_of_isIso
    ((simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1).app (op ⦋1⦌))).2
      ((homInclusion C₀ C₂).app (op ⦋1⦌) t.edge)
  have key (n : SimplexCategoryᵒᵖ) (x : C₀.1.obj n) (θ : n.unop ⟶ ⦋1⦌) :
      (uncurry (SSet.yonedaEquiv.symm φ)).app n (x, stdSimplex.objEquiv.symm θ) =
        act ((C₀ ⟶[SSet.{u + 1}] C₂).map θ.op t.edge) x := by
    rw [uncurry_symm_app]
    refine (act_of_homInclusion_eq ?_ x).symm
    exact (NatTrans.naturality_apply (homInclusion C₀ C₂) θ.op t.edge).trans
      ((congrArg _ hφ.symm).trans
        (map_app_up (simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1) θ.op φ))
  have key' (i : Fin 2) (n : SimplexCategoryᵒᵖ) (x : C₀.1.obj n) {l : C₀.1 ⟶ C₂.1}
      (hl : (C₀ ⟶[SSet.{u + 1}] C₂).map ((⦋0⦌ : SimplexCategory).const ⦋1⦌ i).op t.edge =
        (homVertexEquiv C₀ C₂).symm l) :
      (uncurry (SSet.yonedaEquiv.symm φ)).app n
        (x, stdSimplex.objEquiv.symm (n.unop.const ⦋1⦌ i)) = l.app n x := by
    rw [key, ← act_vertex l x, ← hl, ← Functor.map_comp_apply]
    rfl
  have hδ (i j : Fin 2) (h : (SimplexCategory.δ j).toOrderHom 0 = i) :
      (⦋0⦌ : SimplexCategory).const ⦋1⦌ i = SimplexCategory.δ j :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ by
      obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h.symm))
  refine ⟨C₀, C₁, C₂, f, g, k,
    { h := uncurry (SSet.yonedaEquiv.symm φ), h₀ := ?_, h₁ := ?_, rel := ?_ },
    hf, hg, hk, ?_⟩
  · ext n x
    refine key' 0 n x (Eq.trans ?_ t.src_eq)
    rw [hδ 0 1 rfl]
    rfl
  · ext n x
    refine key' 1 n x (Eq.trans ?_ t.tgt_eq)
    rw [hδ 1 0 rfl]
    rfl
  · ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim
  · rw [curry_uncurry, Equiv.apply_symm_apply]
    exact hφ.symm

/-- The functors and the homotopy that belong to a 2-simplex of `Cat∞` are unique. -/
theorem IsTriangle.sigma_eq {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    {k : C₀.1 ⟶ C₂.1} {h : SSet.Homotopy k (f ≫ g)} (H : IsTriangle τ f g k h)
    {C₀' C₁' C₂' : SmallQuasicategory.{u}} {f' : C₀'.1 ⟶ C₁'.1} {g' : C₁'.1 ⟶ C₂'.1}
    {k' : C₀'.1 ⟶ C₂'.1} {h' : SSet.Homotopy k' (f' ≫ g')} (H' : IsTriangle τ f' g' k' h') :
    (⟨C₀, C₁, C₂, f, g, k, h⟩ : Σ (C₀ C₁ C₂ : SmallQuasicategory.{u}) (f : C₀.1 ⟶ C₁.1)
      (g : C₁.1 ⟶ C₂.1) (k : C₀.1 ⟶ C₂.1), SSet.Homotopy k (f ≫ g)) =
        ⟨C₀', C₁', C₂', f', g', k', h'⟩ := by
  obtain ⟨e₀, e₁, e₂, a, b, c, -⟩ := H.exists_filler rfl
  obtain ⟨e₀', e₁', e₂', a', b', c', -⟩ := H'.exists_filler rfl
  obtain rfl := e₀.trans e₀'.symm
  obtain rfl := e₁.trans e₁'.symm
  obtain rfl := e₂.trans e₂'.symm
  obtain rfl := (homVertexEquiv _ _).symm.injective (eq_of_heq (a.trans a'.symm))
  obtain rfl := (homVertexEquiv _ _).symm.injective (eq_of_heq (b.trans b'.symm))
  obtain rfl := (homVertexEquiv _ _).symm.injective (eq_of_heq (c.trans c'.symm))
  obtain ⟨hf, hg, hk, H⟩ := H
  obtain ⟨_, _, _, H'⟩ := H'
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1
  have e := congrArg ULift.down ((ConcreteCategory.bijective_of_isIso
    ((simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1).app (op ⦋1⦌))).1 (H.symm.trans H'))
  obtain rfl : h = h' := SSet.RelativeMorphism.Homotopy.ext
    (curry_injective (SSet.yonedaEquiv.injective e))
  rfl

private theorem act_map_const (a : (C ⟶[SSet.{u + 1}] D).obj n) (x : C.1 _⦋0⦌) (θ : n ⟶ m) :
    D.1.map θ (act a (C.1.map (n.unop.const ⦋0⦌ 0).op x)) =
      act ((C ⟶[SSet.{u + 1}] D).map θ a) (C.1.map (m.unop.const ⦋0⦌ 0).op x) :=
  (map_act θ a _).trans (congrArg (act _) (Functor.map_comp_apply C.1 _ _ x).symm)

private theorem isIso_homMk_act {a b : (C ⟶[SSet.{u + 1}] D) _⦋0⦌} (t : Edge a b) (x : C.1 _⦋0⦌)
    {y z : D.1 _⦋0⦌} (e : Edge y z)
    (he : e.edge = act t.edge (C.1.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op x)) :
    IsIso (homMk e) := by
  let K := (C ⟶[SSet.{u + 1}] D)
  have hK : IsGroupoid K.HomotopyCategory := homotopyCategory_isGroupoid_of_kanComplex
  let c {k : ℕ} : D.1 _⦋k⦌ → D.1 _⦋k⦌ := id
  let ev {a b : K _⦋0⦌} (t : Edge a b) : Edge (act a x) (act b x) :=
    Edge.mk (act t.edge (C.1.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op x))
      ((act_map_const t.edge x _).trans (congrArg₂ act t.src_eq (map_const_zero C.1 x)))
      ((act_map_const t.edge x _).trans (congrArg₂ act t.tgt_eq (map_const_zero C.1 x)))
  have hev {a b : K _⦋0⦌} (t : Edge a b) (t' : Edge b a) (h : homMk t ≫ homMk t' = 𝟙 _) :
      homMk (ev t) ≫ homMk (ev t') = 𝟙 _ := by
    rw [← homMk_id] at h ⊢
    obtain ⟨A⟩ := nonempty_compStruct_iff.2 h
    refine homMk_comp_homMk (Edge.CompStruct.mk
      (act A.simplex (C.1.map ((⦋2⦌ : SimplexCategory).const ⦋0⦌ 0).op x)) ?_ ?_ ?_)
    · exact (act_map_const A.simplex x _).trans (congrArg (act · _) A.d₂)
    · exact (act_map_const A.simplex x _).trans (congrArg (act · _) A.d₀)
    · refine (act_map_const A.simplex x _).trans ((congrArg (act · _) A.d₁).trans ?_)
      rw [Edge.id_edge, Edge.id_edge]
      refine Eq.trans ?_ (map_act (SimplexCategory.σ 0).op a x).symm
      exact congrArg (act _) (congrArg (C.1.map · x) (congrArg Quiver.Hom.op
        (Subsingleton.elim _ _)))
  obtain ⟨t', ht'⟩ : ∃ t' : Edge b a, homMk t' = inv (homMk t) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (inv (homMk t))
  have h : IsIso (homMk (ev t)) :=
    ⟨homMk (ev t'), hev _ _ (by rw [ht', IsIso.hom_inv_id]),
      hev _ _ (by rw [ht', IsIso.inv_hom_id])⟩
  obtain rfl : act a x = y := (ev t).src_eq.symm.trans ((congrArg (D.1.δ 1) he.symm).trans e.src_eq)
  obtain rfl : act b x = z := (ev t).tgt_eq.symm.trans ((congrArg (D.1.δ 0) he.symm).trans e.tgt_eq)
  obtain rfl : ev t = e := Edge.ext he.symm
  exact h

/-- The homotopy that belongs to a 2-simplex of `Cat∞` consists of equivalences. -/
theorem IsTriangle.isIso_homMk_homEdge {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    {k : C₀.1 ⟶ C₂.1} {h : SSet.Homotopy k (f ≫ g)} (H : IsTriangle τ f g k h) (x : C₀.1 _⦋0⦌) :
    IsIso (homMk (homEdge h x)) := by
  obtain ⟨hf, hg, hk, H⟩ := H
  exact isIso_homMk_act (catInfinity.twoSimplexEquiv _ hf hg hk ⟨τ, rfl⟩) x _
    (act_eq_homEdge H x).symm

/-- The homotopy in the interior of a 2-simplex of `Cat∞` is an isomorphism of functors. -/
theorem IsTriangle.isIso_natTransHom {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    {k : C₀.1 ⟶ C₂.1} {h : SSet.Homotopy k (f ≫ g)} (H : IsTriangle τ f g k h) :
    IsIso (natTransHom h) := by
  refine (Quasicategories.isIso_iff_isIso_natTransComponent _).2 fun x ↦ ?_
  rw [Quasicategories.natTransComponent_natTransHom]
  exact H.isIso_homMk_homEdge x

/-- Every square in `Cat∞` is represented by a square of functors. -/
theorem exists_represents (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) :
    ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
      (G' : C'.1 ⟶ D'.1) (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      Represents σ α := by
  obtain ⟨C, D, D', G, V, k, h₁, H₁⟩ :=
    exists_isTriangle (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ)
  obtain ⟨C₁, C', D₁, U, G', k', h₂, H₂⟩ :=
    exists_isTriangle (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ)
  have e : (⟨C, D', k⟩ : Σ C D : SmallQuasicategory.{u}, C.1 ⟶ D.1) = ⟨C₁, D₁, k'⟩ := by
    obtain ⟨-, -, hk, -⟩ := H₁
    obtain ⟨-, -, hk', -⟩ := H₂
    refine edgeEquiv_symm_injective (hk.symm.trans (Eq.trans ?_ hk'))
    have h (i : Fin 2) : stdSimplex.{u + 1}.map (SimplexCategory.δ 1) ≫ stdSimplex.σ i = 𝟙 _ := by
      refine (stdSimplex.{u + 1}.map_comp _ _).symm.trans ((congrArg _ ?_).trans
        (stdSimplex.{u + 1}.map_id _))
      fin_cases i
      · exact SimplexCategory.δ_comp_σ_succ (i := 0)
      · exact SimplexCategory.δ_comp_σ_self (i := 1)
    have h' (i j : Fin 2) : boundary.ι.{u + 1} 1 ≫ (boundary 2).ι ≫ lift (stdSimplex.σ i)
        (stdSimplex.σ j) = lift (𝟙 _) (𝟙 _) := by
      rw [← Category.assoc, boundary.ι_ι]
      exact (CartesianMonoidalCategory.comp_lift _ _ _).trans (congrArg₂ lift (h i) (h j))
    simp only [← Category.assoc] at h' ⊢
    rw [h', h']
  cases e
  have := H₁.isIso_natTransHom
  have := H₂.isIso_natTransHom
  exact ⟨C, D, C', D', G, U, V, G', (asIso (natTransHom h₁)).symm ≪≫ asIso (natTransHom h₂),
    k, h₁, h₂, H₁, H₂, by simp⟩

/-- The square of functors that represents a square in `Cat∞` is unique. -/
theorem Represents.sigma_eq {C D C' D' : SmallQuasicategory.{u}}
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}} {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
    {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')} (H : Represents σ α)
    {C₁ D₁ C₁' D₁' : SmallQuasicategory.{u}} {G₁ : C₁.1 ⟶ D₁.1} {U₁ : C₁.1 ⟶ C₁'.1}
    {V₁ : D₁.1 ⟶ D₁'.1} {G₁' : C₁'.1 ⟶ D₁'.1}
    {α₁ : functorHomotopyObj (G₁ ≫ V₁) ≅ functorHomotopyObj (U₁ ≫ G₁')} (H' : Represents σ α₁) :
    (⟨C, D, C', D', G, U, V, G', α⟩ : Σ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1)
      (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1),
        functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) =
      ⟨C₁, D₁, C₁', D₁', G₁, U₁, V₁, G₁', α₁⟩ := by
  obtain ⟨k, h₁, h₂, H₁, H₂, hα⟩ := H
  obtain ⟨k', h₁', h₂', H₁', H₂', hα'⟩ := H'
  have e₁ := H₁.sigma_eq H₁'
  have e₂ := H₂.sigma_eq H₂'
  cases e₁
  cases e₂
  have := H₁.isIso_natTransHom
  obtain rfl : α = α₁ := Iso.ext ((cancel_epi (natTransHom h₁)).1 (hα.trans hα'.symm))
  rfl

/-- The edges of a 2-simplex of `Cat∞`. -/
theorem IsTriangle.edges {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    {k : C₀.1 ⟶ C₂.1} {h : SSet.Homotopy k (f ≫ g)} (H : IsTriangle τ f g k h) :
    stdSimplex.δ 2 ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val ∧
      stdSimplex.δ 0 ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val ∧
        stdSimplex.δ 1 ≫ τ = ((catInfinity.edgeEquiv C₀ C₂).symm k).val := by
  obtain ⟨hf, hg, hk, -⟩ := H
  rw [← hf, ← hg, ← hk]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Category.assoc, boundary.ι_ι]

private theorem δ_comp_eq {X : SSet.{u}} {l k : ℕ} (ρ : (Δ[l] : SSet.{u}) ⟶ X)
    {a b : ⦋k + 1⦌ ⟶ ⦋l⦌} (i j : Fin (k + 2))
    (h : ∀ x, a.toOrderHom (i.succAbove x) = b.toOrderHom (j.succAbove x)) :
    stdSimplex.δ i ≫ stdSimplex.map a ≫ ρ = stdSimplex.δ j ≫ stdSimplex.map b ≫ ρ := by
  have e : SimplexCategory.δ i ≫ a = SimplexCategory.δ j ≫ b :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  exact ((stdSimplex.{u}.map_comp_assoc _ _ ρ).symm.trans (congrArg (stdSimplex.map · ≫ ρ) e)).trans
    (stdSimplex.{u}.map_comp_assoc _ _ ρ)

/-- Every 3-simplex of `Cat∞` comes from six functors and four homotopies. -/
theorem exists_tetrahedron (ρ : (Δ[3] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
    ∃ (C₀ C₁ C₂ C₃ : SmallQuasicategory.{u}) (f₀₁ : C₀.1 ⟶ C₁.1) (f₁₂ : C₁.1 ⟶ C₂.1)
      (f₂₃ : C₂.1 ⟶ C₃.1) (f₀₂ : C₀.1 ⟶ C₂.1) (f₁₃ : C₁.1 ⟶ C₃.1) (f₀₃ : C₀.1 ⟶ C₃.1)
      (h₀₁₂ : SSet.Homotopy f₀₂ (f₀₁ ≫ f₁₂)) (h₁₂₃ : SSet.Homotopy f₁₃ (f₁₂ ≫ f₂₃))
      (h₀₁₃ : SSet.Homotopy f₀₃ (f₀₁ ≫ f₁₃)) (h₀₂₃ : SSet.Homotopy f₀₃ (f₀₂ ≫ f₂₃)),
      IsTriangle (stdSimplex.δ 3 ≫ ρ) f₀₁ f₁₂ f₀₂ h₀₁₂ ∧
      IsTriangle (stdSimplex.δ 0 ≫ ρ) f₁₂ f₂₃ f₁₃ h₁₂₃ ∧
      IsTriangle (stdSimplex.δ 2 ≫ ρ) f₀₁ f₁₃ f₀₃ h₀₁₃ ∧
      IsTriangle (stdSimplex.δ 1 ≫ ρ) f₀₂ f₂₃ f₀₃ h₀₂₃ := by
  obtain ⟨C₀, C₁, C₂, f₀₁, f₁₂, f₀₂, h₀₁₂, H₀₁₂⟩ := exists_isTriangle (stdSimplex.δ 3 ≫ ρ)
  obtain ⟨_, _, C₃, f₀₁', f₁₃, f₀₃, h₀₁₃, H₀₁₃⟩ := exists_isTriangle (stdSimplex.δ 2 ≫ ρ)
  obtain ⟨_, _, _, f₀₂', f₂₃, f₀₃', h₀₂₃, H₀₂₃⟩ := exists_isTriangle (stdSimplex.δ 1 ≫ ρ)
  obtain ⟨_, _, _, f₁₂', f₂₃', f₁₃', h₁₂₃, H₁₂₃⟩ := exists_isTriangle (stdSimplex.δ 0 ≫ ρ)
  cases edgeEquiv_symm_injective (H₀₁₂.edges.1.symm.trans
    ((δ_comp_eq ρ 2 2 (by decide)).trans H₀₁₃.edges.1))
  cases edgeEquiv_symm_injective (H₀₁₂.edges.2.2.symm.trans
    ((δ_comp_eq ρ 1 2 (by decide)).trans H₀₂₃.edges.1))
  cases edgeEquiv_symm_injective (H₀₁₃.edges.2.2.symm.trans
    ((δ_comp_eq ρ 1 1 (by decide)).trans H₀₂₃.edges.2.2))
  cases edgeEquiv_symm_injective (H₀₁₂.edges.2.1.symm.trans
    ((δ_comp_eq ρ 0 2 (by decide)).trans H₁₂₃.edges.1))
  cases edgeEquiv_symm_injective (H₀₁₃.edges.2.1.symm.trans
    ((δ_comp_eq ρ 0 1 (by decide)).trans H₁₂₃.edges.2.2))
  cases edgeEquiv_symm_injective (H₀₂₃.edges.2.1.symm.trans
    ((δ_comp_eq ρ 0 0 (by decide)).trans H₁₂₃.edges.2.1))
  exact ⟨C₀, C₁, C₂, C₃, f₀₁, f₁₂, f₂₃, f₀₂, f₁₃, f₀₃, h₀₁₂, h₁₂₃, h₀₁₃, h₀₂₃, H₀₁₂, H₁₂₃, H₀₁₃,
    H₀₂₃⟩

private abbrev cell {l k m : ℕ} (a : ⦋l⦌ ⟶ ⦋k⦌) (b : ⦋l⦌ ⟶ ⦋m⦌) :
    (Δ[l] : SSet.{u}) ⟶ Δ[k] ⊗ Δ[m] :=
  lift (stdSimplex.map a) (stdSimplex.map b)

private theorem map_cell {l l' k m : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌) (a : ⦋l⦌ ⟶ ⦋k⦌) (b : ⦋l⦌ ⟶ ⦋m⦌)
    {a' : ⦋l'⦌ ⟶ ⦋k⦌} {b' : ⦋l'⦌ ⟶ ⦋m⦌} (h : ∀ x, a.toOrderHom (θ.toOrderHom x) = a'.toOrderHom x)
    (h' : ∀ x, b.toOrderHom (θ.toOrderHom x) = b'.toOrderHom x) :
    stdSimplex.map θ ≫ cell a b = cell.{u} a' b' := by
  obtain rfl : θ ≫ a = a' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
  obtain rfl : θ ≫ b = b' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h'))
  exact (CartesianMonoidalCategory.comp_lift _ _ _).trans
    (congrArg₂ lift (stdSimplex.map_comp _ _).symm (stdSimplex.map_comp _ _).symm)

private theorem cell_whiskerLeft {l k m m' : ℕ} (a : ⦋l⦌ ⟶ ⦋k⦌) (b : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋m'⦌)
    {b' : ⦋l⦌ ⟶ ⦋m'⦌} (h' : ∀ x, θ.toOrderHom (b.toOrderHom x) = b'.toOrderHom x) :
    cell a b ≫ Δ[k] ◁ stdSimplex.map θ = cell.{u} a b' := by
  obtain rfl : b ≫ θ = b' := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h'))
  exact (CartesianMonoidalCategory.lift_whiskerLeft _ _ _).trans
    (congrArg (lift _) (stdSimplex.map_comp _ _).symm)

private theorem face_eq {P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}}
    {a a' : ⦋3⦌ ⟶ ⦋1⦌} {b b' : ⦋3⦌ ⟶ ⦋2⦌} (i j : Fin 4)
    (h : ∀ x, a.toOrderHom (i.succAbove x) = a'.toOrderHom (j.succAbove x))
    (h' : ∀ x, b.toOrderHom (i.succAbove x) = b'.toOrderHom (j.succAbove x)) :
    stdSimplex.δ i ≫ cell a b ≫ P = stdSimplex.δ j ≫ cell a' b' ≫ P := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ P) ?_) (Category.assoc _ _ _))
  exact (map_cell (SimplexCategory.δ i) a b (a' := SimplexCategory.δ j ≫ a')
    (b' := SimplexCategory.δ j ≫ b') h h').trans
      (map_cell (SimplexCategory.δ j) a' b' (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

private theorem square_eq {P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}} {a : ⦋3⦌ ⟶ ⦋1⦌}
    {b : ⦋3⦌ ⟶ ⦋2⦌} (i : Fin 4) (j : Fin 3) (c d : Fin 2)
    (h : ∀ x, a.toOrderHom (i.succAbove x) = c.predAbove x)
    (h' : ∀ x, b.toOrderHom (i.succAbove x) = j.succAbove (d.predAbove x)) :
    stdSimplex.δ i ≫ cell a b ≫ P =
      lift (stdSimplex.σ c) (stdSimplex.σ d) ≫ Δ[1] ◁ stdSimplex.δ j ≫ P := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ P) ?_) (Category.assoc _ _ _))
  exact (map_cell (SimplexCategory.δ i) a b (a' := SimplexCategory.σ c)
    (b' := SimplexCategory.σ d ≫ SimplexCategory.δ j) h h').trans
      (cell_whiskerLeft _ _ _ fun _ ↦ rfl).symm

private theorem homMk_comp_natTransComponent {X Y : SSet.{u}} [Y.Quasicategory] {k f g : X ⟶ Y}
    {h : SSet.Homotopy k f} {h' : SSet.Homotopy k g}
    {α : functorHomotopyObj f ≅ functorHomotopyObj g}
    (H : natTransHom h ≫ α.hom = natTransHom h') (x : X _⦋0⦌) :
    homMk (homEdge h x) ≫ natTransComponent α.hom x = homMk (homEdge h' x) := by
  rw [← natTransComponent_natTransHom, ← natTransComponent_natTransHom, ← H,
    natTransComponent_comp]

private theorem comp_eq_of_tetrahedra {𝒞 : Type*} [Category* 𝒞] {K P Q R S T M N : 𝒞} {c : K ⟶ P}
    {g : P ⟶ Q} {e : Q ⟶ R} {l : P ⟶ S} {a : S ⟶ T} {b : T ⟶ R} {m : K ⟶ M} {a₁ : M ⟶ S}
    {a₂ : M ⟶ T} {n : K ⟶ N} {b₁ : N ⟶ T} {b₂ : N ⟶ R} {c₂ : K ⟶ Q} (hγ : c ≫ g = c₂)
    (hα : a₁ ≫ a = a₂) (hβ : b₁ ≫ b = b₂) (E₁ : c ≫ l = m ≫ a₁) (E₂ : n ≫ b₁ = m ≫ a₂)
    (E₃ : n ≫ b₂ = c₂ ≫ e) : c ≫ g ≫ e = c ≫ l ≫ a ≫ b := by
  rw [reassoc_of% hγ, ← E₃, ← hβ, reassoc_of% E₂, ← hα, Category.assoc, reassoc_of% E₁]

private theorem const_eq_map (i : Fin 2) :
    SSet.const (stdSimplex.obj₀Equiv.symm i) =
      stdSimplex.{u}.map ((⦋1⦌ : SimplexCategory).const ⦋1⦌ i) := by
  refine SSet.yonedaEquiv.injective (stdSimplex.objEquiv.injective ?_)
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- The four edges of a square in `Cat∞` are the four functors of a square that represents it. -/
theorem Represents.edges {C D C' D' : SmallQuasicategory.{u}}
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}} {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
    {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')} (H : Represents σ α) :
    SSet.ι₀ ≫ σ = ((catInfinity.edgeEquiv C D).symm G).val ∧
      SSet.ι₁ ≫ σ = ((catInfinity.edgeEquiv C' D').symm G').val ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ σ =
        ((catInfinity.edgeEquiv C C').symm U).val ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ σ =
        ((catInfinity.edgeEquiv D D').symm V).val := by
  obtain ⟨k, h₁, h₂, H₁, H₂, -⟩ := H
  have key {l m : ℕ} (i : Fin (m + 2)) (a b : ⦋m + 1⦌ ⟶ ⦋l⦌) (a' b' : ⦋m⦌ ⟶ ⦋l⦌)
      {σ : (Δ[l] : SSet.{u + 1}) ⊗ Δ[l] ⟶ catInfinity.{u}}
      (h : ∀ x, a.toOrderHom (i.succAbove x) = a'.toOrderHom x)
      (h' : ∀ x, b.toOrderHom (i.succAbove x) = b'.toOrderHom x) :
      stdSimplex.δ i ≫ cell a b ≫ σ = cell a' b' ≫ σ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) (map_cell (SimplexCategory.δ i) a b h h'))
  have hι (i : Fin 2) : cell (𝟙 _) ((⦋1⦌ : SimplexCategory).const ⦋1⦌ i) =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    rw [const_eq_map]
    exact congrArg (lift · _) (stdSimplex.map_id _)
  have hι' (i : Fin 2) : cell ((⦋1⦌ : SimplexCategory).const ⦋1⦌ i) (𝟙 _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) := by
    rw [const_eq_map]
    exact congrArg (lift _) (stdSimplex.map_id _)
  obtain ⟨hG, hV, -⟩ := H₁.edges
  obtain ⟨hU, hG', -⟩ := H₂.edges
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hG]
    refine Eq.trans ?_ (key 2 (SimplexCategory.σ 1) (SimplexCategory.σ 0) (𝟙 _)
      ((⦋1⦌ : SimplexCategory).const ⦋1⦌ 0) (by decide) (by decide)).symm
    rw [hι]
    rfl
  · rw [← hG']
    refine Eq.trans ?_ (key 0 (SimplexCategory.σ 0) (SimplexCategory.σ 1) (𝟙 _)
      ((⦋1⦌ : SimplexCategory).const ⦋1⦌ 1) (by decide) (by decide)).symm
    rw [hι]
    rfl
  · rw [← hU, ← hι']
    exact (key 2 (SimplexCategory.σ 0) (SimplexCategory.σ 1) ((⦋1⦌ : SimplexCategory).const ⦋1⦌ 0)
      (𝟙 _) (by decide) (by decide)).symm
  · rw [← hV, ← hι']
    exact (key 0 (SimplexCategory.σ 1) (SimplexCategory.σ 0) ((⦋1⦌ : SimplexCategory).const ⦋1⦌ 1)
      (𝟙 _) (by decide) (by decide)).symm

/-- A 2-simplex of `Fun(Δ¹, Cat∞)` gives three squares and two isomorphisms `φ` and `ψ` between
vertical functors. The third square is the composite of the first two squares up to `φ` and `ψ`. -/
theorem exists_prism (P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[2] ⟶ catInfinity.{u}) :
    ∃ (C₀ D₀ C₁ D₁ C₂ D₂ : SmallQuasicategory.{u}) (G₀ : C₀.1 ⟶ D₀.1) (G₁ : C₁.1 ⟶ D₁.1)
      (G₂ : C₂.1 ⟶ D₂.1) (U₀₁ : C₀.1 ⟶ C₁.1) (U₁₂ : C₁.1 ⟶ C₂.1) (U₀₂ : C₀.1 ⟶ C₂.1)
      (V₀₁ : D₀.1 ⟶ D₁.1) (V₁₂ : D₁.1 ⟶ D₂.1) (V₀₂ : D₀.1 ⟶ D₂.1)
      (α : functorHomotopyObj (G₀ ≫ V₀₁) ≅ functorHomotopyObj (U₀₁ ≫ G₁))
      (β : functorHomotopyObj (G₁ ≫ V₁₂) ≅ functorHomotopyObj (U₁₂ ≫ G₂))
      (γ : functorHomotopyObj (G₀ ≫ V₀₂) ≅ functorHomotopyObj (U₀₂ ≫ G₂))
      (φ : functorHomotopyObj U₀₂ ≅ functorHomotopyObj (U₀₁ ≫ U₁₂))
      (ψ : functorHomotopyObj V₀₂ ≅ functorHomotopyObj (V₀₁ ≫ V₁₂)),
      Represents (Δ[1] ◁ stdSimplex.δ 2 ≫ P) α ∧ Represents (Δ[1] ◁ stdSimplex.δ 0 ≫ P) β ∧
      Represents (Δ[1] ◁ stdSimplex.δ 1 ≫ P) γ ∧ ∀ x : C₀.1 _⦋0⦌,
        natTransComponent γ.hom x ≫ (mapHomotopyCategory G₂).map (natTransComponent φ.hom x) =
          natTransComponent ψ.hom (G₀.app _ x) ≫ natTransComponent (pasteSquare α β).hom x := by
  obtain ⟨C₀, D₀, D₁, D₂, G₀, V₀₁, V₁₂, k₀₁, V₀₂, k₀₂, a₁, l, c₁, m, A₁, L, C₁', M⟩ :=
    exists_tetrahedron (cell (SimplexCategory.σ 2 ≫ SimplexCategory.σ 1) (SimplexCategory.σ 0) ≫ P)
  obtain ⟨_, C₁, _, _, U₀₁, G₁, _, _, k₁₂, _, a₂, b₁, n, m', A₂, B₁, N, M'⟩ :=
    exists_tetrahedron (cell (SimplexCategory.σ 2 ≫ SimplexCategory.σ 0) (SimplexCategory.σ 1) ≫ P)
  obtain ⟨_, _, C₂, _, _, U₁₂, G₂, U₀₂, _, _, k, b₂, n', c₂, K, B₂, N', C₂'⟩ :=
    exists_tetrahedron (cell (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0) (SimplexCategory.σ 2) ≫ P)
  have E₁ := A₁.homMk_comp_eq_of_tetrahedron _ L C₁' M
  have E₂ := A₂.homMk_comp_eq_of_tetrahedron _ B₁ N M'
  have E₃ := K.homMk_comp_eq_of_tetrahedron _ B₂ N' C₂'
  rw [face_eq (a' := SimplexCategory.σ 2 ≫ SimplexCategory.σ 0) (b' := SimplexCategory.σ 1) 1 1
    (by decide) (by decide)] at M
  rw [face_eq (a' := SimplexCategory.σ 0 ≫ SimplexCategory.σ 0) (b' := SimplexCategory.σ 2) 2 2
    (by decide) (by decide)] at N
  cases M.sigma_eq M'
  cases N.sigma_eq N'
  rw [square_eq 3 2 1 0 (by decide) (by decide)] at A₁
  rw [square_eq 3 2 0 1 (by decide) (by decide)] at A₂
  rw [square_eq 0 0 1 0 (by decide) (by decide)] at B₁
  rw [square_eq 0 0 0 1 (by decide) (by decide)] at B₂
  rw [square_eq 2 1 1 0 (by decide) (by decide)] at C₁'
  rw [square_eq 1 1 0 1 (by decide) (by decide)] at C₂'
  have := A₁.isIso_natTransHom
  have := A₂.isIso_natTransHom
  have := B₁.isIso_natTransHom
  have := B₂.isIso_natTransHom
  have := C₁'.isIso_natTransHom
  have := C₂'.isIso_natTransHom
  have := K.isIso_natTransHom
  have := L.isIso_natTransHom
  have hα : natTransHom a₁ ≫ ((asIso (natTransHom a₁)).symm ≪≫ asIso (natTransHom a₂)).hom =
    natTransHom a₂ := by simp
  have hβ : natTransHom b₁ ≫ ((asIso (natTransHom b₁)).symm ≪≫ asIso (natTransHom b₂)).hom =
    natTransHom b₂ := by simp
  have hγ : natTransHom c₁ ≫ ((asIso (natTransHom c₁)).symm ≪≫ asIso (natTransHom c₂)).hom =
    natTransHom c₂ := by simp
  refine ⟨C₀, D₀, C₁, D₁, C₂, D₂, G₀, G₁, G₂, U₀₁, U₁₂, U₀₂, V₀₁, V₁₂, V₀₂, _, _, _,
    asIso (natTransHom k), asIso (natTransHom l), ⟨k₀₁, a₁, a₂, A₁, A₂, hα⟩,
    ⟨k₁₂, b₁, b₂, B₁, B₂, hβ⟩, ⟨k₀₂, c₁, c₂, C₁', C₂', hγ⟩, fun x ↦ ?_⟩
  have := C₁'.isIso_homMk_homEdge x
  refine (cancel_epi (homMk (homEdge c₁ x))).1 ?_
  have hk := natTransComponent_natTransHom k x
  have hl := natTransComponent_natTransHom l (G₀.app _ x)
  rw [natTransComponent_pasteSquare_hom, asIso_hom, asIso_hom, hk, hl]
  exact comp_eq_of_tetrahedra (homMk_comp_natTransComponent hγ x)
    (((mapHomotopyCategory V₁₂).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory V₁₂).map (homMk_comp_natTransComponent hα x)))
    (homMk_comp_natTransComponent hβ (U₀₁.app _ x)) (E₁ x) (E₂ x) (E₃ x)

end HigherAlgebra.AdjointableDiagrams
