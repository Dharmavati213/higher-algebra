module

public import HigherAlgebra.AdjointableDiagrams.CatInfinityPrisms
public import HigherAlgebra.AdjointableDiagrams.CylinderFunctor
public import HigherAlgebra.AdjointableDiagrams.FibrantArrows
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.LocalObjectLimits
-- The edge that belongs to a homotopy is not exposed.
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
-- The construction of the cylinder of a collage is not exposed.
import all HigherToposTheory.Chapter5.CoherentCollageCylinder

/-!
# Strictly commutative squares of ∞-categories

An edge of the coherent nerve of the simplicial category of arrows is a strictly commutative square.
We show that its image in `Fun(Δ¹, Cat∞)` is represented by the identity isomorphism. For this we
show that the edge `filler` is degenerate for both triangles of the square.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.CoherentNerve HigherAlgebra.Quasicategories
open HigherToposTheory.catInfinity (homInclusion homVertexEquiv)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

/-! ### Triangles with a constant homotopy -/

section Triangles

variable {C D E : SmallQuasicategory.{u}} {n m : SimplexCategoryᵒᵖ}

private theorem functionSpaceVertexEquiv_eq {B C : SSet.{u}} (g : B ⟶ C) :
    functionSpaceVertexEquiv B C g = SSet.yonedaEquiv (curry (fst B Δ[0] ≫ g)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem σ_functionSpaceVertexEquiv {B C : SSet.{u}} (g : B ⟶ C) :
    ((ihom B).obj C).σ 0 (functionSpaceVertexEquiv B C g) =
      SSet.yonedaEquiv (curry (fst B Δ[1] ≫ g)) := by
  rw [functionSpaceVertexEquiv_eq]
  refine (SSet.yonedaEquiv_naturality _ _).trans (congrArg _ ?_)
  rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem homInclusion_vertex (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    (homInclusion C D).app _ v = functionSpaceVertexEquiv _ _
      (SSet.uliftFunctor.{u + 1, u}.map (homVertexEquiv C D v)) :=
  (catInfinity.homInclusion_app_vertex v).trans rfl

/-- A homotopy that belongs to a degenerate edge of the mapping space is constant. -/
private theorem eq_of_homInclusion_σ (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) (F : C.1 ⊗ Δ[1] ⟶ D.1)
    (h : (homInclusion C D).app (op ⦋1⦌) ((C ⟶[SSet.{u + 1}] D).σ 0 v) =
      (simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (curry F)))) :
    F = fst _ _ ≫ homVertexEquiv C D v := by
  have := isIso_simplicialULiftExpComparison.{u, u + 1} C.1 D.1
  have h₁ : (homInclusion C D).app (op ⦋1⦌) ((C ⟶[SSet.{u + 1}] D).σ 0 v) =
      (simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (curry (fst _ _ ≫ homVertexEquiv C D v)))) := by
    rw [← σ_functionSpaceVertexEquiv]
    refine (SSet.σ_naturality_apply (homInclusion C D) 0 v).trans ?_
    refine (congrArg _ ((homInclusion_vertex v).trans
      (simplicialULiftExpComparison_vertex _).symm)).trans ?_
    exact (SSet.σ_naturality_apply (simplicialULiftExpComparison.{u, u + 1} C.1 D.1) 0
      (ULift.up (functionSpaceVertexEquiv _ _ (homVertexEquiv C D v)))).symm
  have h₂ := ((CategoryTheory.isIso_iff_bijective _).1 (inferInstanceAs (IsIso
    ((simplicialULiftExpComparison.{u, u + 1} C.1 D.1).app (op ⦋1⦌))))).1 (h.symm.trans h₁)
  exact curry_injective (SSet.yonedaEquiv.injective (congrArg ULift.down h₂))

/-- An edge of `Cat∞` is given by the functor that belongs to its vertex of the mapping space. -/
theorem yonedaEquiv_symm_eq_edgeEquiv_symm (s : catInfinity.{u} _⦋1⦌) :
    SSet.yonedaEquiv.symm s = ((catInfinity.edgeEquiv (obj s 0) (obj s 1)).symm
      (homVertexEquiv _ _ (arrow s 0 1 (by decide)))).val := by
  let e := catInfinity.edgeEquiv _ _ ⟨SSet.yonedaEquiv.symm s, rfl, rfl⟩
  have he : SSet.yonedaEquiv.symm s = ((catInfinity.edgeEquiv _ _).symm e).val := by
    rw [Equiv.symm_apply_apply]
  obtain ⟨h₀, h₁, h₂⟩ := heq_arrow_of_edgeEquiv_symm s (𝟙 _) he
    ((Equiv.apply_symm_apply _ _).trans (Functor.map_id_apply catInfinity.{u} (op ⦋1⦌) s).symm)
  refine he.trans ?_
  have key {C D C' D' : SmallQuasicategory.{u}} (hC : C = C') (hD : D = D') (f : C.1 ⟶ D.1)
      (v : (C' ⟶[SSet.{u + 1}] D') _⦋0⦌) (h : (homVertexEquiv C D).symm f ≍ v) :
      ((catInfinity.edgeEquiv C D).symm f).val =
        ((catInfinity.edgeEquiv C' D').symm (homVertexEquiv _ _ v)).val := by
    subst hC hD
    rw [← eq_of_heq h, Equiv.apply_symm_apply]
  exact key h₀ h₁ _ _ h₂

private theorem exists_σ_of_heq {A B A' B' : SmallQuasicategory.{u}} (hA : A = A') (hB : B = B')
    {t : (A ⟶[SSet.{u + 1}] B) _⦋1⦌} {t' : (A' ⟶[SSet.{u + 1}] B') _⦋1⦌} (h : t ≍ t')
    (h' : ∃ v, t' = (A' ⟶[SSet.{u + 1}] B').σ 0 v) : ∃ v, t = (A ⟶[SSet.{u + 1}] B).σ 0 v := by
  subst hA hB
  obtain ⟨v, rfl⟩ := h'
  exact ⟨v, eq_of_heq h⟩

private theorem natTransHom_eq_id {K Y : SSet.{u}} {f : K ⟶ Y} (H : SSet.Homotopy f f)
    (h : H.h = fst _ _ ≫ f) : natTransHom H = 𝟙 _ := by
  have e : natTransEdge H = Edge.id _ := Edge.ext
    ((congrArg (fun t ↦ SSet.yonedaEquiv (curry t)) h).trans (σ_functionSpaceVertexEquiv f).symm)
  exact (congrArg HomotopyCategory.homMk e).trans (HomotopyCategory.homMk_id _)

/-- If the edge `filler` of a 2-simplex of `Cat∞` is degenerate, then its homotopy is constant. -/
theorem exists_isTriangle_of_filler (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    (hτ : ∃ v, filler (SSet.yonedaEquiv τ) =
      (obj (SSet.yonedaEquiv τ) 0 ⟶[SSet.{u + 1}] obj (SSet.yonedaEquiv τ) 2).σ 0 v) :
    ∃ (C₀ C₁ C₂ : SmallQuasicategory.{u}) (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1)
      (h : SSet.Homotopy (f ≫ g) (f ≫ g)),
      IsTriangle τ f g (f ≫ g) h ∧ natTransHom h = 𝟙 _ := by
  obtain ⟨C₀, C₁, C₂, f, g, k, h, hf, hg, hk, H⟩ := exists_isTriangle τ
  have hι (i : Fin 3) : SSet.yonedaEquiv (boundary.ι i ≫ (boundary 2).ι ≫ τ) =
      catInfinity.{u}.map (SimplexCategory.δ i).op (SSet.yonedaEquiv τ) := by
    rw [← Category.assoc, boundary.ι_ι]
    exact (SSet.yonedaEquiv_naturality _ _).symm
  obtain ⟨h₀, h₁, -⟩ := heq_arrow_of_edgeEquiv_symm _ _ hf (hι 2)
  obtain ⟨-, h₂, -⟩ := heq_arrow_of_edgeEquiv_symm _ _ hg (hι 0)
  obtain ⟨v, hv⟩ := exists_σ_of_heq h₀ h₂ (twoSimplexEquiv_edge_heq_filler τ hf hg hk) hτ
  have hh := eq_of_homInclusion_σ v h.h ((congrArg _ hv.symm).trans H)
  have h₃ : k = homVertexEquiv _ _ v := h.h₀.symm.trans (by rw [hh]; simp)
  have h₄ : f ≫ g = homVertexEquiv _ _ v := h.h₁.symm.trans (by rw [hh]; simp)
  obtain rfl : k = f ≫ g := h₃.trans h₄.symm
  exact ⟨C₀, C₁, C₂, f, g, h, ⟨hf, hg, hk, H⟩, natTransHom_eq_id h (by rw [hh, h₄])⟩

end Triangles

/-! ### The edge `filler` of the cylinder -/

section Filler
variable {C D : SmallSimplicialCategory.{u}}

private abbrev Th (l : ℕ) := SimplicialThickening (ULift.{u} (Fin (l + 1)))

private abbrev nd {l : ℕ} (i : Fin (l + 1)) : Th.{u} l := ⟨⟨i⟩⟩

private abbrev detour {l : ℕ} (i j k : Fin (l + 1)) (h : i ≤ j) (h' : j ≤ k) :
    path.{u} i k (h.trans h') ⟶ path i j h ≫ path j k h' :=
  InducedCategory.homMk (homOfLE (by rintro _ (rfl | rfl) <;>
    simp [path, SimplicialThickening.comp_I, thickeningEndpointPath]))

private theorem filler_map {l : ℕ} (s : (simplicialNerveFunctor.obj C) _⦋l⦌) (θ : ⦋2⦌ ⟶ ⦋l⦌) :
    filler ((simplicialNerveFunctor.obj C).map θ.op s) =
      (s.map (nd (θ.toOrderHom 0)) (nd (θ.toOrderHom 2))).app (op ⦋1⦌) (ComposableArrows.mk₁
        (detour (θ.toOrderHom 0) (θ.toOrderHom 1) (θ.toOrderHom 2)
          (θ.toOrderHom.monotone (by decide)) (θ.toOrderHom.monotone (by decide)))) := by
  refine congrArg ((s.map (nd (θ.toOrderHom 0)) (nd (θ.toOrderHom 2))).app (op ⦋1⦌)) ?_
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun i ↦ ?_)
  fin_cases i
  · refine SimplicialThickening.Path.ext ?_
    change (fun a : ULift.{u} (Fin 3) ↦ (⟨θ.toOrderHom a.down⟩ : ULift.{u} (Fin (l + 1))))
      '' {⟨0⟩, ⟨2⟩} = {⟨θ.toOrderHom 0⟩, ⟨θ.toOrderHom 2⟩}
    simp only [Set.image_insert_eq, Set.image_singleton]
  · refine SimplicialThickening.Path.ext ?_
    change (fun a : ULift.{u} (Fin 3) ↦ (⟨θ.toOrderHom a.down⟩ : ULift.{u} (Fin (l + 1))))
      '' ({⟨0⟩, ⟨1⟩} ∪ {⟨1⟩, ⟨2⟩}) = {⟨θ.toOrderHom 0⟩, ⟨θ.toOrderHom 1⟩} ∪
        {⟨θ.toOrderHom 1⟩, ⟨θ.toOrderHom 2⟩}
    simp only [Set.image_insert_eq, Set.image_singleton, Set.image_union]

private theorem mk₁_detour_eq {l : ℕ} (i j k : Fin (l + 1)) (h : i ≤ j) (h' : j ≤ k)
    (hj : j = i ∨ j = k) : (show (nerve (nd.{u} i ⟶ nd k)) _⦋1⦌ from
      ComposableArrows.mk₁ (detour i j k h h')) =
        (nerve (nd.{u} i ⟶ nd k)).σ 0 (ComposableArrows.mk₀ (path i k (h.trans h'))) := by
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun a ↦ ?_)
  fin_cases a
  · rfl
  · refine SimplicialThickening.Path.ext ?_
    change ({⟨i⟩, ⟨j⟩} ∪ {⟨j⟩, ⟨k⟩} : Set (ULift.{u} (Fin (l + 1)))) = {⟨i⟩, ⟨k⟩}
    rcases hj with rfl | rfl <;> ext x <;> simp

/-- The edge `filler` of a degenerate 2-simplex of the nerve is degenerate. -/
private theorem exists_filler_σ {l : ℕ} (s : (simplicialNerveFunctor.obj C) _⦋l⦌) (θ : ⦋2⦌ ⟶ ⦋l⦌)
    (hθ : θ.toOrderHom 1 = θ.toOrderHom 0 ∨ θ.toOrderHom 1 = θ.toOrderHom 2) :
    ∃ v, filler ((simplicialNerveFunctor.obj C).map θ.op s) =
      (obj ((simplicialNerveFunctor.obj C).map θ.op s) 0 ⟶[SSet.{u}]
        obj ((simplicialNerveFunctor.obj C).map θ.op s) 2).σ 0 v :=
  ⟨_, (filler_map s θ).trans ((congrArg ((s.map (nd (θ.toOrderHom 0))
    (nd (θ.toOrderHom 2))).app (op ⦋1⦌)) (mk₁_detour_eq _ _ _ _ _ hθ)).trans
      (SSet.σ_naturality_apply (s.map (nd (θ.toOrderHom 0)) (nd (θ.toOrderHom 2))) 0 _))⟩

private theorem filler_map_app (F : C ⟶ D) (s : (simplicialNerveFunctor.obj C) _⦋2⦌) :
    filler ((simplicialNerveFunctor.map F).app _ s) = (F.map _ _).app _ (filler s) :=
  rfl

private instance mono_identityCollageFst_map (x y : simplicialCollage (𝟙 C)) :
    Mono ((SimplicialEnrichedCollage.identityCollageFst C).map x y) := by
  rcases x with a | a <;> rcases y with b | b
  · exact inferInstanceAs (Mono (𝟙 _))
  · exact inferInstanceAs (Mono (𝟙 _))
  · refine ⟨fun f g _ ↦ ?_⟩
    ext n x
    exact (f.app n x).property.elim
  · exact inferInstanceAs (Mono (𝟙 _))

private theorem eq_σ_δ {K : SSet.{u}} (x : K _⦋1⦌) (v : K _⦋0⦌) (h : x = K.σ 0 v) :
    x = K.σ 0 (K.δ 0 x) := by
  subst h
  exact congrArg _ (SSet.δ_comp_σ_self_apply (0 : Fin 1) v).symm

private theorem exists_filler_of_mono (F : C ⟶ D) (hF : ∀ x y, Mono (F.map x y))
    (s : (simplicialNerveFunctor.obj C) _⦋2⦌)
    (hs : ∃ v, filler ((simplicialNerveFunctor.map F).app _ s) =
      (obj ((simplicialNerveFunctor.map F).app _ s) 0 ⟶[SSet.{u}]
        obj ((simplicialNerveFunctor.map F).app _ s) 2).σ 0 v) :
    ∃ v, filler s = (obj s 0 ⟶[SSet.{u}] obj s 2).σ 0 v := by
  obtain ⟨v, hv⟩ := hs
  let K := (obj s 0 ⟶[SSet.{u}] obj s 2)
  refine ⟨K.δ 0 (filler s), ?_⟩
  have := hF (obj s 0) (obj s 2)
  have h : Mono ((F.map (obj s 0) (obj s 2)).app (op ⦋1⦌)) := inferInstance
  refine (mono_iff_injective _).1 h ?_
  refine (eq_σ_δ _ _ hv).trans ?_
  exact ((SSet.σ_naturality_apply (F.map (obj s 0) (obj s 2)) 0 _).trans
    (congrArg _ (SSet.δ_naturality_apply (F.map (obj s 0) (obj s 2)) 0 _))).symm

open FibrantArrow in
/-- The value of the cylinder at a 2-simplex whose component in the nerve is degenerate has a
degenerate edge `filler`. -/
theorem FibrantArrow.exists_filler_cylinder (B : SmallSimplicialCategory.{u}) {l : ℕ}
    (s : (simplicialNerveFunctor.obj (FibrantArrow.category B)) _⦋l⦌) (θ : ⦋2⦌ ⟶ ⦋l⦌)
    (hθ : θ.toOrderHom 1 = θ.toOrderHom 0 ∨ θ.toOrderHom 1 = θ.toOrderHom 2)
    (z : (simplicialNerveFunctor.obj (FibrantArrow.category B) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌)
    (hz : z.1 = (simplicialNerveFunctor.obj (FibrantArrow.category B)).map θ.op s) :
    ∃ v, filler ((FibrantArrow.cylinder B).app _ z) =
      (obj ((FibrantArrow.cylinder B).app _ z) 0 ⟶[SSet.{u}]
        obj ((FibrantArrow.cylinder B).app _ z) 2).σ 0 v := by
  let t := (coherentIdentityCollageIso (FibrantArrow.category B)).inv.app _ z
  have ht : (simplicialNerveFunctor.map (identityCollageCategoryProjection _)).app _ t =
      (simplicialNerveFunctor.obj (FibrantArrow.category B)).map θ.op s := by
    have h : (coherentIdentityCollageIso (FibrantArrow.category B)).inv ≫
        simplicialNerveFunctor.map (identityCollageCategoryProjection _) = fst _ _ := by
      rw [Iso.inv_comp_eq, coherentIdentityCollageIso_hom_fst]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋2⦌)) z).trans
      (show NatTrans.app (fst (simplicialNerveFunctor.obj (FibrantArrow.category B))
        (Δ[1] : SSet.{u}))
        (op ⦋2⦌) z = _ from hz)
  obtain ⟨v, hv⟩ := exists_filler_of_mono (identityCollageCategoryProjection _)
    mono_identityCollageFst_map t (ht ▸ exists_filler_σ s θ hθ)
  let F : simplicialCollage (𝟙 (FibrantArrow.category B)) ⟶ B :=
    (show simplicialCollage (𝟙 (FibrantArrow.category B)) ⟶ simplicialCollage (𝟙 _) from
      SimplicialEnrichedCollage.identityCollageMap (𝟙 (FibrantArrow.category B))) ≫
      (show simplicialCollage (𝟙 (FibrantArrow.category B)) ⟶ B from
        SimplicialEnrichedCollage.desc (𝟙 (category B)) (srcFunctor B) (tgtFunctor B)
          (transformation B))
  have hF : (FibrantArrow.cylinder B).app _ z = (simplicialNerveFunctor.map F).app _ t := by
    have h : FibrantArrow.cylinder B = (coherentIdentityCollageIso (FibrantArrow.category B)).inv ≫
        simplicialNerveFunctor.map F :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (simplicialNerveFunctor.map_comp _ _).symm)
    rw [h]
    rfl
  rw [hF]
  refine ⟨(F.map _ _).app _ v, (congrArg ((F.map _ _).app (op ⦋1⦌)) hv).trans ?_⟩
  exact SSet.σ_naturality_apply (F.map (obj t 0) (obj t 2)) 0 v

end Filler

/-! ### Strict squares -/

section Squares

variable (s : (simplicialNerveFunctor.obj (FibrantArrow.category catInfinitySimplicial.{u})) _⦋1⦌)

/-- The source of a strictly commutative square. -/
noncomputable abbrev squareSource : FibrantArrow catInfinitySimplicial.{u} := obj s 0

/-- The target of a strictly commutative square. -/
noncomputable abbrev squareTarget : FibrantArrow catInfinitySimplicial.{u} := obj s 1

/-- The functor between the sources of the arrows of a strictly commutative square. -/
@[expose]
noncomputable def squareSrc : (show SmallQuasicategory.{u} from (squareSource s).src).1 ⟶
    (show SmallQuasicategory.{u} from (squareTarget s).src).1 :=
  homVertexEquiv _ _ ((FibrantArrow.homSrc (squareSource s) (squareTarget s)).app _
    (arrow s 0 1 (by decide)))

/-- The functor between the targets of the arrows of a strictly commutative square. -/
@[expose]
noncomputable def squareTgt : (show SmallQuasicategory.{u} from (squareSource s).tgt).1 ⟶
    (show SmallQuasicategory.{u} from (squareTarget s).tgt).1 :=
  homVertexEquiv _ _ ((FibrantArrow.homTgt (squareSource s) (squareTarget s)).app _
    (arrow s 0 1 (by decide)))

private theorem exists_homotopy_of_eq {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    {k : C₀.1 ⟶ C₂.1} (e : k = f ≫ g) {h : SSet.Homotopy (f ≫ g) (f ≫ g)}
    (H : IsTriangle τ f g (f ≫ g) h) (hh : natTransHom h = 𝟙 _) :
    ∃ h' : SSet.Homotopy k (f ≫ g), IsTriangle τ f g k h' ∧
      natTransHom h' = eqToHom (congrArg functorHomotopyObj e) := by
  subst e
  exact ⟨h, H, hh⟩

/-- If the edge `filler` of both triangles of a square in `Cat∞` is degenerate, then the square is
represented by the identity isomorphism of a strictly commutative square. -/
theorem exists_represents_eqToIso (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u})
    (h₁ : ∃ v, filler (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ)) =
      (obj (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ)) 0 ⟶[SSet.{u + 1}]
        obj (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ)) 2).σ 0 v)
    (h₂ : ∃ v, filler (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ)) =
      (obj (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ)) 0 ⟶[SSet.{u + 1}]
        obj (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ)) 2).σ 0 v) :
    ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
      (G' : C'.1 ⟶ D'.1) (w : G ≫ V = U ≫ G'),
      Represents σ (eqToIso (congrArg functorHomotopyObj w)) := by
  obtain ⟨C, D, D', G, V, h, H, hh⟩ := exists_isTriangle_of_filler _ h₁
  obtain ⟨C₁, C', D₁', U, G', h', H', hh'⟩ := exists_isTriangle_of_filler _ h₂
  have e : (⟨C, D', G ≫ V⟩ : Σ C D : SmallQuasicategory.{u}, C.1 ⟶ D.1) = ⟨C₁, D₁', U ≫ G'⟩ := by
    apply edgeEquiv_symm_injective
    rw [← H.edges.2.2, ← H'.edges.2.2]
    have h (i : Fin 2) : stdSimplex.{u + 1}.map (SimplexCategory.δ 1) ≫ stdSimplex.σ i = 𝟙 _ := by
      refine (stdSimplex.{u + 1}.map_comp _ _).symm.trans ((congrArg _ ?_).trans
        (stdSimplex.{u + 1}.map_id _))
      fin_cases i
      · exact SimplexCategory.δ_comp_σ_succ (i := 0)
      · exact SimplexCategory.δ_comp_σ_self (i := 1)
    have h' (i j : Fin 2) : stdSimplex.{u + 1}.δ 1 ≫ lift (stdSimplex.σ i) (stdSimplex.σ j) =
        lift (𝟙 _) (𝟙 _) :=
      (CartesianMonoidalCategory.comp_lift _ _ _).trans (congrArg₂ lift (h i) (h j))
    rw [← Category.assoc, ← Category.assoc, h', h']
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
  have w := eq_of_heq e
  obtain ⟨h₂, H₂, hh₂⟩ := exists_homotopy_of_eq w H' hh'
  exact ⟨C, D, C', D', G, U, V, G', w, G ≫ V, h, h₂, H, H₂, by
    rw [hh, hh₂, Category.id_comp, eqToIso.hom]⟩

private theorem toFunctor_edge (G : FibrantArrow catInfinitySimplicial.{u}) :
    (coherentNerveEdgeOfPoint (eHomEquiv SSet.{u + 1} G.hom)).val =
      ((catInfinity.edgeEquiv G.src G.tgt).symm G.toFunctor).val := by
  refine (congrArg (fun t ↦ (coherentNerveEdgeOfPoint (eHomEquiv SSet.{u + 1} t)).val)
    G.functorHom_toFunctor.symm).trans ?_
  refine (congrArg (fun t ↦ (coherentNerveEdgeOfPoint (C := catInfinitySimplicial.{u})
    (b := G.src) (c := G.tgt) t).val) (eHomEquiv_functorHom _)).trans ?_
  exact (congrArg Subtype.val (coherentNerveEdgeOfPoint_eq (C := catInfinitySimplicial.{u})
    (b := G.src) (c := G.tgt) _)).trans rfl

/-- The functor to the arrows of `Cat∞` sends an arrow to the edge given by its functor. -/
theorem functionSpaceVertexEquiv_symm_toArrows (G : FibrantArrow catInfinitySimplicial.{u}) :
    (functionSpaceVertexEquiv _ _).symm
        ((FibrantArrow.toArrows catInfinitySimplicial.{u}).app _ (FibrantArrow.vertex _ G)) =
      ((catInfinity.edgeEquiv G.src G.tgt).symm G.toFunctor).val :=
  (FibrantArrow.toArrows_vertex _ _).trans (toFunctor_edge _)

private theorem ι_comp_uncurry_toArrows (x : Fin 2) (G : FibrantArrow catInfinitySimplicial.{u})
    (hG : obj ((simplicialNerveFunctor.obj (FibrantArrow.category catInfinitySimplicial.{u})).map
      ((⦋0⦌ : SimplexCategory).const ⦋1⦌ x).op s) 0 = G) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm x)) ≫
      uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows catInfinitySimplicial.{u}) =
        ((catInfinity.edgeEquiv G.src G.tgt).symm G.toFunctor).val := by
  subst hG
  refine Eq.trans ?_ (((LocalEquivalences.functionSpaceVertexEquiv_symm_app
    (FibrantArrow.toArrows catInfinitySimplicial.{u})
    ((simplicialNerveFunctor.obj (FibrantArrow.category catInfinitySimplicial.{u})).map
      ((⦋0⦌ : SimplexCategory).const ⦋1⦌ x).op s)).symm.trans ?_).trans
      (functionSpaceVertexEquiv_symm_toArrows _))
  · rw [uncurry_natural_left, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
      exact (SSet.const_comp _ _).trans (congrArg SSet.const rfl)
  · refine congrArg (fun t ↦ (functionSpaceVertexEquiv _ _).symm
      ((FibrantArrow.toArrows catInfinitySimplicial.{u}).app _ t)) ?_
    exact (Equiv.eq_symm_apply (coherentNerveVertexEquiv _)).2
      (coherentNerveVertexEquiv_eval _)

private theorem lift_comp_uncurry_toArrows (x : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm x)) (𝟙 _) ≫
      uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows catInfinitySimplicial.{u}) =
      SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows _ ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm x) _ := by
  rw [← Category.assoc, comp_evalAtVertex]

/-- The edge `filler` of both triangles of a strictly commutative square is degenerate. -/
theorem exists_filler_toArrows (i j : Fin 2) :
    ∃ v, filler (SSet.yonedaEquiv (lift (stdSimplex.σ i) (stdSimplex.σ j) ≫
        uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows catInfinitySimplicial.{u}))) =
      (obj (SSet.yonedaEquiv (lift (stdSimplex.σ i) (stdSimplex.σ j) ≫
        uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows catInfinitySimplicial.{u}))) 0
          ⟶[SSet.{u + 1}] obj (SSet.yonedaEquiv (lift (stdSimplex.σ i) (stdSimplex.σ j) ≫
        uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows catInfinitySimplicial.{u})))
          2).σ 0 v := by
  let N := simplicialNerveFunctor.obj (FibrantArrow.category catInfinitySimplicial.{u})
  let z : (N ⊗ (Δ[1] : SSet.{u + 1})) _⦋2⦌ := SSet.yonedaEquiv
    (lift (stdSimplex.σ i) (stdSimplex.σ j) ≫ (Δ[1] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm s ≫
      (β_ _ _).hom)
  have hz : (FibrantArrow.cylinder catInfinitySimplicial.{u}).app _ z =
      SSet.yonedaEquiv (lift (stdSimplex.σ i) (stdSimplex.σ j) ≫
        uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows catInfinitySimplicial.{u})) := by
    rw [uncurry_natural_left, FibrantArrow.toArrows, uncurry_curry, ← SSet.yonedaEquiv_comp]
    simp only [Category.assoc]
  rw [← hz]
  refine FibrantArrow.exists_filler_cylinder _ s (SimplexCategory.σ j) ?_ z ?_
  · fin_cases j <;> decide
  · refine Eq.trans (b := SSet.yonedaEquiv ((lift (stdSimplex.σ i) (stdSimplex.σ j) ≫
      (Δ[1] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm s ≫ (β_ _ _).hom) ≫ fst _ _)) rfl ?_
    simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
      CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc]
    rw [stdSimplex.σ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rfl

/-- An edge of `Cat∞` determines its functor. -/
theorem eq_of_edge {C C' D D' : SmallQuasicategory.{u}} {f : C.1 ⟶ D.1} {f' : C'.1 ⟶ D'.1}
    {e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}} (h : e = ((catInfinity.edgeEquiv C D).symm f).val)
    (h' : e = ((catInfinity.edgeEquiv C' D').symm f').val) : C = C' ∧ D = D' ∧ f ≍ f' := by
  cases edgeEquiv_symm_injective (h.symm.trans h')
  exact ⟨rfl, rfl, .rfl⟩

/-- The image of a strictly commutative square in `Fun(Δ¹, Cat∞)` is represented by the identity
isomorphism. -/
theorem represents_toArrows :
    ∃ w : (squareSource s).toFunctor ≫ squareTgt s = squareSrc s ≫ (squareTarget s).toFunctor,
      Represents
        (uncurry (SSet.yonedaEquiv.symm s ≫ FibrantArrow.toArrows catInfinitySimplicial.{u}))
        (eqToIso (congrArg functorHomotopyObj w)) := by
  obtain ⟨C, D, C', D', G, U, V, G', w, H⟩ := exists_represents_eqToIso _
    (exists_filler_toArrows s 1 0) (exists_filler_toArrows s 0 1)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := H.edges
  obtain ⟨hC, hD, hG⟩ := eq_of_edge h₁ (ι_comp_uncurry_toArrows s 0 (squareSource s) rfl)
  obtain ⟨hC', hD', hG'⟩ := eq_of_edge h₂ (ι_comp_uncurry_toArrows s 1 (squareTarget s) rfl)
  obtain ⟨-, -, hU⟩ := eq_of_edge h₃ (f' := squareSrc s) (by
    rw [lift_comp_uncurry_toArrows, FibrantArrow.toArrows_evalAtVertex_zero,
      SSet.yonedaEquiv_symm_comp]
    exact yonedaEquiv_symm_eq_edgeEquiv_symm _)
  obtain ⟨-, -, hV⟩ := eq_of_edge h₄ (f' := squareTgt s) (by
    rw [lift_comp_uncurry_toArrows, FibrantArrow.toArrows_evalAtVertex_one,
      SSet.yonedaEquiv_symm_comp]
    exact yonedaEquiv_symm_eq_edgeEquiv_symm _)
  subst hC hD hC' hD'
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq hG'
  obtain rfl := eq_of_heq hU
  obtain rfl := eq_of_heq hV
  exact ⟨w, H⟩

end Squares

end HigherAlgebra.AdjointableDiagrams
