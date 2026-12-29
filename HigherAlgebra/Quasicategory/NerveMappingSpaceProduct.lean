module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.Quasicategory.NerveCocartesianEdges
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Lifts and mapping spaces for the nerve of a functor

Let `F : E ⥤ C` be a functor of ordinary categories. We express the notions for maps to the nerve of
`C` in terms of `F`, in the case of the map of nerves.

* An edge lies over `f` exactly when the corresponding morphism of `E` lifts `f`.
* A strongly coCartesian lift of `f` gives a coCartesian lift.
* The part of the mapping space from `a` to `b` over `f` is discrete, and its vertices are the lifts
  of `f`. Hence `IsMappingSpaceProduct` holds for morphisms `e j : b ⟶ z j` over `r j` if each
  family of lifts `a ⟶ z j` of `f ≫ r j` is induced by exactly one lift `a ⟶ b` of `f`.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {E C : Type u} [SmallCategory E] [SmallCategory C] {F : E ⥤ C}

/-- The object of the nerve given by `a` lies over the object `M` exactly when `F` sends `a` to
`M`. -/
theorem nerveMap_app_mk₀_eq_iff {a : E} {M : C} :
    (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm a) = ComposableArrows.mk₀ M ↔ F.obj a = M := by
  constructor
  · exact fun h ↦ congrArg nerveEquiv h
  · rintro rfl
    exact ComposableArrows.ext₀ rfl

/-- An edge of the nerve lies over `f` exactly when the corresponding morphism lifts `f`. -/
theorem edgeOver_nerveMap_iff {a b : E} {φ : a ⟶ b} {M N : C} {f : M ⟶ N} :
    EdgeOver (nerveMap.{u, u} F) (nerve.edgeMk φ) f ↔ F.IsHomLift f φ := by
  have key : (nerveMap F).app (op ⦋1⦌) (nerve.edgeMk φ).edge = ComposableArrows.mk₁ (F.map φ) :=
    nerveMap_app_mk₁ F φ
  constructor
  · intro h
    obtain rfl := nerveMap_app_mk₀_eq_iff.1 h.source
    obtain rfl := nerveMap_app_mk₀_eq_iff.1 h.target
    obtain rfl : F.map φ = f := mk₁_injective (key.symm.trans h)
    infer_instance
  · rintro ⟨⟩
    exact key

/-- A strongly coCartesian lift of `f` gives a coCartesian lift of `f` in the nerve. -/
theorem isCocartesianLift_nerveMap {a b : E} (φ : a ⟶ b) {M N : C} (f : M ⟶ N)
    [h : F.IsStronglyCocartesian f φ] :
    IsCocartesianLift (nerveMap.{u, u} F) (nerve.edgeMk φ) f := by
  refine ⟨edgeOver_nerveMap_iff.2 inferInstance, ?_⟩
  subst_hom_lift F f φ
  exact isCocartesianEdge_nerveMap F φ

/-! ### Discrete simplicial sets -/

/-- Simplicial operators of `A` with the same source and target agree. -/
private def IsDiscrete (A : SSet.{u}) : Prop :=
  ∀ ⦃m n : SimplexCategoryᵒᵖ⦄ (f g : m ⟶ n) (s : A.obj m), A.map f s = A.map g s

private theorem IsDiscrete.isIso {A B : SSet.{u}} (hA : IsDiscrete A) (hB : IsDiscrete B)
    (φ : A ⟶ B) (h : Function.Bijective (φ.app (op ⦋0⦌))) : IsIso φ := by
  have key {A : SSet.{u}} (hA : IsDiscrete A) {n : SimplexCategoryᵒᵖ} (s : A.obj n) :
      A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact (hA _ (𝟙 _) s).trans (by simp)
  have nat {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (s : A.obj m) :
      φ.app n (A.map f s) = B.map f (φ.app m s) := ConcreteCategory.congr_hom (φ.naturality f) s
  have (n : SimplexCategoryᵒᵖ) : IsIso (φ.app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun s t hst ↦ ?_, fun b ↦ ?_⟩
    · rw [← key hA s, ← key hA t, h.1 (a₁ := A.map _ s) (a₂ := A.map _ t)
        ((nat _ s).trans ((congrArg _ hst).trans (nat _ t).symm))]
    · obtain ⟨a, ha⟩ := h.2 (B.map (SimplexCategory.const ⦋0⦌ n.unop 0).op b)
      exact ⟨A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op a, by rw [nat, ha, key hB b]⟩
  exact NatIso.isIso_of_isIso_app φ

private theorem pi_ext {J : Type u} {B : J → SSet.{u}} {n : SimplexCategoryᵒᵖ}
    {s t : (∏ᶜ B : SSet.{u}).obj n} (h : ∀ j, (Pi.π B j).app n s = (Pi.π B j).app n t) :
    s = t := by
  apply SSet.yonedaEquiv.symm.injective
  refine Pi.hom_ext _ _ fun j ↦ ?_
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  exact congrArg _ (h j)

private theorem isDiscrete_pi {J : Type u} {B : J → SSet.{u}} (h : ∀ j, IsDiscrete (B j)) :
    IsDiscrete (∏ᶜ B) := fun m n f g s ↦ pi_ext fun j ↦ by
  have nat (f : m ⟶ n) := ConcreteCategory.congr_hom ((Pi.π B j).naturality f) s
  exact (nat f).trans ((h j f g _).trans (nat g).symm)

private theorem hasSimplicialHomotopyInverse_of_isIso {A B : SSet.{u}} (φ : A ⟶ B) [IsIso φ] :
    HasSimplicialHomotopyInverse φ :=
  ⟨inv φ, ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst _ _)
      (by rw [IsIso.hom_inv_id, ι₀_fst]) (by rw [ι₁_fst])⟩,
    ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst _ _)
      (by rw [IsIso.inv_hom_id, ι₀_fst]) (by rw [ι₁_fst])⟩⟩

/-! ### Mapping spaces -/

private theorem isMappingSpaceProduct_of_existsUnique {p : nerve E ⟶ nerve C} {J : Type u}
    {M N : C} {R : J → C} {r : ∀ j, N ⟶ R j} {f : M ⟶ N} {x y : (nerve E) _⦋0⦌}
    {z : J → (nerve E) _⦋0⦌} {e : ∀ j, Edge y (z j)} (he : ∀ j, EdgeOver p (e j) (r j))
    (H : ∀ g : ∀ j, Edge x (z j), (∀ j, EdgeOver p (g j) (f ≫ r j)) →
      ∃! h : Edge x y, EdgeOver p h f ∧ ∀ j, Nonempty (Edge.CompStruct h (e j) (g j))) :
    IsMappingSpaceProduct p r f x y z e := by
  rw [isMappingSpaceProduct_iff he]
  have τ (j) := LeanFormalizations.Quasicategories.rightMappingSpacePostcompose_triangle x (e j)
  have disc (y : (nerve E) _⦋0⦌) {N : C} (f : M ⟶ N) :
      IsDiscrete (mappingSpaceOver p x y f : SSet.{u}) :=
    fun _ _ g h s ↦ Subtype.ext (rightMappingSpace_nerve_map_eq g h s.val)
  set φ := Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) (f := f) x (e j) (he j) rfl
  let π (j) := Pi.π (fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})) j
  have hφ' (j) : φ ≫ π j =
      mappingSpaceOverPostcompose (p := p) (f := f) x (e j) (he j) rfl := Limits.Pi.lift_comp_π _ j
  have hφ (s) (j) : (π j).app (op ⦋0⦌) (φ.app (op ⦋0⦌) s) =
      (mappingSpaceOverPostcompose (p := p) (f := f) x (e j) (he j) rfl).app (op ⦋0⦌) s :=
    ConcreteCategory.congr_hom (congr_app (hφ' j) (op ⦋0⦌)) s
  have : IsIso φ := by
    refine (disc y f).isIso (isDiscrete_pi fun j ↦ disc (z j) (f ≫ r j)) φ
      ⟨fun s t hst ↦ ?_, fun c ↦ ?_⟩
    · have hs := mem_vertexSubcomplex_zero.1 s.property
      have ht := mem_vertexSubcomplex_zero.1 t.property
      have key (j) : (rightMappingSpacePostcompose x (e j)).app _ s.val =
          (rightMappingSpacePostcompose x (e j)).app _ t.val :=
        congrArg Subtype.val ((hφ s j).symm.trans ((congrArg _ hst).trans (hφ t j)))
      refine Subtype.ext ((rightMappingSpaceVertexEquiv x y).injective ?_)
      exact (H _ fun j ↦ (he j).postcompose hs).unique ⟨hs, fun j ↦ ⟨τ j s.val⟩⟩
        ⟨ht, fun j ↦ ⟨key j ▸ τ j t.val⟩⟩
    · let c' (j) := (π j).app (op ⦋0⦌) c
      obtain ⟨h, ⟨hh, σ⟩, -⟩ := H (fun j ↦ rightMappingSpaceVertexEquiv x (z j) (c' j).val)
        fun j ↦ mem_vertexSubcomplex_zero.1 (c' j).property
      obtain ⟨s, rfl⟩ := (rightMappingSpaceVertexEquiv x y).surjective h
      refine ⟨⟨s, mem_vertexSubcomplex_zero.2 hh⟩, pi_ext fun j ↦ (hφ _ j).trans ?_⟩
      refine Subtype.ext ((rightMappingSpaceVertexEquiv x (z j)).injective ?_)
      apply nerve.homEquiv.injective
      exact (nerve.homEquiv_comp (τ j s)).symm.trans (nerve.homEquiv_comp (σ j).some)
  exact hasSimplicialHomotopyInverse_of_isIso φ

/-- Suppose that the morphisms `e j : b ⟶ z j` lift `r j`, and that every family of lifts
`g j : a ⟶ z j` of the morphisms `f ≫ r j` has the form `h ≫ e j` for exactly one lift `h : a ⟶ b`
of `f`. Then the part over `f` of the mapping space from `a` to `b` is the product of the parts over
`f ≫ r j` of the mapping spaces from `a` to `z j`. -/
theorem isMappingSpaceProduct_nerveMap {J : Type u} {M N : C} {R : J → C} {r : ∀ j, N ⟶ R j}
    {f : M ⟶ N} {a b : E} {z : J → E} (e : ∀ j, b ⟶ z j) [he : ∀ j, F.IsHomLift (r j) (e j)]
    (H : ∀ g : ∀ j, a ⟶ z j, (∀ j, F.IsHomLift (f ≫ r j) (g j)) →
      ∃! h : a ⟶ b, F.IsHomLift f h ∧ ∀ j, h ≫ e j = g j) :
    IsMappingSpaceProduct (nerveMap.{u, u} F) r f (nerveEquiv.symm a) (nerveEquiv.symm b)
      (fun j ↦ nerveEquiv.symm (z j)) fun j ↦ nerve.edgeMk (e j) := by
  refine isMappingSpaceProduct_of_existsUnique (fun j ↦ edgeOver_nerveMap_iff.2 (he j))
    fun g hg ↦ ?_
  choose g' hg' using fun j ↦ nerve.edgeMk_surjective (g j)
  obtain rfl : (fun j ↦ nerve.edgeMk (g' j)) = g := funext hg'
  obtain ⟨h, ⟨hh, hc⟩, hu⟩ := H g' fun j ↦ edgeOver_nerveMap_iff.1 (hg j)
  refine ⟨nerve.edgeMk h, ⟨edgeOver_nerveMap_iff.2 hh, fun j ↦
    (nerve.nonempty_compStruct_iff _ _ _).2 (hc j)⟩, fun k ⟨hk, hk'⟩ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := nerve.edgeMk_surjective k
  exact congrArg _ (hu k ⟨edgeOver_nerveMap_iff.1 hk, fun j ↦
    (nerve.nonempty_compStruct_iff _ _ _).1 (hk' j)⟩)

end HigherAlgebra.Quasicategory
