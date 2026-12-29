module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Mapping spaces that decompose along a family of edges

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category, `f : M ⟶ N`
and `r j : N ⟶ R j` morphisms of `C`, and `e j : y ⟶ z j` edges of `X` over `r j`. The predicate
`IsMappingSpaceProduct p r f x y z e` says that postcomposition with the edges `e j` is a homotopy
equivalence from the part of the mapping space from `x` to `y` over `f` to the product of the parts
of the mapping spaces from `x` to `z j` over `f ≫ r j`.

The predicate is preserved when each `e j` is composed with an invertible edge over an identity. Two
coCartesian lifts of `r j` with source `y` differ by such an edge. Hence the predicate does not
depend on the choice of the edges `e j` as long as they are coCartesian lifts of the morphisms
`r j` (`IsMappingSpaceProduct.of_isCocartesianLift`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} {p : X ⟶ nerve C}

/-! ### CoCartesian lifts of a morphism -/

variable (p) in
/-- The edge `e` is a coCartesian lift of the morphism `f`. -/
def IsCocartesianLift {x y : X _⦋0⦌} (e : Edge x y) {M N : C} (f : M ⟶ N) : Prop :=
  EdgeOver p e f ∧ IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)

variable [X.Quasicategory]

/-- Two coCartesian lifts of the same morphism with the same source differ by an invertible edge
over an identity. -/
theorem IsCocartesianLift.exists_invStruct {y z z' : X _⦋0⦌} {e : Edge y z}
    {e' : Edge y z'} {M N : C} {f : M ⟶ N} (he : IsCocartesianLift p e f)
    (he' : IsCocartesianLift p e' f) :
    ∃ k : Edge z z', Nonempty k.InvStruct ∧ Nonempty (Edge.CompStruct e k e') ∧
      EdgeOver p k (𝟙 N) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨k, hk, τ, h⟩ := exists_invStruct_of_isCocartesianEdge (p := p) e e' he.2 he'.2
    (he.1.trans he'.1.symm)
  refine ⟨k, hk, τ, h.trans ?_⟩
  rw [he.1.target]
  exact nerve.σ₀_mk₀_eq N

/-! ### The product condition -/

variable {M N : C} {x y : X _⦋0⦌} {J : Type u} {R : J → C} {r : ∀ j, N ⟶ R j} {f : M ⟶ N}

variable (p) in
/-- Postcomposition with the edges `e j` is a homotopy equivalence from the part of the mapping
space over `f` to the product of the parts over the morphisms `f ≫ r j`. -/
def IsMappingSpaceProduct (r : ∀ j, N ⟶ R j) (f : M ⟶ N) (x y : X _⦋0⦌) (z : J → X _⦋0⦌)
    (e : ∀ j, Edge y (z j)) : Prop :=
  ∃ φ : (mappingSpaceOver p x y f : SSet.{u}) ⟶
      ∏ᶜ fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u}),
    (∀ j, φ ≫ Pi.π _ j ≫ (mappingSpaceOver p x (z j) (f ≫ r j)).ι =
      (mappingSpaceOver p x y f).ι ≫ rightMappingSpacePostcompose x (e j)) ∧
    HasSimplicialHomotopyInverse φ

/-- If the edges `e j` lie over the morphisms `r j`, then `IsMappingSpaceProduct` says that the map
with the components `mappingSpaceOverPostcompose` is a homotopy equivalence. -/
theorem isMappingSpaceProduct_iff {z : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)}
    (he : ∀ j, EdgeOver p (e j) (r j)) :
    IsMappingSpaceProduct p r f x y z e ↔ HasSimplicialHomotopyInverse
      (Pi.lift fun j ↦ mappingSpaceOverPostcompose (p := p) (f := f) x (e j) (he j) rfl) := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    convert h
    refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [← cancel_mono (mappingSpaceOver p x (z j) (f ≫ r j)).ι, Limits.Pi.lift_comp_π,
      Category.assoc, hφ, mappingSpaceOverPostcompose_ι]
  · exact fun h ↦ ⟨_, fun j ↦ by
      rw [Limits.Pi.lift_comp_π_assoc, mappingSpaceOverPostcompose_ι], h⟩

/-- The predicate `IsMappingSpaceProduct` is preserved when each edge `e j` is composed with an
invertible edge over an identity. -/
theorem IsMappingSpaceProduct.of_invStruct {z z' : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)}
    {e' : ∀ j, Edge y (z' j)} (h : IsMappingSpaceProduct p r f x y z e)
    (he : ∀ j, EdgeOver p (e j) (r j)) (he' : ∀ j, EdgeOver p (e' j) (r j))
    {k : ∀ j, Edge (z j) (z' j)} (I : ∀ j, (k j).InvStruct) (hk : ∀ j, EdgeOver p (k j) (𝟙 (R j)))
    (τ : ∀ j, Edge.CompStruct (e j) (k j) (e' j)) : IsMappingSpaceProduct p r f x y z' e' := by
  rw [isMappingSpaceProduct_iff he] at h
  rw [isMappingSpaceProduct_iff he']
  have kan (z : J → X _⦋0⦌) :
      (∏ᶜ fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  have := kan z
  have := kan z'
  refine hasSimplicialHomotopyInverse_of_homotopy_comp h
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap _ fun j ↦
      hasSimplicialHomotopyInverse_mappingSpaceOverPostcompose x (I j) (f ≫ r j) (hk j))
    (nonempty_homotopy_pi fun j ↦ ?_)
  rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc, Limits.Pi.lift_comp_π]
  exact nonempty_homotopy_mappingSpaceOverPostcompose_comp x (τ j) (he j) (hk j) (he' j) _ _ _

/-- If mapping spaces into `y` decompose along one family of coCartesian lifts, then they decompose
along every other family of coCartesian lifts of the same morphisms. -/
theorem IsMappingSpaceProduct.of_isCocartesianLift
    {z z' : J → X _⦋0⦌} {e : ∀ j, Edge y (z j)}
    {e' : ∀ j, Edge y (z' j)} (h : IsMappingSpaceProduct p r f x y z e)
    (he : ∀ j, IsCocartesianLift p (e j) (r j)) (he' : ∀ j, IsCocartesianLift p (e' j) (r j)) :
    IsMappingSpaceProduct p r f x y z' e' := by
  choose k I τ hk using fun j ↦ (he j).exists_invStruct (he' j)
  exact h.of_invStruct (fun j ↦ (he j).1) (fun j ↦ (he' j).1) (fun j ↦ (I j).some) hk
    fun j ↦ (τ j).some

end HigherAlgebra.Quasicategory
