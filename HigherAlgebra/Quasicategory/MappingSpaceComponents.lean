module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import HigherToposTheory.Chapter6.ProductConnectivity
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherToposTheory.Chapter7.HeytingVanishing
import HigherToposTheory.Chapter7.ShapeMappingTests

/-!
# Components of mapping spaces over a morphism

Two vertices of a mapping space of a quasicategory lie in the same component if and only if the
corresponding edges have the same class in the homotopy category. For a map `p : X ⟶ N(C)` to the
nerve of an ordinary category, the part `mappingSpaceOver p x y f` of a mapping space is the union
of the components that contain an edge over `f`.

Suppose that mapping spaces into `y` decompose along edges `e j : y ⟶ z j` over morphisms `r j`.
On components this says the following. A family of edges `d j : x ⟶ z j` over the morphisms
`f ≫ r j` comes from an edge `g : x ⟶ y` over `f`, and the class of `g` in the homotopy category is
determined by the classes of its composites with the edges `e j`.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (componentSubcomplex rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}}

section

variable [X.Quasicategory] {x y z : X _⦋0⦌}

/-- A triangle with given sides exists if and only if the classes of the sides compose in the
homotopy category. -/
theorem nonempty_compStruct_iff {e : Edge x y} {f : Edge y z} {g : Edge x z} :
    Nonempty (Edge.CompStruct e f g) ↔ homMk e ≫ homMk f = homMk g :=
  ⟨fun ⟨τ⟩ ↦ homMk_comp_homMk τ,
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq⟩

/-- Two edges with common vertex have a composite. -/
theorem exists_compStruct (e : Edge x y) (f : Edge y z) :
    ∃ g : Edge x z, Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨⟨c, hc⟩⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated f.toTruncated
  exact ⟨Edge.ofTruncated c, ⟨Edge.CompStruct.ofTruncated hc⟩⟩

/-- Two vertices of a mapping space lie in the same component if and only if the corresponding edges
have the same class in the homotopy category. -/
theorem π₀_mk_eq_iff_homMk_eq (a b : (rightMappingSpace x y) _⦋0⦌) :
    π₀.mk a = π₀.mk b ↔
      homMk (rightMappingSpaceVertexEquiv x y a) = homMk (rightMappingSpaceVertexEquiv x y b) := by
  rw [← HigherToposTheory.CohomologyProductFunctoriality.sharedRightMappingComponentsEquiv_mk,
    ← HigherToposTheory.CohomologyProductFunctoriality.sharedRightMappingComponentsEquiv_mk,
    EmbeddingLike.apply_eq_iff_eq]

end

variable {C : Type u} [SmallCategory C] {p : X ⟶ nerve C} {M N : C} {f : M ⟶ N} {x y : X _⦋0⦌}

/-- The part of a mapping space over `f` is the union of the components that contain an edge
over `f`. -/
theorem componentSubcomplex_edgeOver_eq (x y : X _⦋0⦌) (f : M ⟶ N) :
    componentSubcomplex (fun c ↦ ∃ a, π₀.mk a = c ∧
      EdgeOver p (rightMappingSpaceVertexEquiv x y a) f) = mappingSpaceOver p x y f := by
  rw [mappingSpaceOver, fullSubcategory_eq_componentSubcomplex fun _ _ ↦ edgeOver_iff_of_edge]
  congr 1
  funext c
  induction c using π₀.rec with | mk b => ?_
  refine propext ⟨?_, fun h ↦ ⟨b, rfl, h⟩⟩
  rintro ⟨a, ha, h⟩
  rw [← ha]
  exact h

/-- Every edge over `f` is a vertex of the part of the mapping space over `f`. -/
private theorem exists_vertex (g : Edge x y) (hg : EdgeOver p g f) :
    ∃ a : (mappingSpaceOver p x y f : SSet.{u}) _⦋0⦌,
      rightMappingSpaceVertexEquiv x y ((mappingSpaceOver p x y f).ι.app _ a) = g :=
  ⟨⟨(rightMappingSpaceVertexEquiv x y).symm g,
    mem_mappingSpaceOver_zero.2 (by rwa [Equiv.apply_symm_apply])⟩, Equiv.apply_symm_apply _ _⟩

private theorem mapπ₀_ι_injective [X.Quasicategory] :
    Function.Injective (mapπ₀ (mappingSpaceOver p x y f).ι) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  intro a b h
  induction a using π₀.rec with | mk a => ?_
  induction b using π₀.rec with | mk b => ?_
  exact (HigherToposTheory.piZero_mk_eq_iff_nonempty_edge a b).2
    (HigherToposTheory.nonempty_edge_fullSubcategory
      ((HigherToposTheory.piZero_mk_eq_iff_nonempty_edge _ _).1 h))

variable [X.Quasicategory] {J : Type u} {R : J → C} {r : ∀ j, N ⟶ R j} {z : J → X _⦋0⦌}
  {e : ∀ j, Edge y (z j)}

/-- The components of the comparison map send an edge `g` to its composites with the `e j`. -/
private theorem homMk_component
    {φ : (mappingSpaceOver p x y f : SSet.{u}) ⟶
      ∏ᶜ fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})}
    (hφ : ∀ j, φ ≫ Pi.π _ j ≫ (mappingSpaceOver p x (z j) (f ≫ r j)).ι =
      (mappingSpaceOver p x y f).ι ≫ rightMappingSpacePostcompose x (e j))
    (a : (mappingSpaceOver p x y f : SSet.{u}) _⦋0⦌) (j : J) :
    homMk (rightMappingSpaceVertexEquiv x (z j) ((mappingSpaceOver p x (z j) (f ≫ r j)).ι.app _
      ((Pi.π (fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})) j).app _ (φ.app _ a)))) =
      homMk (rightMappingSpaceVertexEquiv x y ((mappingSpaceOver p x y f).ι.app _ a)) ≫
        homMk (e j) := by
  have h := ConcreteCategory.congr_hom (congr_app (hφ j) (op ⦋0⦌)) a
  refine Eq.trans (congrArg (fun t ↦ homMk (rightMappingSpaceVertexEquiv x (z j) t)) h) ?_
  exact (homMk_comp_homMk
    (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose_triangle x (e j) _)).symm

/-- If mapping spaces into `y` decompose along the edges `e j`, then edges `d j` over the morphisms
`f ≫ r j` are the composites of one edge over `f` with the edges `e j`. -/
theorem IsMappingSpaceProduct.exists_edge (h : IsMappingSpaceProduct p r f x y z e)
    (d : ∀ j, Edge x (z j)) (hd : ∀ j, EdgeOver p (d j) (f ≫ r j)) :
    ∃ g : Edge x y, EdgeOver p g f ∧ ∀ j, Nonempty (Edge.CompStruct g (e j) (d j)) := by
  obtain ⟨φ, hφ, hinv⟩ := h
  choose t ht using fun j ↦ exists_vertex (d j) (hd j)
  obtain ⟨T, hT⟩ := HigherToposTheory.exists_pi_simplex t
  obtain ⟨c, hc⟩ :=
    (HigherToposTheory.ShapeMappingTests.bijective_mapπ₀_of_hasSimplicialHomotopyInverse
      hinv).2 (π₀.mk T)
  induction c using π₀.rec with | mk a => ?_
  refine ⟨rightMappingSpaceVertexEquiv x y ((mappingSpaceOver p x y f).ι.app _ a),
    mem_mappingSpaceOver_zero.1 a.2, fun j ↦ nonempty_compStruct_iff.2 ?_⟩
  rw [← homMk_component hφ, ← ht, ← π₀_mk_eq_iff_homMk_eq]
  have := congrArg (fun c ↦ mapπ₀ (mappingSpaceOver p x (z j) (f ≫ r j)).ι
    (mapπ₀ (Pi.π _ j) c)) hc
  simp only [mapπ₀_mk] at this
  rwa [hT] at this

/-- If mapping spaces into `y` decompose along the edges `e j`, then the class of an edge over `f`
with target `y` is determined by the classes of its composites with the edges `e j`. -/
theorem IsMappingSpaceProduct.homMk_eq (h : IsMappingSpaceProduct p r f x y z e) {g g' : Edge x y}
    (hg : EdgeOver p g f) (hg' : EdgeOver p g' f)
    (H : ∀ j, homMk g ≫ homMk (e j) = homMk g' ≫ homMk (e j)) : homMk g = homMk g' := by
  obtain ⟨φ, hφ, hinv⟩ := h
  obtain ⟨a, rfl⟩ := exists_vertex g hg
  obtain ⟨b, rfl⟩ := exists_vertex g' hg'
  rw [← π₀_mk_eq_iff_homMk_eq]
  suffices π₀.mk a = π₀.mk b from congrArg (mapπ₀ (mappingSpaceOver p x y f).ι) this
  apply (HigherToposTheory.ShapeMappingTests.bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    hinv).1
  rw [mapπ₀_mk, mapπ₀_mk]
  let q (j) := Pi.π (fun j ↦ (mappingSpaceOver p x (z j) (f ≫ r j) : SSet.{u})) j
  have key (j) : Nonempty (Edge ((q j).app _ (φ.app _ a)) ((q j).app _ (φ.app _ b))) := by
    rw [← HigherToposTheory.piZero_mk_eq_iff_nonempty_edge]
    apply mapπ₀_ι_injective
    rw [mapπ₀_mk, mapπ₀_mk, π₀_mk_eq_iff_homMk_eq, homMk_component hφ, homMk_component hφ]
    exact H j
  obtain ⟨c, -⟩ := HigherToposTheory.exists_pi_edge fun j ↦ (key j).some
  exact π₀.sound c

end HigherAlgebra.Quasicategory
