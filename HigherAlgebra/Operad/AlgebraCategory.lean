module

public import HigherAlgebra.Operad.OperadMap
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
import HigherAlgebra.Quasicategory.MapsOver
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian

/-!
# The ∞-category of algebras

Let `p : X ⟶ N(Fin∗)` and `q : Y ⟶ N(Fin∗)` be maps to the nerve of the category of finite pointed
sets. The simplicial set `algebraSubcomplex p q` is the full simplicial subset of the maps from `X`
to `Y` over `N(Fin∗)` whose vertices are maps of ∞-operads.

If `Y` is a quasicategory, then the maps over `N(Fin∗)` form a quasicategory, the condition to be a
map of ∞-operads is invariant under equivalence, and `algebraSubcomplex p q` is a quasicategory.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (fullSubcategory mem_fullSubcategory_obj_zero overMappingSpace
  overMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})

/-- The property of an object of the homotopy category of maps over the nerve of the category of
finite pointed sets to be a map of ∞-operads. -/
noncomputable def operadMapProperty :
    ObjectProperty (overMappingSpace (Over.mk p) (Over.mk q)).HomotopyCategory := fun F ↦
  IsOperadMap p q
    (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) (HomotopyCategory.objEquiv F)).left

/-- The full simplicial subset of the maps over the nerve of the category of finite pointed sets
whose vertices are maps of ∞-operads. -/
noncomputable def algebraSubcomplex : (overMappingSpace (Over.mk p) (Over.mk q)).Subcomplex :=
  fullSubcategory _ (operadMapProperty p q)

variable {p q}

/-- The vertices of `algebraSubcomplex p q` are the maps of ∞-operads. -/
theorem mem_algebraSubcomplex_zero {A : (overMappingSpace (Over.mk p) (Over.mk q)) _⦋0⦌} :
    A ∈ (algebraSubcomplex p q).obj (op ⦋0⦌) ↔
      IsOperadMap p q (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) A).left :=
  mem_fullSubcategory_obj_zero _ A

/-- A map is a map of ∞-operads if and only if it is given by a vertex of
`algebraSubcomplex p q`. -/
theorem isOperadMap_iff_exists_mem {F : X ⟶ Y} :
    IsOperadMap p q F ↔ ∃ A ∈ (algebraSubcomplex p q).obj (op ⦋0⦌),
      (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) A).left = F := by
  refine ⟨fun h ↦ ⟨(overMappingSpaceVertexEquiv _ _).symm (Over.homMk F h.1), ?_, ?_⟩, ?_⟩
  · rw [mem_algebraSubcomplex_zero, Equiv.apply_symm_apply]
    exact h
  · rw [Equiv.apply_symm_apply]
    rfl
  · rintro ⟨A, hA, rfl⟩
    exact mem_algebraSubcomplex_zero.1 hA

variable [Y.Quasicategory]

variable (p q) in
/-- Maps over the nerve of the category of finite pointed sets to a quasicategory form a
quasicategory. -/
instance quasicategory_overMappingSpace_nerve :
    (overMappingSpace (Over.mk p) (Over.mk q)).Quasicategory :=
  have : InnerFibration (Over.mk q).hom :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
  HigherToposTheory.PointwiseKanExtension.quasicategory_sectionSpace_of_innerFibration _ _

/-- A map over the nerve of the category of finite pointed sets that is equivalent to a map of
∞-operads is a map of ∞-operads. -/
instance isClosedUnderIsomorphisms_operadMapProperty :
    (operadMapProperty p q).IsClosedUnderIsomorphisms where
  of_iso {A B} i hA := by
    have : InnerFibration q := (HigherToposTheory.innerFibration_nerve_iff_quasicategory q).2 ‹_›
    have : (Over.mk q).left.Quasicategory := ‹Y.Quasicategory›
    obtain ⟨H, -, hH⟩ := exists_homotopy_of_iso (F := HomotopyCategory.objEquiv A)
      (G := HomotopyCategory.objEquiv B) i
    have w (C) : (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) C).left ≫ q = p :=
      Over.w (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) C)
    refine ⟨w _, fun e he ↦ ⟨?_, ?_⟩⟩
    · rw [Category.assoc, w]
      exact he.1
    · exact (isCocartesianEdge_comp_iff_of_homotopy (q := q) H hH e).1 (hA.2 e he).2

variable (p q) in
/-- Maps of ∞-operads form a quasicategory. -/
instance quasicategory_algebraSubcomplex : (algebraSubcomplex p q : SSet.{u}).Quasicategory :=
  HigherToposTheory.fullSubcategory_quasicategory (operadMapProperty p q)

end HigherAlgebra.Operad
