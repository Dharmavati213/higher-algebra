module

public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest

/-!
# Maps in the homotopy category of the opposite quasicategory

The maps `x ⟶ y` in the homotopy category of a quasicategory `C` correspond to the maps from `y`
to `x` in the homotopy category of the opposite quasicategory. The bijection sends the class of an
edge to the class of the reversed edge and reverses composites. So two objects are isomorphic in
one of the two categories exactly when they are isomorphic in the other one.
-/

public section

open CategoryTheory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet (Edge)
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C : SSet.{u}} {x y z : C _⦋0⦌}

private theorem opEdge_id (x : C _⦋0⦌) :
    opEdge (Edge.id x) = Edge.id (SSet.opObjEquiv (X := C).symm x) := by
  apply Edge.ext
  simp only [opEdge_edge, Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
    show (0 : Fin 1).rev = 0 from rfl]

private theorem opTriangle {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (t : Edge.CompStruct f g h) :
    Nonempty (Edge.CompStruct (opEdge g) (opEdge f) (opEdge h)) :=
  ⟨Edge.CompStruct.mk (SSet.opObjEquiv.symm t.simplex)
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl,
      t.d₀, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl,
      t.d₂, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl,
      t.d₁, opEdge_edge])⟩

private theorem unopTriangle {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (t : Edge.CompStruct (opEdge g) (opEdge f) (opEdge h)) :
    Nonempty (Edge.CompStruct f g h) :=
  ⟨Edge.CompStruct.mk (SSet.opObjEquiv t.simplex)
    (by simp only [SSet.δ_opObjEquiv, show (2 : Fin 3).rev = 0 from rfl,
      t.d₀, opEdge_edge, Equiv.apply_symm_apply])
    (by simp only [SSet.δ_opObjEquiv, show (0 : Fin 3).rev = 2 from rfl,
      t.d₂, opEdge_edge, Equiv.apply_symm_apply])
    (by simp only [SSet.δ_opObjEquiv, show (1 : Fin 3).rev = 1 from rfl,
      t.d₁, opEdge_edge, Equiv.apply_symm_apply])⟩

/-- Every edge of the opposite simplicial set is a reversed edge. -/
theorem opEdge_surjective : Function.Surjective (opEdge (x := x) (y := y)) := fun f ↦
  ⟨Edge.mk (SSet.opObjEquiv f.edge) (by simp [SSet.δ_opObjEquiv, f.tgt_eq])
    (by simp [SSet.δ_opObjEquiv, f.src_eq]), Edge.ext (Equiv.symm_apply_apply _ _)⟩

variable [C.Quasicategory]

/-- Reversed edges compose to a reversed edge exactly when the original edges compose. -/
theorem homMk_opEdge_comp_iff {f : Edge x y} {g : Edge y z} {h : Edge x z} :
    homMk (opEdge g) ≫ homMk (opEdge f) = homMk (opEdge h) ↔ homMk f ≫ homMk g = homMk h := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  constructor
  · intro w
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
    exact SSet.HomotopyCategory.homMk_comp_homMk (unopTriangle t).some
  · intro w
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
    exact SSet.HomotopyCategory.homMk_comp_homMk (opTriangle t).some

/-- Two edges have the same class in the homotopy category exactly when the reversed edges do. -/
theorem homMk_opEdge_eq_iff {f g : Edge x y} :
    homMk (opEdge f) = homMk (opEdge g) ↔ homMk f = homMk g := by
  have h := homMk_opEdge_comp_iff (f := Edge.id x) (g := f) (h := g)
  rwa [opEdge_id, SSet.HomotopyCategory.homMk_id, SSet.HomotopyCategory.homMk_id,
    Category.comp_id, Category.id_comp] at h

/-- The maps `x ⟶ y` in the homotopy category correspond to the maps from `y` to `x` in the
homotopy category of the opposite quasicategory. -/
theorem exists_opHomEquiv (x y : C _⦋0⦌) :
    ∃ e : (mk x ⟶ mk y) ≃
        (mk (X := C.op) (SSet.opObjEquiv.symm y) ⟶ mk (SSet.opObjEquiv.symm x)),
      ∀ f : Edge x y, e (homMk f) = homMk (opEdge f) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h (φ : mk x ⟶ mk y) : ∃ f : Edge x y, homMk f = φ := exists_edge_of_homotopyCategory_hom φ
  choose r hr using h
  refine ⟨Equiv.ofBijective (fun φ ↦ homMk (opEdge (r φ))) ⟨fun φ ψ hφ ↦ ?_, fun φ ↦ ?_⟩,
    fun f ↦ homMk_opEdge_eq_iff.2 (hr _)⟩
  · rw [← hr φ, ← hr ψ]
    exact homMk_opEdge_eq_iff.1 hφ
  · obtain ⟨f, rfl⟩ : ∃ f : Edge _ _, homMk f = φ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨f, rfl⟩ := opEdge_surjective f
    exact ⟨homMk f, homMk_opEdge_eq_iff.2 (hr _)⟩

/-- There is only one map between two objects of the opposite quasicategory exactly when there is
only one map between the original objects. -/
theorem subsingleton_hom_op_iff :
    Subsingleton (mk (X := C.op) (SSet.opObjEquiv.symm y) ⟶ mk (SSet.opObjEquiv.symm x)) ↔
      Subsingleton (mk x ⟶ mk y) :=
  (exists_opHomEquiv x y).choose.subsingleton_congr.symm

/-- Postcomposition with an edge is bijective exactly when precomposition with the reversed edge
is. -/
theorem bijective_opEdge_comp_iff (f : Edge x y) :
    Function.Bijective (fun φ : mk (X := C.op) (SSet.opObjEquiv.symm x) ⟶
        mk (SSet.opObjEquiv.symm z) ↦ homMk (opEdge f) ≫ φ) ↔
      Function.Bijective (fun φ : mk z ⟶ mk x ↦ φ ≫ homMk f) := by
  obtain ⟨e, he⟩ := exists_opHomEquiv z x
  obtain ⟨e', he'⟩ := exists_opHomEquiv z y
  rw [← e'.comp_bijective, ← e.bijective_comp]
  refine iff_of_eq (congrArg _ (funext fun φ ↦ ?_))
  obtain ⟨g, rfl⟩ : ∃ g : Edge z x, homMk g = φ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨h, hh⟩ : ∃ h : Edge z y, homMk h = homMk g ≫ homMk f :=
    exists_edge_of_homotopyCategory_hom (homMk g ≫ homMk f)
  simp only [Function.comp_apply, he, ← hh, he']
  exact homMk_opEdge_comp_iff.2 hh.symm

omit [C.Quasicategory] in
/-- Two objects of the opposite quasicategory are isomorphic in the homotopy category exactly when
the original objects are. -/
theorem nonempty_iso_op_iff :
    Nonempty (mk (X := C.op) (SSet.opObjEquiv.symm x) ≅ mk (SSet.opObjEquiv.symm y)) ↔
      Nonempty (mk x ≅ mk y) :=
  ⟨fun ⟨i⟩ ↦ ⟨((opHomotopyToOp C).mapIso i).unop.symm⟩,
    fun ⟨i⟩ ↦ ⟨(opToOpHomotopy C).mapIso i.symm.op⟩⟩

end HigherAlgebra.Quasicategories
