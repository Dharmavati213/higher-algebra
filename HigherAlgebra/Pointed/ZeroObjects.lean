module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Pointed.CofiberSequences
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# Invariance of zero objects

Zero objects of a quasicategory are isomorphic in the homotopy category, and every object
isomorphic to a zero object is one. Categorical equivalences preserve and reflect zero objects.
An object is zero exactly when it is zero in the opposite quasicategory.
-/

public section

open CategoryTheory HigherToposTheory Opposite
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- An object isomorphic to a zero object in the homotopy category is a zero object. -/
theorem isZero_of_nonempty_iso {x y : C _⦋0⦌} (hx : IsZero C x)
    (h : Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y)) : IsZero C y :=
  isZero_of_isFinal hx (isFinal_of_nonempty_iso hx.2 h)

/-- Any two zero objects are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isZero {x y : C _⦋0⦌} (hx : IsZero C x) (hy : IsZero C y) :
    Nonempty (SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx.2).isTerminal_homotopyCategory
  obtain ⟨t'⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy.2).isTerminal_homotopyCategory
  exact ⟨t.uniqueUpToIso t'⟩

/-- A categorical equivalence preserves and reflects zero objects. -/
theorem isZero_app_iff_of_categoricalEquivalences {F : C ⟶ D}
    (hF : SSet.categoricalEquivalences F) (x : C _⦋0⦌) :
    IsZero D (F.app (op ⦋0⦌) x) ↔ IsZero C x :=
  (and_congr (ZeroToposDisjointCoproducts.isInitial_iff_of_categoricalEquivalences hF x)
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hF x)).symm

/-- An object is zero in the opposite quasicategory exactly when it is zero. -/
theorem isZero_op_iff (x : C _⦋0⦌) : IsZero C.op (SSet.opObjEquiv.symm x) ↔ IsZero C x := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have : C.op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let F : C.op.op ⟶ C := (SSet.opFunctorCompOpFunctorIso.app C).hom
  have h := ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso F)
    (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x))
  exact ⟨fun k => ⟨k.2, h.1 k.1⟩, fun k => ⟨h.2 k.2, k.1⟩⟩

end HigherAlgebra.Pointed
