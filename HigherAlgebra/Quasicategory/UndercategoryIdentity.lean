module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.WeakContractibility
public import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.IdempotentCompletionInitial
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# Full subcategories containing the identity in an undercategory

We allow the undercategory to be presented by an isomorphic simplicial set,
for example by pulling its projection back along an isomorphism.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsInitial IsFinal pointUndercategoryIdentity
  isInitial_pointUndercategoryIdentity)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- A full subcategory of the undercategory at `x` is weakly contractible if
it contains the vertex of the identity arrow of `x`. -/
theorem isWeaklyContractible_fullSubcategory_of_contains_identity
    {C A : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    (π : A ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) [IsIso π]
    (P : ObjectProperty A.HomotopyCategory)
    (h : ∀ a : A _⦋0⦌,
      (simplicialUndercategoryVertexEquiv (SSet.const (X := Δ[0]) x)
        (π.app (op ⦋0⦌) a)).val = SSet.const x → P (HomotopyCategory.mk a)) :
    IsWeaklyContractible (fullSubcategory A P : SSet.{u}) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let i := asIso π ≪≫ simplicialUndercategoryIsoShared p
  let a := i.inv.app (op ⦋0⦌) (pointUndercategoryIdentity x)
  have hπ : (simplicialUndercategoryVertexEquiv p (π.app (op ⦋0⦌) a)).val =
      SSet.const x := by
    rw [simplicialUndercategoryVertexEquiv_apply_val,
      simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply,
      ← simplicialUndercategoryIsoShared_hom_app_right]
    change (i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) (pointUndercategoryIdentity x))).right = _
    rw [show i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) (pointUndercategoryIdentity x)) =
      pointUndercategoryIdentity x from ConcreteCategory.congr_hom
        (congr_app i.inv_hom_id (op ⦋0⦌)) _]
    exact pointUndercategoryIdentity_right x
  have : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have : InnerFibration π := ⟨MorphismProperty.rlp_of_isIso _ π⟩
  have : A.Quasicategory := quasicategory_of_innerFibration π
  have : (fullSubcategory A P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have ha : IsInitial A a :=
    IsFinal.map_iso (isInitial_pointUndercategoryIdentity x) (SSet.opFunctor.mapIso i.symm)
  let v : (fullSubcategory A P : SSet.{u}) _⦋0⦌ :=
    ⟨a, (mem_fullSubcategory_obj_zero P a).2 (h a hπ)⟩
  exact isWeaklyContractible_of_fullyFaithful_of_edge_to_initial (fullSubcategory A P).ι
    (isFullyFaithful_fullSubcategory_ι P) v ha (SSet.const a)
    (SSet.comp_const _ _) (SSet.comp_const _ _)

end HigherAlgebra.Quasicategory
