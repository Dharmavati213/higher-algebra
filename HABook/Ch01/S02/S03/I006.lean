module

public import HASpec.Ch01.S02.S03.I006
import HigherAlgebra.DoldKan.SimplicialSphere

public section

open CategoryTheory CategoryTheory.Limits
open HigherAlgebra.DoldKan HigherAlgebra.SimplicialAbelian

universe u

namespace HABook

/-- Higher Algebra, Example 1.2.3.6. The free simplicial abelian group is given by an adjunction.
The complex concentrated in degree `n` with value `ℤ` is an example of a complex `S`. -/
theorem doldKanSphere : HASpec.doldKanSphere.{u} := by
  unfold HASpec.doldKanSphere
  intro F U DK
  refine ⟨fun K => ⟨freeAdjunction.unit.app K, fun _ => freeAdjunction_unit_app_app K _,
    fun _ => existsUnique_unit_comp_eq⟩, fun n => ⟨inferInstanceAs (Mono (freeBoundaryMap n)), ?_,
      fun _ => existsUnique_gammaIsoCokernel⟩⟩
  exact ⟨(HomologicalComplex.single _ _ n).obj (AddCommGrpCat.of (ULift ℤ)),
    ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) n
      _).addCommGroupIsoToAddEquiv.trans AddEquiv.ulift⟩,
    fun _ hk => HomologicalComplex.isZero_single_obj_X _ _ _ _ hk⟩

end HABook
