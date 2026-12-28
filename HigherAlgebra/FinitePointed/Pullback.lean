module

public import HigherAlgebra.FinitePointed.Square
public import HigherToposTheory.Chapter4.PushoutPasting
import HigherAlgebra.FinitePointed.Zero
import HigherToposTheory.Chapter4.OrdinaryNerveJoinCones
import HigherToposTheory.Chapter6.SquareShapeComparison
import all HigherToposTheory.Chapter6.CechShiftedSquares
import all HigherToposTheory.Chapter6.GroupoidObjects

/-!
# A pullback in the nerve of finite pointed sets

The cone point and both feet of the cospan are singleton pointed sets.
The leg to the common target is forced by the left leg.
-/

open CategoryTheory Limits HigherToposTheory
open HigherToposTheory.CechShiftedSquares
open HigherToposTheory.SimplicialObjectRestriction (FaceCospan)

universe u

namespace HigherAlgebra.FinitePointed

private theorem triangleCone_isLimit :
    Nonempty (IsLimit (joinCone (coneToSquarePoset.{u} ⋙ triangleDiagram))) := by
  let l : FaceCospan.{u} := AsSmall.up.obj WalkingCospan.left
  refine ⟨{ lift := fun s => s.π.app l
            fac := ?_
            uniq := fun _ _ _ => zero_isZero_obj.eq_of_tgt _ _ }⟩
  rintro s ⟨_ | (_ | _)⟩
  · let f : l ⟶ AsSmall.up.obj WalkingCospan.one := AsSmall.up.map WalkingCospan.Hom.inl
    exact s.w f
  · exact zero_isZero_obj.eq_of_tgt _ _
  · exact zero_isZero_obj.eq_of_tgt _ _

/-- The coherent square with zero objects at 00, 10 and 01 is a pullback. -/
public theorem triangle_isPullback : IsPullbackSquare triangleSquare.{u} := by
  apply (isLimitDiagram_faceSquareShapeIso_iff triangleSquare).mp
  change IsLimitDiagram (faceSquareShapeIso.hom ≫ squareIsoNerve.hom ≫ nerveMap triangleDiagram)
  erw [faceSquareShapeIso_hom_comp_squareIsoNerve_assoc]
  exact (isLimitDiagram_nerveJoin_iff (coneToSquarePoset ⋙ triangleDiagram)).mpr
    triangleCone_isLimit

end HigherAlgebra.FinitePointed
