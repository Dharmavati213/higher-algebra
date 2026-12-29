module

public import HASpec.Ch01.S02.S03.I010
import HigherAlgebra.SimplicialAbelian.Chains
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

public section

open CategoryTheory AlgebraicTopology
open HigherAlgebra.SimplicialAbelian

universe u

namespace HABook

/-- Higher Algebra, Notation 1.2.3.10. The two complexes of the free simplicial abelian group on a
simplicial set, and the comparison with Mathlib's simplicial chains. -/
theorem simplicialChains : HASpec.simplicialChains.{u} := by
  unfold HASpec.simplicialChains
  intro F C N incl Z
  have key := existsUnique_chainComplexIso.{u}
  refine ⟨fun K n => ⟨rfl, fun x => ?_⟩, fun K => ⟨inferInstanceAs
    (Mono (inclusionOfMooreComplexMap (F.obj K))),
    surjective_inclusionOfMooreComplexMap_f_zero _, mem_range_inclusionOfMooreComplexMap_f_iff _⟩,
    key, fun K n => ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso (key.choose.app K)⟩,
    fun K n => ?_⟩
  · refine (alternatingFaceMapComplex_d_apply (F.obj K) n _).trans ?_
    exact Finset.sum_congr rfl fun i _ => congrArg _ (free_obj_map_ofSimplex _ x)
  · have : QuasiIso (incl K) :=
      (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := F.obj K)).quasiIso_hom
    infer_instance

end HABook
