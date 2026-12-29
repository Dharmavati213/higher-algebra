module

public import HASpec.Ch01.S03.S01.I012
import HigherAlgebra.DGCategory.Nerve.MappingSpace

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DoldKan HigherAlgebra.Homology
open HigherAlgebra.RightMappingSpace

universe w v u

namespace HABook

/-- Higher Algebra, Remark 1.3.1.12. The right mapping spaces of the differential graded nerve. -/
theorem dgNerveMappingSpace : HASpec.dgNerveMappingSpace.{w, v, u} := by
  refine ⟨fun D x y => ⟨toSimplex_injective, exists_toSimplex_eq_iff,
    fun m n α β h1 h2 => toSimplex_map α β h1 h2⟩, ?_⟩
  intro k _ C Map comp one h1 h2 h3 IsSub Fam Eqn op N e nat x y X Y IsEnd EndFam EndEqn sign NZ
    incl IsChain IsTrunc DK U
  let D : DGCategory.{w, v} k C := ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2,
    h3 _ _ _ _ _ _ _ _ _ _⟩
  let M : D.NerveModel := ⟨N, e, nat⟩
  refine ⟨M.coneFamilyEquiv x y, fun n s => M.hasConeFamily_coneFamily s,
    fun n => (M.simplexFamilyEquiv x y n).trans (SimplexFamily.chainMapEquiv _ n),
    fun n s m z => rfl, fun m n α s q z => ?_, fun T i hT => ?_⟩
  · refine Eq.trans ?_ (SimplexFamily.chainMapEquiv_pullback α (M.simplexFamilyEquiv x y n s) q z)
    exact congrArg (fun c => (SimplexFamily.chainMapEquiv _ m c).1 q z)
      (Subtype.ext (M.simplexFamilyEquiv_map α s))
  · have hi : IsTruncation (Map X Y) T i := ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2⟩
    refine ⟨M.existsUnique_mappingSpaceIso hi, fun θ hθ n s m z => ?_⟩
    have h := (M.gammaEquiv_eq_iff hi θ.hom).2 hθ n s
    obtain ⟨t, ht, ht'⟩ :=
      exists_eq_chainMapEquiv_gammaEquiv hi n (θ.hom.app (.op (.mk n)) s).down m z
    exact ⟨t, ht.trans (congrArg (fun c => (SimplexFamily.chainMapEquiv _ n c).1 m z) h), ht'⟩

end HABook
