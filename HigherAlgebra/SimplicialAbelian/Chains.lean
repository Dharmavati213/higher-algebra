module

public import HigherAlgebra.SimplicialAbelian.Free
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Simplicial chains and free simplicial abelian groups

Mathlib defines the simplicial chains of a simplicial set `K` with integral coefficients as
coproducts of copies of `ℤ`. This file compares them with the alternating face map complex of the
free simplicial abelian group on `K`. There is exactly one natural isomorphism that is compatible
with the generators.

The differential of the alternating face map complex of a simplicial abelian group is also given as
an alternating sum on elements.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

section Coproduct

/-- The integers, lifted to the universe `u`. -/
abbrev integers : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-- Homomorphisms from the integers are determined on `1`. -/
theorem integers_hom_ext {G : AddCommGrpCat.{u}} {f g : integers.{u} ⟶ G}
    (h : f (ULift.up 1) = g (ULift.up 1)) : f = g :=
  G.uliftZMultiplesAddEquiv.injective h

/-- A coproduct of copies of the integers is a free abelian group, naturally in the index set. -/
noncomputable def sigmaConstIntegersIso :
    sigmaConst.obj integers.{u} ≅ AddCommGrpCat.free.{u} :=
  ((sigmaConstAdj integers).ofNatIsoRight AddCommGrpCat.coyonedaObjIsoForget).leftAdjointUniq
    AddCommGrpCat.adj

/-- The isomorphism `sigmaConstIntegersIso` sends the generator of the summand of `x` to the basis
element `x`. -/
theorem sigmaConstIntegersIso_hom_app_ι (T : Type u) (x : T) :
    sigmaConstIntegersIso.hom.app T (Sigma.ι (fun _ : T => integers.{u}) x (ULift.up 1)) =
      FreeAbelianGroup.of x := by
  have h := ConcreteCategory.congr_hom (Adjunction.unit_leftAdjointUniq_hom_app
    ((sigmaConstAdj integers.{u}).ofNatIsoRight AddCommGrpCat.coyonedaObjIsoForget)
    AddCommGrpCat.adj T) x
  exact h

end Coproduct

section Chains

variable {K : SSet.{u}}

/-- The simplicial chains with integral coefficients are the alternating face map complex of the
free simplicial abelian group, naturally in the simplicial set. -/
noncomputable def chainComplexIso :
    (SSet.chainComplexFunctor AddCommGrpCat.{u}).obj integers ≅
      free ⋙ alternatingFaceMapComplex AddCommGrpCat :=
  Functor.isoWhiskerRight ((SimplicialObject.whiskering _ _).mapIso sigmaConstIntegersIso)
    (alternatingFaceMapComplex AddCommGrpCat)

/-- The isomorphism `chainComplexIso` sends the generator that belongs to a simplex `x` to the
basis element `x`. -/
theorem chainComplexIso_hom_app_f_ι (n : ℕ) (x : K _⦋n⦌) :
    (chainComplexIso.hom.app K).f n (K.ιChainComplex (R := integers) x (ULift.up 1)) =
      ofSimplex x :=
  sigmaConstIntegersIso_hom_app_ι _ x

/-- There is exactly one natural isomorphism from the simplicial chains to the alternating face map
complex of the free simplicial abelian group that sends generators to basis elements. -/
theorem existsUnique_chainComplexIso :
    ∃! φ : (SSet.chainComplexFunctor AddCommGrpCat.{u}).obj integers ≅
        free ⋙ alternatingFaceMapComplex AddCommGrpCat,
      ∀ (K : SSet.{u}) (n : ℕ) (x : K _⦋n⦌),
        (φ.hom.app K).f n (K.ιChainComplex (R := integers) x (ULift.up 1)) = ofSimplex x := by
  refine ⟨chainComplexIso, fun _ => chainComplexIso_hom_app_f_ι, fun ψ hψ => ?_⟩
  ext K : 3
  ext n : 1
  refine SSet.chainComplex_hom_ext fun x => integers_hom_ext ?_
  exact (hψ K n x).trans (chainComplexIso_hom_app_f_ι n x).symm

end Chains

section Differential

variable (A : SimplicialObject AddCommGrpCat.{u})

/-- The differential of the alternating face map complex on elements. -/
theorem alternatingFaceMapComplex_d_apply (n : ℕ) (a : A _⦋n + 1⦌) :
    ((alternatingFaceMapComplex AddCommGrpCat).obj A).d (n + 1) n a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • A.δ i a := by
  let ev : (A _⦋n + 1⦌ ⟶ A _⦋n⦌) →+ A _⦋n⦌ := AddMonoidHom.mk' (fun f => f a) fun _ _ => rfl
  refine (congrArg ev (alternatingFaceMapComplex_obj_d A n)).trans ?_
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul ev _ _)

end Differential

end HigherAlgebra.SimplicialAbelian
