module

public import HigherAlgebra.SimplicialAbelian.Free
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Chain complexes of simplicial sets and of simplicial abelian groups

Mathlib defines the simplicial chains of a simplicial set `K` with integral coefficients as
coproducts of copies of `ℤ`. This file compares them with the alternating face map complex of the
free simplicial abelian group on `K`. There is exactly one natural isomorphism that is compatible
with the generators.

The normalized Moore complex of a simplicial abelian group is described by its elements. In degree
`n + 1` it consists of the elements on which the faces `d_1, …, d_{n + 1}` vanish, and its
differential is `d_0`.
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

/-- The homomorphism from the integers that belongs to an element `a` sends `1` to `a`. -/
theorem uliftZMultiplesAddEquiv_symm_one {G : AddCommGrpCat.{u}} (a : G) :
    G.uliftZMultiplesAddEquiv.symm a (ULift.up 1) = a :=
  G.uliftZMultiplesAddEquiv.apply_symm_apply a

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

section Moore

variable (A : SimplicialObject AddCommGrpCat.{u})

/-- The differential of the alternating face map complex on elements. -/
theorem alternatingFaceMapComplex_d_apply (n : ℕ) (a : A _⦋n + 1⦌) :
    ((alternatingFaceMapComplex AddCommGrpCat).obj A).d (n + 1) n a =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • A.δ i a := by
  let ev : (A _⦋n + 1⦌ ⟶ A _⦋n⦌) →+ A _⦋n⦌ := AddMonoidHom.mk' (fun f => f a) fun _ _ => rfl
  refine (congrArg ev (alternatingFaceMapComplex_obj_d A n)).trans ?_
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => map_zsmul ev _ _)

/-- In degree `0` the normalized Moore complex consists of all elements. -/
theorem surjective_inclusionOfMooreComplexMap_f_zero :
    Function.Surjective ((inclusionOfMooreComplexMap A).f 0) := by
  have : IsIso ((inclusionOfMooreComplexMap A).f 0) := by
    rw [inclusionOfMooreComplexMap_f]
    exact inferInstanceAs (IsIso (⊤ : Subobject (A _⦋0⦌)).arrow)
  exact (ConcreteCategory.bijective_of_isIso _).2

/-- The terms of the normalized Moore complex are subgroups. -/
theorem injective_inclusionOfMooreComplexMap_f (n : ℕ) :
    Function.Injective ((inclusionOfMooreComplexMap A).f n) := by
  have : Mono ((inclusionOfMooreComplexMap A).f n) := by
    rw [inclusionOfMooreComplexMap_f]
    exact inferInstanceAs (Mono (Subobject.arrow _))
  exact (AddCommGrpCat.mono_iff_injective _).1 this

/-- In degree `n + 1` the normalized Moore complex consists of the elements on which the faces
`d_1, …, d_{n + 1}` vanish. -/
theorem mem_range_inclusionOfMooreComplexMap_f_iff (n : ℕ) (a : A _⦋n + 1⦌) :
    a ∈ Set.range ((inclusionOfMooreComplexMap A).f (n + 1)) ↔
      ∀ i : Fin (n + 1), A.δ i.succ a = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ConcreteCategory.congr_hom
      (DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap n i (by lia)) y
  · intro h
    let φ : integers ⟶ A _⦋n + 1⦌ := (A _⦋n + 1⦌).uliftZMultiplesAddEquiv.symm a
    have hφ : DoldKan.HigherFacesVanish (n + 1) φ := fun i _ => integers_hom_ext <|
      (congrArg (A.δ i.succ) (uliftZMultiplesAddEquiv_symm_one a)).trans (h i)
    have hP : φ ≫ (DoldKan.PInftyToNormalizedMooreComplex A).f (n + 1) ≫
        (inclusionOfMooreComplexMap A).f (n + 1) = φ :=
      (congrArg (φ ≫ ·) (HomologicalComplex.congr_hom
        (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap A) (n + 1))).trans
        hφ.comp_P_eq_self
    exact ⟨(DoldKan.PInftyToNormalizedMooreComplex A).f (n + 1) (φ (ULift.up 1)),
      (ConcreteCategory.congr_hom hP (ULift.up 1)).trans (uliftZMultiplesAddEquiv_symm_one a)⟩

/-- The differential of the normalized Moore complex is the face `d_0`. -/
theorem inclusionOfMooreComplexMap_f_d_apply (n : ℕ)
    (y : ((normalizedMooreComplex AddCommGrpCat).obj A).X (n + 1)) :
    (inclusionOfMooreComplexMap A).f n
        (((normalizedMooreComplex AddCommGrpCat).obj A).d (n + 1) n y) =
      A.δ 0 ((inclusionOfMooreComplexMap A).f (n + 1) y) := by
  refine (ConcreteCategory.congr_hom
    ((inclusionOfMooreComplexMap A).comm (n + 1) n) y).symm.trans ?_
  refine (alternatingFaceMapComplex_d_apply A n _).trans ?_
  have h := (mem_range_inclusionOfMooreComplexMap_f_iff A n _).1 ⟨y, rfl⟩
  refine (Fin.sum_univ_succ _).trans ((congrArg₂ (· + ·) (one_smul ℤ _) ?_).trans (add_zero _))
  exact Finset.sum_eq_zero fun i _ => (congrArg _ (h i)).trans (smul_zero _)

end Moore

end HigherAlgebra.SimplicialAbelian
