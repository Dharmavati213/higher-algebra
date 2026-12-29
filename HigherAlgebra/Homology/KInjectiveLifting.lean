module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import HigherAlgebra.Homology.BoundedChainComplex
import HigherAlgebra.Homology.CochainRegrading
import HigherAlgebra.Homology.HomComplexQuasiIso
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# K-injective complexes from lifting properties

Let `L` be a complex in an abelian category such that `L ⟶ 0` has the right lifting property for
all monomorphisms that are quasi-isomorphisms. In a model structure with these trivial
cofibrations this means that `L` is fibrant. We show that `L` is K-injective: every map `f` from
an acyclic complex `K` to `L` is homotopic to zero. The inclusion of `K` into the cone of the
identity of `K` is a monomorphism between acyclic complexes, so `f` extends to the cone. The
inclusion is homotopic to zero, hence so is `f`.

The result is stated for cochain complexes and, by regrading, for chain complexes. For chain
complexes we also record that a bounded below complex of projective objects is K-projective, and
that a quasi-isomorphism between complexes with the lifting property is a homotopy equivalence.
-/

public section

open CategoryTheory CategoryTheory.Limits CochainComplex
open scoped ZeroObject

namespace HigherAlgebra.Homology

variable {A : Type*} [Category* A] [Abelian A]

/-- If the map from a cochain complex `L` to a zero object has the right lifting property for all
monomorphisms that are quasi-isomorphisms, then `L` is K-injective. -/
theorem isKInjective_of_rlp {L Z : CochainComplex A ℤ} (hZ : IsZero Z) (p : L ⟶ Z)
    (hp : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.up ℤ)).rlp p) :
    L.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    have hc : (mappingCone (𝟙 K)).Acyclic := acyclic_mappingCone (𝟙 K)
    have h₁ : Mono (mappingCone.inr (𝟙 K)) := HomologicalComplex.mono_of_mono_f _ fun n =>
      mono_of_mono_fac (mappingCone.inr_f_snd_v (𝟙 K) n)
    have h₂ : QuasiIso (mappingCone.inr (𝟙 K)) := (quasiIso_iff _).2 fun n =>
      (quasiIsoAt_iff_exactAt _ n (hK n)).2 (hc n)
    have := hp _ ⟨h₁, h₂⟩
    have sq : CommSq f (mappingCone.inr (𝟙 K)) p 0 := ⟨hZ.eq_of_tgt _ _⟩
    refine ⟨(Homotopy.ofEq ?_).trans (((HomologicalComplex.homotopyCofiber.inrCompHomotopy (𝟙 K)
      fun n => ⟨n - 1, by simp⟩).compRight sq.lift).trans (Homotopy.ofEq zero_comp))⟩
    rw [Category.id_comp]
    exact sq.fac_left.symm

/-- If the map from a chain complex `Q` to zero has the right lifting property for all
monomorphisms that are quasi-isomorphisms, then the attached cochain complex is K-injective. -/
theorem isKInjective_cochainComplex_of_rlp {Q : ChainComplex A ℤ}
    (hQ : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : Q ⟶ 0)) :
    ((ChainComplex.cochainComplexEquivalence A).functor.obj Q).IsKInjective := by
  let E := ChainComplex.cochainComplexEquivalence A
  refine isKInjective_of_rlp (E.functor.map_isZero (isZero_zero _)) (E.functor.map 0) ?_
  rintro X Y i ⟨hi, hi'⟩
  have : Mono i := hi
  have : QuasiIso i := hi'
  exact (E.symm.toAdjunction.hasLiftingProperty_iff i (0 : Q ⟶ 0)).1
    (hQ _ ⟨inferInstanceAs (Mono (E.inverse.map i)), quasiIso_chainComplex_map i⟩)

/-- A chain complex of projective objects that vanishes in low degrees is K-projective after
regrading. -/
theorem isKProjective_cochainComplex_of_projective {P : ChainComplex A ℤ}
    (hP : ∀ n, Projective (P.X n)) (a : ℤ) (ha : ∀ n < a, IsZero (P.X n)) :
    ((ChainComplex.cochainComplexEquivalence A).functor.obj P).IsKProjective := by
  have : ((ChainComplex.cochainComplexEquivalence A).functor.obj P).IsStrictlyLE (-a) :=
    (isStrictlyLE_cochainComplex_iff P a).2 ha
  have (n : ℤ) : Projective (((ChainComplex.cochainComplexEquivalence A).functor.obj P).X n) :=
    hP (-n)
  exact isKProjective_of_projective _ (-a)

/-- A quasi-isomorphism of chain complexes is a homotopy equivalence if both complexes have the
lifting property for all monomorphisms that are quasi-isomorphisms. -/
theorem exists_homotopyEquiv_of_rlp {M N : ChainComplex A ℤ} (f : M ⟶ N) [QuasiIso f]
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : M ⟶ 0))
    (hN : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A (.down ℤ)).rlp
      (0 : N ⟶ 0)) : ∃ h : HomotopyEquiv M N, h.hom = f := by
  have := isKInjective_cochainComplex_of_rlp hM
  have := isKInjective_cochainComplex_of_rlp hN
  obtain ⟨e, he⟩ := (IsKInjective.quasiIso_iff
    ((ChainComplex.cochainComplexEquivalence A).functor.map f)).1 inferInstance
  exact exists_homotopyEquiv_of_cochainComplex f e he

end HigherAlgebra.Homology
