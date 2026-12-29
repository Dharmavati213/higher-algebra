module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Complexes with the extension property for acyclic monomorphisms

Let `A` be an abelian category. We compare two conditions on a complex `M` in `A`. The first is
that `M ⟶ 0` has the right lifting property for all monomorphisms that are quasi-isomorphisms.
For a model structure whose cofibrations are the monomorphisms and whose weak equivalences are the
quasi-isomorphisms this means that `M` is fibrant. The second is that `M` consists of injective
objects.

* The first condition implies the second if every index has a differential to a different index, as
  for complexes indexed by the integers. To extend a map `X ⟶ M.X i` along a monomorphism `X ⟶ Y`,
  extend the corresponding map of complexes along the monomorphism between the complexes `X = X` and
  `Y = Y`. Both of these are acyclic.
* The second condition implies the first if `M` is a K-injective cochain complex. Extend the map
  in each degree. The failure of these extensions to commute with the differentials defines a
  cocycle of degree one on the cokernel of the monomorphism. The cokernel is acyclic, so the
  cocycle is a coboundary, and this gives the correction.
* A chain complex of injective objects that vanishes in high degrees becomes a bounded below
  cochain complex after reindexing. Such a complex is K-injective.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type*} [Category* A] [Abelian A]

section Injective

variable {ι : Type*} {c : ComplexShape ι} {i j : ι}

private theorem acyclic_double_id (X : A) (hij : c.Rel i j) (h : i ≠ j) :
    (HomologicalComplex.double (𝟙 X) hij).Acyclic := by
  intro k
  by_cases h₀ : k = i
  · subst h₀
    rw [HomologicalComplex.exactAt_iff' _ _ k j rfl (c.next_eq' hij)]
    refine (ShortComplex.exact_iff_mono _
      (HomologicalComplex.double_d_eq_zero₁ (𝟙 X) hij _ _ h)).2 ?_
    change Mono ((HomologicalComplex.double (𝟙 X) hij).d k j)
    rw [HomologicalComplex.double_d _ _ h]
    infer_instance
  · by_cases h₁ : k = j
    · subst h₁
      rw [HomologicalComplex.exactAt_iff' _ i k _ (c.prev_eq' hij) rfl]
      refine (ShortComplex.exact_iff_epi _
        (HomologicalComplex.double_d_eq_zero₀ (𝟙 X) hij _ _ h.symm)).2 ?_
      change Epi ((HomologicalComplex.double (𝟙 X) hij).d i k)
      rw [HomologicalComplex.double_d _ _ h]
      infer_instance
    · exact ShortComplex.exact_of_isZero_X₂ _ (HomologicalComplex.isZero_double_X (𝟙 X) hij _ h₀ h₁)

/-- Let `M` be a complex such that `M ⟶ 0` has the right lifting property for the monomorphisms
that are quasi-isomorphisms. If the complex shape has a differential from `i` to another index
`j`, then `M.X i` is injective. -/
theorem injective_X_of_rlp {M : HomologicalComplex A c}
    (hM : (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A c).rlp (0 : M ⟶ 0))
    (hij : c.Rel i j) (h : i ≠ j) : Injective (M.X i) := by
  constructor
  intro X Y g u _
  let v : HomologicalComplex.double (𝟙 X) hij ⟶ HomologicalComplex.double (𝟙 Y) hij :=
    HomologicalComplex.mkHomFromDouble _ h
      (u ≫ (HomologicalComplex.doubleXIso₀ _ _).inv)
      (u ≫ (HomologicalComplex.doubleXIso₁ _ _ h).inv)
      (by simp [HomologicalComplex.double_d _ _ h])
      (fun k _ => by rw [HomologicalComplex.double_d_eq_zero₀ _ _ _ _ h.symm, comp_zero])
  have hv : Mono v := by
    refine HomologicalComplex.mono_of_mono_f _ fun k => ?_
    by_cases h₀ : k = i
    · subst h₀
      rw [HomologicalComplex.mkHomFromDouble_f₀]
      infer_instance
    · by_cases h₁ : k = j
      · subst h₁
        rw [HomologicalComplex.mkHomFromDouble_f₁]
        infer_instance
      · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_double_X _ _ _ h₀ h₁).eq_of_tgt _ _⟩
  have hv' : QuasiIso v := (quasiIso_iff v).2 fun k =>
    (quasiIsoAt_iff_exactAt v k (acyclic_double_id X hij h k)).2 (acyclic_double_id Y hij h k)
  have : HasLiftingProperty v (0 : M ⟶ 0) := hM v ⟨hv, hv'⟩
  let φ : HomologicalComplex.double (𝟙 X) hij ⟶ M :=
    HomologicalComplex.mkHomFromDouble _ h g (g ≫ M.d i j) (by simp) (by simp)
  have sq : CommSq φ v (0 : M ⟶ 0) 0 := ⟨by simp⟩
  refine ⟨(HomologicalComplex.doubleXIso₀ _ hij).inv ≫ sq.lift.f i, ?_⟩
  have h₀ : v.f i ≫ sq.lift.f i = φ.f i := by rw [← HomologicalComplex.comp_f, sq.fac_left]
  rw [HomologicalComplex.mkHomFromDouble_f₀, HomologicalComplex.mkHomFromDouble_f₀] at h₀
  simpa only [Category.assoc, cancel_epi] using h₀

end Injective

open CochainComplex.HomComplex in
/-- Let `M` be a K-injective cochain complex of injective objects. Every map to `M` extends along
a monomorphism with acyclic cokernel. -/
theorem exists_comp_eq_of_isKInjective {X Y M : CochainComplex A ℤ} (i : X ⟶ Y) [Mono i]
    (hi : (cokernel i).Acyclic) [M.IsKInjective] [∀ n, Injective (M.X n)] (f : X ⟶ M) :
    ∃ g : Y ⟶ M, i ≫ g = f := by
  let s (n : ℤ) : Y.X n ⟶ M.X n := Injective.factorThru (f.f n) (i.f n)
  have hs (n : ℤ) : i.f n ≫ s n = f.f n := Injective.comp_factorThru _ _
  let π : Y ⟶ cokernel i := cokernel.π i
  have hπ (n : ℤ) : i.f n ≫ π.f n = 0 := by
    rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f]
  have hex (n : ℤ) : (ShortComplex.mk _ _ (hπ n)).Exact :=
    (ShortComplex.exact_cokernel i).map (HomologicalComplex.eval A _ n)
  have hb (n m : ℤ) : ∃ b : (cokernel i).X n ⟶ M.X m,
      π.f n ≫ b = s n ≫ M.d n m - Y.d n m ≫ s m := by
    refine ⟨(hex n).desc (s n ≫ M.d n m - Y.d n m ≫ s m) ?_, (hex n).g_desc _ _⟩
    simp [reassoc_of% hs, hs]
  choose b hb using hb
  let β : Cocycle (cokernel i) M 1 := Cocycle.mk (Cochain.mk fun n m _ => b n m) 2 (by simp) (by
    ext n _ rfl
    rw [← cancel_epi (π.f n), δ_v 1 2 (by simp) _ n (n + 2) rfl (n + 1) (n + 1) (by lia) rfl,
      Int.negOnePow_even 2 ⟨1, by simp⟩]
    simp only [Cochain.mk_v, one_smul, Preadditive.comp_add, reassoc_of% hb,
      HomologicalComplex.Hom.comm_assoc, Cochain.zero_v, comp_zero, hb]
    simp)
  obtain ⟨α, hα⟩ := CochainComplex.IsKInjective.eq_δ_of_cocycle β hi 0 (by simp)
  have hα' (n m : ℤ) (h : n + 1 = m) :
      α.v n n (add_zero n) ≫ M.d n m - (cokernel i).d n m ≫ α.v m m (add_zero m) = b n m := by
    rw [← δ_zero_cochain_v α n m h, hα]
    rfl
  refine ⟨{ f := fun n => s n - π.f n ≫ α.v n n (add_zero n), comm' := ?_ }, ?_⟩
  · intro n m h
    have := π.f n ≫= hα' n m h
    rw [hb, Preadditive.comp_sub, HomologicalComplex.Hom.comm_assoc] at this
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, sub_eq_sub_iff_sub_eq_sub,
      ← this]
  · ext n
    simp [hs, reassoc_of% hπ]

/-- Let `M` be a chain complex of injective objects that vanishes in high degrees. Then `M ⟶ 0`
has the right lifting property for all monomorphisms that are quasi-isomorphisms. -/
theorem rlp_of_injective_X {M : ChainComplex A ℤ} (hM : ∀ n, Injective (M.X n)) (N : ℤ)
    (hN : ∀ n > N, IsZero (M.X n)) :
    (MorphismProperty.monomorphisms _ ⊓ HomologicalComplex.quasiIso A _).rlp (0 : M ⟶ 0) := by
  rintro X Y i ⟨hi, hi'⟩
  have : Mono i := hi
  have : QuasiIso i := hi'
  let F := (ChainComplex.cochainComplexEquivalence A).functor
  have : ∀ n, Injective ((F.obj M).X n) := fun n => hM (-n)
  have : (F.obj M).IsStrictlyGE (-N) :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn => hN (-n) (by lia)
  have : (F.obj M).IsKInjective := CochainComplex.isKInjective_of_injective _ (-N)
  have hQ : (cokernel i).Acyclic :=
    (show (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact from
      { exact := ShortComplex.exact_cokernel i }).acyclic_X₃ (by dsimp; infer_instance)
  have hFQ : (cokernel (F.map i)).Acyclic := fun n => by
    refine HomologicalComplex.ExactAt.of_iso ?_ (PreservesCokernel.iso F i)
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hQ (-n)).isZero_homology.of_iso (HomologicalComplex.restrictionHomologyIso _
      ComplexShape.embeddingUpIntDownInt (n - 1) n (n + 1) (by simp) (by simp)
      (i' := -n + 1) (k' := -n - 1) (by simp; lia) (by simp) (by simp; lia) (by simp) (by simp))
  refine ⟨fun {f _} _ => ?_⟩
  obtain ⟨g, hg⟩ := exists_comp_eq_of_isKInjective (F.map i) hFQ (F.map f)
  exact ⟨⟨{
    l := F.preimage g
    fac_left := F.map_injective (by rw [F.map_comp, F.map_preimage, hg])
    fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩

end HigherAlgebra.GrothendieckAbelian
