module

public import HigherAlgebra.Stable.HomotopyObjectFunctors
public import HigherAlgebra.Stable.LeftCompletionFunctor
import HigherAlgebra.Pointed.SuspensionAdditive
import HigherAlgebra.Stable.HomotopyObjectsOfFiberSequences
import HigherAlgebra.Stable.SeparatedTStructure
import HigherAlgebra.Stable.TStructureOpposite
import HigherAlgebra.Stable.TruncationFunctors
import HigherAlgebra.Stable.TruncationSequence
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import LeanFormalizations.Quasicategories.OvercategoryOpposite

/-!
# Homotopy objects and the degrees of an object

Let `C` be a stable quasicategory with a t-structure whose heart is equivalent to the nerve of an
abelian category. We determine the degrees in which an object lies from its homotopy objects.

* An object in degrees `≥ n` with `π n x = 0` is in degrees `≥ n + 1`.
* If the t-structure is left complete, then an object in degrees `≥ k` without homotopy objects is
  zero. So an object with `π n x = 0` for all `n > k` is in degrees `≤ k`.
* Let the t-structure be left complete, and let `f : x ⟶ y` be a map from an object in degrees
  `≥ m`. If `f` is an isomorphism on `π n` for all `n ≥ m`, then `f` is the truncation of `y` to
  degrees `≥ m`. Conversely, such a truncation is an isomorphism on these homotopy objects.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

/-- The opposite of the map given by an edge is the map given by the opposite edge. -/
private theorem opEdgeMap_edge {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm f.edge) =
      SSet.yonedaEquiv.symm (opEdge f).edge := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact (LeanFormalizations.Quasicategories.yonedaEquiv_map_op _).trans
    (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply _ _))

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}

/-- An object of the heart is zero if its image in `A` is zero. -/
theorem IsDoubleTruncation.isZero_of_isZero_heartFunctor (hC : IsStable C)
    (hπ : IsDoubleTruncation P Q π₀)
    (he : SSet.categoricalEquivalences e) {x : C _⦋0⦌} (hx : (P ⊓ Q) (mk x))
    (h₀ : IsZero ((heartFunctor π₀ e).obj (mk x))) :
    LeanFormalizations.Quasicategories.IsZero C x := by
  have : (mapHomotopyCategory e).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  obtain ⟨j⟩ := hπ.areHomotopic_ι_comp.nonempty_mapHomotopyCategory_iso
  let x' : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) _⦋0⦌ :=
    ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩
  let Φ := mapHomotopyCategory e ⋙ nerveHomotopyCategoryFunctor A
  have h₁ : IsZero (Φ.obj (mk x')) := h₀.of_iso (Φ.mapIso (j.app (mk x'))).symm
  have h₂ : IsZero (mk x') := IsZero.of_full_of_faithful_of_isZero Φ _ h₁
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (P ⊓ Q)).ordinary
  have := hι.full
  refine hC.isZero_of_subsingleton ⟨fun f g ↦ ?_⟩
  obtain ⟨f, rfl⟩ := (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).map_surjective
    (X := mk x') (Y := mk x') f
  obtain ⟨g, rfl⟩ := (mapHomotopyCategory (fullSubcategory C (P ⊓ Q)).ι).map_surjective
    (X := mk x') (Y := mk x') g
  exact congrArg _ (h₂.eq_of_src f g)

variable [HasShift C.HomotopyCategory ℤ]

/-- An object in degrees `≥ n` and `≤ n` is zero if its `n`th homotopy object is zero. -/
theorem IsDoubleTruncation.isZero_of_isZero_homotopyObjectFunctor (hC : IsStable C)
    (h : IsTStructure P Q) (hπ : IsDoubleTruncation P Q π₀)
    (he : SSet.categoricalEquivalences e) (hσ : IsSuspensionSection σ)
    (ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅
      mapHomotopyCategory (suspension σ)) {n : ℤ} {x : C _⦋0⦌} (hP : shift P n (mk x))
    (hQ : shift Q n (mk x)) (h₀ : IsZero ((homotopyObjectFunctor π₀ e n).obj (mk x))) :
    LeanFormalizations.Quasicategories.IsZero C x := by
  obtain ⟨τ, hτ⟩ := exists_isLoopSection hC.1 hC.hasFiber
  obtain ⟨i⟩ := hC.nonempty_shiftFunctor_iso hσ hτ ι (-n)
  let y := (shiftFunctor σ τ (-n)).app (op ⦋0⦌) x
  have hy₁ : P (mk y) := by
    have := hC.shift_shiftFunctor_app h.1 hσ hτ hP (-n)
    rwa [add_neg_cancel, shift_zero hC h.1] at this
  have hy₂ : Q (mk y) := by
    have := hC.shift_shiftFunctor_app h.2.1 hσ hτ hQ (-n)
    rwa [add_neg_cancel, shift_zero hC h.2.1] at this
  have hy : LeanFormalizations.Quasicategories.IsZero C y :=
    IsDoubleTruncation.isZero_of_isZero_heartFunctor hC hπ he ⟨hy₁, hy₂⟩
    (h₀.of_iso ((heartFunctor π₀ e).mapIso (i.app (mk x))).symm)
  have h₁ : IsZero ((CategoryTheory.shiftFunctor C.HomotopyCategory (-n)).obj (mk x)) :=
    (isZero_homotopyCategory hy).of_iso (i.app (mk x))
  have h₂ : IsZero (mk x) := IsZero.of_full_of_faithful_of_isZero _ _ h₁
  exact hC.isZero_of_subsingleton ⟨fun _ _ ↦ h₂.eq_of_src _ _⟩

variable [Abelian A] [Preadditive C.HomotopyCategory] [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}

/-- An object in degrees `≥ n` whose `n`th homotopy object is zero is in degrees `≥ n + 1`. -/
theorem IsDoubleTruncation.shift_add_one_of_isZero_homotopyObjectFunctor (hC : IsStable C)
    (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι) {n : ℤ} {x : C _⦋0⦌}
    (hx : shift P n (mk x)) (h₀ : IsZero ((homotopyObjectFunctor π₀ e n).obj (mk x))) :
    shift P (n + 1) (mk x) := by
  have hp := h.isTruncationPair_add_one hC n
  have hp' := h.isTruncationPair hC n
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := hp.exists_hasFiberSequence x
  have hb' : shift P n (mk b) := by
    refine (hp'.left_iff hC).2 fun w hw ↦ ⟨fun s t ↦ ?_⟩
    have := hp'.subsingleton_hom hx hw
    exact (hp.bijective_homMk_comp hC hfg ha hb
      (h.shift_right_mono hC (show n - 1 ≤ n by omega) _ hw)).1 (Subsingleton.elim _ _)
  have hz := IsDoubleTruncation.isZero_of_isZero_homotopyObjectFunctor hC h hπ he hσ ι hb' hb
    (HasFiberSequence.isZero_homotopyObjectFunctor_right_of_isZero hC hσ H hfg h₀
    (hπ.isZero_heartFunctor hC h hσ ι (show n - 1 < n + 1 by omega) ha))
  obtain ⟨i⟩ := hfg.nonempty_iso_of_isZero_right hz
  exact hp.isClosedUnderIsomorphisms_left.of_iso i ha

/-- If the t-structure is left complete, then a bounded below object without homotopy objects is
zero. -/
theorem IsDoubleTruncation.isZero_of_forall_isZero_homotopyObjectFunctor (hC : IsStable C)
    (h : IsTStructure P Q) (hQ : IsLeftComplete Q)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι) {k : ℤ} {x : C _⦋0⦌}
    (hx : shift P k (mk x)) (h₀ : ∀ n, IsZero ((homotopyObjectFunctor π₀ e n).obj (mk x))) :
    LeanFormalizations.Quasicategories.IsZero C x := by
  have key (n : ℕ) : shift P (k + n) (mk x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have := IsDoubleTruncation.shift_add_one_of_isZero_homotopyObjectFunctor hC h hπ he hσ H ih
        (h₀ _)
      rwa [add_assoc] at this
  obtain ⟨θ, ⟨η, hη⟩, hθ⟩ := hQ
  refine h.isZero_of_forall_shift hC hθ η (v := HigherAlgebra.Nerve.intVertex)
    (fun k ↦ ⟨_, HigherAlgebra.Nerve.intVertex_level k⟩) hη fun n ↦ ?_
  exact h.shift_left_antitone hC (show n ≤ k + (n - k).toNat by omega) _ (key _)

/-- If the t-structure is left complete, then an object without homotopy objects in degrees `> k` is
in degrees `≤ k`. -/
theorem IsDoubleTruncation.shift_right_of_isZero_homotopyObjectFunctor (hC : IsStable C)
    (h : IsTStructure P Q) (hQ : IsLeftComplete Q)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι) {k : ℤ} {x : C _⦋0⦌}
    (h₀ : ∀ n, k < n → IsZero ((homotopyObjectFunctor π₀ e n).obj (mk x))) : shift Q k (mk x) := by
  have hp := h.isTruncationPair_add_one hC k
  obtain ⟨a, b, f, g, hfg, ha, hb⟩ := hp.exists_hasFiberSequence x
  have hz := IsDoubleTruncation.isZero_of_forall_isZero_homotopyObjectFunctor hC h hQ hπ he hσ H ha
    fun n ↦ by
    obtain hn | hn := lt_or_ge k n
    · exact HasFiberSequence.isZero_homotopyObjectFunctor_left hC hσ H hfg (h₀ n hn)
        (IsDoubleTruncation.isZero_heartFunctor_of_gt hC h hπ hσ ι (by omega) hb)
    · exact hπ.isZero_heartFunctor hC h hσ ι (by omega) ha
  obtain ⟨i⟩ := hfg.nonempty_iso_of_isZero_left hC hz
  exact hp.isClosedUnderIsomorphisms_right.of_iso i.symm hb

/-- **Criterion for colocalizations.** Let the t-structure be left complete. An arrow from an object
in degrees `≥ m` which is an isomorphism on `π n` for `n ≥ m` is a localization with respect to the
objects in degrees `≥ m` in the opposite quasicategory. -/
theorem IsDoubleTruncation.isLocalizationMorphism_op_of_isIso (hC : IsStable C)
    (h : IsTStructure P Q)
    (hQ : IsLeftComplete Q) (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι) {m : ℤ} {x y : C _⦋0⦌}
    {f : Edge x y} (hx : shift P m (mk x))
    (hf : ∀ n, m ≤ n → IsIso ((homotopyObjectFunctor π₀ e n).map (homMk f))) :
    IsLocalizationMorphism (PointwiseKanExtension.oppositeObjectProperty (shift P m))
      (LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm f.edge)) := by
  have : C.op.Quasicategory := quasicategory_op
  have hp := h.isTruncationPair hC m
  obtain ⟨b, g, hfg⟩ := hC.exists_hasFiberSequence_right f
  have hb : shift Q (m - 1) (mk b) := IsDoubleTruncation.shift_right_of_isZero_homotopyObjectFunctor
    hC h hQ hπ he hσ H fun n hn ↦ by
    have := hf n (by omega)
    refine HasFiberSequence.isZero_homotopyObjectFunctor_right hC hσ H hfg inferInstance ?_
    obtain hn' | hn' := lt_or_ge (n - 1) m
    · exact ⟨fun _ _ _ ↦ (hπ.isZero_heartFunctor hC h hσ ι hn' hx).eq_of_tgt _ _⟩
    · have := hf (n - 1) hn'
      infer_instance
  rw [opEdgeMap_edge]
  exact (hp.opposite hC).isLocalizationMorphism (isStable_op_iff.2 hC) (hfg.op hC)
    ((PointwiseKanExtension.oppositeObjectProperty_mk _ _).2 hb)
    ((PointwiseKanExtension.oppositeObjectProperty_mk _ _).2 hx)

/-- The converse of the criterion for colocalizations. -/
theorem IsDoubleTruncation.isIso_homotopyObjectFunctor_map_of_isLocalizationMorphism_op
    (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι) {m : ℤ} {x y : C _⦋0⦌}
    {f : Edge x y} (hf : IsLocalizationMorphism
      (PointwiseKanExtension.oppositeObjectProperty (shift P m))
      (LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm f.edge)))
    {n : ℤ} (hn : m ≤ n) : IsIso ((homotopyObjectFunctor π₀ e n).map (homMk f)) := by
  have : C.op.Quasicategory := quasicategory_op
  have hp := h.isTruncationPair hC m
  obtain ⟨b, g, hfg⟩ := hC.exists_hasFiberSequence_right f
  rw [opEdgeMap_edge] at hf
  have hb : shift Q (m - 1) (mk b) := (PointwiseKanExtension.oppositeObjectProperty_mk _ _).1
    ((hp.opposite hC).left_of_isLocalizationMorphism (isStable_op_iff.2 hC) (hfg.op hC) hf)
  exact HasFiberSequence.isIso_homotopyObjectFunctor_map_left hC hσ H hfg
    (IsDoubleTruncation.isZero_heartFunctor_of_gt hC h hπ hσ ι (by omega) hb)
    (IsDoubleTruncation.isZero_heartFunctor_of_gt hC h hπ hσ ι (by omega) hb)

end HigherAlgebra.Stable
