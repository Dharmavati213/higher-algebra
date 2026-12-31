module

public import HASpec.Ch03.S02.S03.I006
import HigherToposTheory.Chapter4.CofinalKanComplex
import all HigherToposTheory.Chapter5.SiftedColimitPreservation
import Mathlib.Data.Fintype.Option

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped Classical Simplicial

universe u

namespace HABook

private abbrev Admits (K A : SSet.{u}) : Prop :=
  ∀ p : K ⟶ A, ∃ c : simplicialRightCone K ⟶ A,
    simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c

private abbrev Preserves (K : SSet.{u}) {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
  ∀ c : simplicialRightCone K ⟶ A, IsColimitDiagram c → IsColimitDiagram (c ≫ F)

-- Characterize the coordinate slices by their projections so that the
-- induction can change the index type without choosing dependent casts.
private def Joint (K : SSet.{u}) (I : Type u) : Prop :=
  ∀ (C : I → SSet.{u}) [∀ i, (C i).Quasicategory] (D : SSet.{u}) [D.Quasicategory]
    (F : (∏ᶜ C) ⟶ D), (∀ i, Admits K (C i)) → Admits K D →
    (∀ (i : I) (s : C i ⟶ ∏ᶜ C), s ≫ Pi.π C i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ x : (C j) _⦋0⦌, s ≫ Pi.π C j = SSet.const x) →
      Preserves K (s ≫ F)) → Preserves K F

variable {K : SSet.{u}} {I J : Type u}

private theorem colimitOfEq {A : SSet.{u}} {c d : simplicialRightCone K ⟶ A}
    (e : c = d) (hd : IsColimitDiagram d) : IsColimitDiagram c :=
  e.symm ▸ hd

private theorem cancelSplit {A B D : SSet.{u}} (p : A ⟶ B) (s : B ⟶ A)
    (he : p ≫ s = 𝟙 _) (F : A ⟶ D) (c : simplicialRightCone K ⟶ A)
    (h : IsColimitDiagram ((c ≫ p) ≫ s ≫ F)) : IsColimitDiagram (c ≫ F) :=
  colimitOfEq ((Category.assoc c p (s ≫ F)).trans
    (congrArg (c ≫ ·) ((Category.assoc p s F).symm.trans
      ((congrArg (· ≫ F) he).trans (Category.id_comp F))))).symm h

private theorem jointEmpty (hK : IsSifted K) : Joint K PEmpty := by
  intro C _ D _ F _ _ _ c _
  let v := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  have he : c = SSet.const v := Pi.hom_ext _ _ (fun i ↦ i.elim)
  apply colimitOfEq ((congrArg (· ≫ F) he).trans (SSet.const_comp v F))
  exact isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible _

private theorem jointReindex (e : I ≃ J) (ih : Joint K I) : Joint K J := by
  intro C hC D _ F ha hd hs c hc
  have : ∀ i, ((C ∘ e) i).Quasicategory := fun i ↦ hC (e i)
  let E := Pi.reindex e C
  have h := isColimitDiagram_postcomp_iso E.symm c hc
  have sep : ∀ (i : I) (s : C (e i) ⟶ ∏ᶜ (C ∘ e)),
      s ≫ Pi.π (C ∘ e) i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ x : (C (e j)) _⦋0⦌, s ≫ Pi.π (C ∘ e) j = SSet.const x) →
      Preserves K (s ≫ E.hom ≫ F) := by
    intro i s hi hj
    rw [← Category.assoc]
    apply hs (e i)
    · simpa only [Category.assoc, E, Pi.reindex_hom_π] using hi
    · intro j
      obtain ⟨k, rfl⟩ := e.surjective j
      intro hk
      simpa only [Category.assoc, E, Pi.reindex_hom_π] using hj k (mt (congrArg e) hk)
  exact cancelSplit E.inv E.hom E.inv_hom_id F c
    (ih (C ∘ e) D (E.hom ≫ F) (fun i ↦ ha (e i)) hd sep _ h)

private theorem admitsPi (C : I → SSet.{u}) (ha : ∀ i, Admits K (C i)) :
    Admits K (∏ᶜ C) := by
  intro p
  choose c h hc using fun i ↦ ha i (p ≫ Pi.π C i)
  refine ⟨Pi.lift c, ?_, (isColimitDiagram_pi_iff _).2 fun i ↦ ?_⟩
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, h]
  · exact colimitOfEq (Pi.lift_comp_π c i) (hc i)

private noncomputable def splitProduct (C : Option I → SSet.{u}) :
    (∏ᶜ C) ≅ C none ⊗ ∏ᶜ (C ∘ some) where
  hom := lift (Pi.π C none) (Pi.lift fun i ↦ Pi.π C (some i))
  inv := Pi.lift fun j ↦
    Option.casesOn (motive := fun k ↦ C none ⊗ (∏ᶜ (C ∘ some)) ⟶ C k) j
      (fst _ _) (fun i ↦ snd _ _ ≫ Pi.π (C ∘ some) i)
  hom_inv_id := by
    apply Pi.hom_ext
    rintro (_ | i) <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply Pi.hom_ext
      intro i
      simp

private theorem point_comp {A B : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ B) :
    stdSimplex.isTerminalObj₀.from A ≫ x =
      SSet.const (x.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [show stdSimplex.isTerminalObj₀.from A =
    SSet.const (stdSimplex.obj₀Equiv.symm 0) from stdSimplex.isTerminalObj₀.hom_ext _ _,
    SSet.const_comp]

/-- HA 3.2.3.6. Induct on the varying coordinates, keeping the other
coordinates fixed in the functor to which the induction hypothesis applies. -/
public theorem jointPreservationOfSiftedColimits :
    HASpec.jointPreservationOfSiftedColimits.{u} := by
  intro K hK I _
  suffices h : Joint K I by
    intro C hC D hD F ha hd hs
    apply h C D F ha hd
    intro i s hi hj
    choose x hx using hj
    have he : s = Pi.lift (fun j ↦ if e : j = i then eqToHom (congrArg C e.symm)
        else SSet.const (x j e)) := by
      apply Pi.hom_ext
      intro j
      rw [Pi.lift_comp_π]
      by_cases e : j = i
      · subst j
        simpa using hi
      · rw [dite_eq_right e]
        exact hx j e
    rw [he]
    exact hs i x
  refine Finite.induction_empty_option (P := Joint K) jointReindex (jointEmpty hK) ?_ I
  intro J _ ih C hC D hD F ha hd hs c hc
  -- With only one variable the slice is the whole functor.
  cases isEmpty_or_nonempty J with
  | inl h =>
    let s : C none ⟶ ∏ᶜ C := Pi.lift fun j ↦
      Option.casesOn (motive := fun k ↦ C none ⟶ C k) j (𝟙 _) (fun j ↦ isEmptyElim j)
    have he : Pi.π C none ≫ s = 𝟙 _ := by
      apply Pi.hom_ext
      rintro (_ | j)
      · simp [s]
      · exact isEmptyElim j
    have hp := hs none s (by simp [s]) (by
      rintro (_ | j) hj
      · exact (hj rfl).elim
      · exact isEmptyElim j)
    have ht := hp _ ((isColimitDiagram_pi_iff c).1 hc none)
    exact cancelSplit (Pi.π C none) s he F c ht
  | inr _ =>
    let T := C ∘ some
    let E := splitProduct C
    have : ∀ i, (T i).Quasicategory := fun i ↦ hC (some i)
    have : (∏ᶜ T).Quasicategory := quasicategory_pi_of_factors (fun j ↦ hC (some j))
    have hc' := isColimitDiagram_postcomp_iso E c hc
    apply cancelSplit E.hom E.inv E.hom_inv_id F c
    refine isColimitDiagram_postcomp_of_preservesSiftedColimitsSeparately
      hK.nonempty hK.isCofinal_diag (ha none) (admitsPi T (fun j ↦ ha (some j))) hd
      (E.inv ≫ F) ?_ ?_ _ hc'
    · intro y
      rw [← Category.assoc]
      apply hs none
      · simp [E, splitProduct, T]
      · rintro (_ | j) hj
        · exact (hj rfl).elim
        · refine ⟨(y ≫ Pi.π T j).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
          simpa [E, splitProduct, T] using point_comp (A := C none) (y ≫ Pi.π T j)
    · intro x
      refine ih T D _ (fun j ↦ ha (some j)) hd ?_
      intro i s hi hj
      rw [← Category.assoc, ← Category.assoc]
      apply hs (some i)
      · simpa [E, splitProduct, T] using hi
      · rintro (_ | j) hji
        · refine ⟨x.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
          simp [E, splitProduct, T, point_comp]
        · obtain ⟨z, hz⟩ := hj j (mt (congrArg some) hji)
          exact ⟨z, by simpa [E, splitProduct, T] using hz⟩

end HABook
