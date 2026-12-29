module

public import HigherAlgebra.DGCategory.Nerve.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Tactic.Module

/-!
# The differential graded nerve is a quasicategory

Let `0 < i < M`. A simplex of the horn `Λ[M, i]` is a monotone map to `Fin (M + 1)` whose image
misses an element different from `i`. A map from the horn to the nerve therefore gives elements for
all subsets of `Fin (M + 1)` except the full one and the complement of `i`. To extend the map we
choose zero for the full subset. The coherence equation at the full subset then determines the
element at the complement of `i`, since `i` lies strictly between `0` and `M` and all other terms
are known. The formula `diff_boundary` shows that the equation at the complement of `i` holds too.

The proof has two steps. `exists_family_of_faces` collects the simplices of the horn in one family,
and `exists_isCoherent_of_horn` changes this family into a coherent one with the same faces.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HigherAlgebra

namespace DGNerve

/-- The subset `S` misses an element different from `i`. These are the subsets that occur as
images of the simplices of the horn at `i`. -/
def InHorn {M : ℕ} (i : Fin (M + 1)) (S : Finset (Fin (M + 1))) : Prop :=
  ∃ j, j ≠ i ∧ j ∉ S

/-- A subset of a subset in the horn is in the horn. -/
theorem InHorn.mono {M : ℕ} {i : Fin (M + 1)} {S T : Finset (Fin (M + 1))} (h : InHorn i S)
    (hT : T ⊆ S) : InHorn i T := by
  obtain ⟨j, h1, h2⟩ := h
  exact ⟨j, h1, fun h => h2 (hT h)⟩

end DGNerve

namespace DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}

/-- Compatible families for all monotone maps with image in a horn come from one family, as far as
the injective maps are concerned. -/
theorem exists_family_of_faces {M : ℕ} (i : Fin (M + 1)) (hM : 2 ≤ M)
    (G : ∀ (l : ℕ) (α : Fin (l + 1) →o Fin (M + 1)), InHorn i (univ.image α) → D.Family l)
    (hG : ∀ (l l' : ℕ) (β : Fin (l + 1) →o Fin (l' + 1)) (α : Fin (l' + 1) →o Fin (M + 1)) h h',
      G l (α.comp β) h' = D.pullback β (G l' α h)) :
    ∃ x : D.Family M, ∀ (l : ℕ) (α : Fin (l + 1) →o Fin (M + 1)) h, Function.Injective α →
      G l α h = D.pullback α x := by
  -- the objects are given by the constant maps
  have hc : ∀ j : Fin (M + 1), InHorn i (univ.image (OrderHom.const (Fin (0 + 1)) j)) := by
    intro j
    by_contra hh
    have : (univ : Finset (Fin (M + 1))) ⊆ {i, j} := by
      intro x _
      by_contra hx
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact hh ⟨x, hx.1, by simpa using hx.2⟩
    have h1 := card_le_card this
    have h2 := card_le_two (a := i) (b := j)
    simp at h1
    lia
  let X : Fin (M + 1) → C := fun j => (G 0 (OrderHom.const _ j) (hc j)).1 0
  have hX : ∀ l α h a, (G l α h).1 a = X (α a) := by
    intro l α h a
    have := hG 0 l (OrderHom.const _ a) α h (hc (α a))
    exact (congrArg (fun y => y.1 0) this).symm
  -- the element at `S` is given by the numbering of `S`
  have ex : ∀ (S : Finset (Fin (M + 1))) (a b : Fin (M + 1)) (m : ℤ), HasEnds S a b m →
      InHorn i S → ∃ f : (D.Map (X a) (X b)).X m, ∀ (l : ℕ) (α : Fin (l + 1) →o Fin (M + 1)) h,
        Function.Injective α → ∀ (J : Finset (Fin (l + 1))) (a' b') (s : HasEnds J a' b' m),
          α a' = a → α b' = b → J.image α = S → HEq ((G l α h).2 J s) f := by
    intro S a b m hS hH
    obtain ⟨l0, α0, a0, b0, inj0, hS0, ha0, hb0, s0⟩ := hS.exists_orderHom
    have hl0 : #S = l0 + 1 := by rw [← hS0, card_image_of_injective _ inj0]; simp
    have hH0 : InHorn i (univ.image α0) := by rwa [hS0]
    refine ⟨cast (by rw [hX, hX, ha0, hb0]) ((G l0 α0 hH0).2 univ s0), ?_⟩
    intro l α h hα J a' b' s ha hb him
    refine HEq.trans ?_ (cast_heq _ _).symm
    have hJ : #J = l0 + 1 := by rw [← hl0, ← him, card_image_of_injective _ hα]
    let β : Fin (l0 + 1) →o Fin (l + 1) := (J.orderEmbOfFin hJ).toOrderHom
    have hβ : Function.Injective β := (J.orderEmbOfFin hJ).injective
    have imβ : univ.image β = J := by
      apply coe_injective
      rw [coe_image, coe_univ, Set.image_univ]
      exact range_orderEmbOfFin J hJ
    have hcomp : α.comp β = α0 := by
      apply OrderHom.ext
      refine (orderEmbOfFin_unique hl0 (f := α.comp β) (fun x => ?_) ?_).trans
        (orderEmbOfFin_unique hl0 (f := α0) (fun x => ?_) ?_).symm
      · rw [← him]; exact mem_image_of_mem _ (orderEmbOfFin_mem J hJ x)
      · exact (α.monotone.strictMono_of_injective hα).comp (J.orderEmbOfFin hJ).strictMono
      · rw [← hS0]; exact mem_image_of_mem _ (mem_univ x)
      · exact α0.monotone.strictMono_of_injective inj0
    have e1 : G l0 α0 hH0 = D.pullback β (G l α h) := by
      rw [← hG l0 l β α h (by rw [hcomp]; exact hH0)]; congr 1; exact hcomp.symm
    refine HEq.trans ?_ (heq_snd e1 s0 s0 rfl rfl rfl).symm
    rw [pullback_snd_of_injOn β _ s0 hβ.injOn]
    refine heq_snd rfl _ _ imβ.symm (hα ?_) (hα ?_)
    · rw [ha, ← ha0, ← hcomp]; rfl
    · rw [hb, ← hb0, ← hcomp]; rfl
  classical
  choose f hf using ex
  refine ⟨⟨X, fun S {a b m} hS => if hH : InHorn i S then f S a b m hS hH else 0⟩, ?_⟩
  intro l α h hα
  refine family_ext (funext fun a => hX l α h a) fun J a b m s => ?_
  rw [pullback_snd_of_injOn α _ s hα.injOn]
  dsimp only
  rw [dite_eq_left (h.mono (image_subset_image (subset_univ J)))]
  exact hf _ _ _ _ _ _ l α h hα J a b s rfl rfl rfl

private theorem cast_boundary {n : ℕ} (X : Fin (n + 1) → C)
    (F : ∀ (_ : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ), (D.Map (X a) (X b)).X m)
    {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} {m m' : ℤ} (h : m' = m)
    (e : ((D.Map (X a) (X b)).X (m' - 1) : Type v) = (D.Map (X a) (X b)).X (m - 1)) :
    cast e (D.boundary X F I a b m') = D.boundary X F I a b m := by
  subst h; rfl

/-- A family that satisfies the coherence equations on an inner horn can be changed outside the
horn so that it becomes coherent. -/
theorem exists_isCoherent_of_horn {M : ℕ} (i : Fin (M + 1)) (h0 : 0 < i) (h1 : i < Fin.last M)
    (x : D.Family M) (hx : ∀ I a b m, HasEnds I a b m → InHorn i I →
      D.diff (D.coeff x I a b m) = D.boundary x.1 (D.coeff x) I a b m) :
    ∃ y : D.Family M, D.IsCoherent y ∧ ∀ (l : ℕ) (α : Fin (l + 1) →o Fin (M + 1)),
      InHorn i (univ.image α) → Function.Injective α → D.pullback α y = D.pullback α x := by
  classical
  -- `Fh` is the part of `x` on the horn, and `v` is the new element at the complement of `i`
  let Fh : ∀ (_ : Finset (Fin (M + 1))) (a b : Fin (M + 1)) (m : ℤ),
      (D.Map (x.1 a) (x.1 b)).X m :=
    fun I a b m => if InHorn i I then D.coeff x I a b m else 0
  let v (a b : Fin (M + 1)) (m : ℤ) : (D.Map (x.1 a) (x.1 b)).X m :=
    -signAt univ i • cast (by rw [add_sub_cancel_right]) (D.boundary x.1 Fh univ a b (m + 1))
  let y : D.Family M := ⟨x.1, fun I {a b m} _ => if InHorn i I then D.coeff x I a b m else
    if I = univ then 0 else v a b m⟩
  have yh : ∀ I a b m, HasEnds I a b m → InHorn i I → D.coeff y I a b m = D.coeff x I a b m :=
    fun I a b m s h => by rw [coeff_of y s]; exact ite_eq_left h
  have hu : ¬ InHorn i (univ : Finset (Fin (M + 1))) := fun ⟨j, _, h⟩ => h (mem_univ j)
  have hui : ¬ InHorn i (univ.erase i : Finset (Fin (M + 1))) := fun ⟨j, h, h'⟩ =>
    h' (by simp [h])
  have yu : ∀ a b m, D.coeff y univ a b m = 0 := fun a b m => by
    by_cases s : HasEnds (univ : Finset (Fin (M + 1))) a b m
    · rw [coeff_of y s]; exact (ite_eq_right hu).trans (ite_eq_left rfl)
    · exact dite_eq_right s
  have yi : ∀ a b m, HasEnds (univ.erase i) a b m → D.coeff y (univ.erase i) a b m = v a b m :=
    fun a b m s => by
      rw [coeff_of y s]
      exact (ite_eq_right hui).trans (ite_eq_right fun h =>
        notMem_erase i (univ : Finset (Fin (M + 1))) (by rw [h]; exact mem_univ i))
  have ends : ∀ {a b m}, HasEnds (univ : Finset (Fin (M + 1))) a b m → a = 0 ∧ b = Fin.last M := by
    intro a b m s
    exact ⟨le_antisymm (s.2.2.2.1 0 (mem_univ _)).1 (Fin.zero_le _),
      le_antisymm (Fin.le_last _) (s.2.2.2.1 (Fin.last M) (mem_univ _)).2⟩
  -- the subsets in the boundary of the full subset lie in the horn, except the complement of `i`
  have hoU : ∀ {a b m}, HasEnds (univ : Finset (Fin (M + 1))) a b m → ∀ j ∈ between univ a b,
      InHorn i (above univ j) := by
    intro a b m s j hj
    exact ⟨0, h0.ne, by have := (ends s).1; grind⟩
  have hoL : ∀ {a b m}, HasEnds (univ : Finset (Fin (M + 1))) a b m → ∀ j ∈ between univ a b,
      InHorn i (below univ j) := by
    intro a b m s j hj
    exact ⟨Fin.last M, h1.ne', by have := (ends s).2; grind⟩
  have hoE : ∀ j, j ≠ i → InHorn i (univ.erase j) := fun j hj => ⟨j, hj, by simp⟩
  have hiU : ∀ {a b m}, HasEnds (univ : Finset (Fin (M + 1))) a b m → i ∈ between univ a b := by
    intro a b m s
    obtain ⟨rfl, rfl⟩ := ends s
    simp [h0, h1]
  have bdU : ∀ a b m, HasEnds (univ : Finset (Fin (M + 1))) a b m →
      D.boundary y.1 (D.coeff y) univ a b m = 0 := by
    intro a b m s
    have : D.boundary x.1 (D.coeff y) univ a b m = D.boundary x.1 Fh univ a b m +
        ∑ j ∈ between univ a b, if j = i then signAt univ j • v a b (m - 1) else 0 := by
      rw [boundary, boundary, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [yh _ _ _ _ (s.above hj) (hoU s j hj), yh _ _ _ _ (s.below hj) (hoL s j hj),
        show Fh (above univ j) j b _ = D.coeff x (above univ j) j b _ from ite_eq_left (hoU s j hj),
        show Fh (below univ j) a j _ = D.coeff x (below univ j) a j _ from ite_eq_left (hoL s j hj)]
      by_cases hji : j = i
      · subst hji
        rw [yi _ _ _ (s.erase hj), show Fh (univ.erase j) a b _ = 0 from ite_eq_right hui,
          ite_eq_left rfl]
        module
      · rw [yh _ _ _ _ (s.erase hj) (hoE j hji),
          show Fh (univ.erase j) a b _ = D.coeff x (univ.erase j) a b _ from
            ite_eq_left (hoE j hji), ite_eq_right hji, add_zero]
    refine this.trans ?_
    rw [sum_ite_eq', ite_eq_left (hiU s)]
    simp only [v]
    rw [cast_boundary x.1 Fh (sub_add_cancel m 1), smul_smul, mul_neg, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩]
    module
  have ho : ∀ I a b m, HasEnds I a b m → InHorn i I →
      D.diff (D.coeff y I a b m) = D.boundary y.1 (D.coeff y) I a b m := by
    intro I a b m s h
    rw [yh I a b m s h]
    refine (hx I a b m s h).trans (boundary_congr x.1 _ s fun I' a b m hI s' => ?_)
    exact (yh I' a b m s' (h.mono hI.1)).symm
  refine ⟨y, (isCoherent_iff y).2 fun I a b m s => ?_, fun l α h hα => ?_⟩
  · by_cases h : InHorn i I
    · exact ho I a b m s h
    by_cases hI : I = univ
    · subst hI
      rw [yu, diff_zero, bdU a b m s]
    obtain rfl : I = univ.erase i := by
      ext j
      simp only [InHorn, not_exists, not_and, not_not] at h
      simp only [mem_erase, mem_univ, and_true]
      refine ⟨fun hj e => hI ?_, h j⟩
      ext l; simp only [mem_univ, iff_true]
      by_cases hl : l = i
      · rw [hl, ← e]; exact hj
      · exact h l hl
    obtain ⟨m, rfl⟩ : ∃ m0, m = m0 - 1 := ⟨m + 1, by lia⟩
    have s' : HasEnds (univ : Finset (Fin (M + 1))) a b m := by
      have h1' := card_erase_add_one (mem_univ i)
      have h2 := (s.2.2.2.1 0 (by simp [h0.ne])).1
      have h3 := (s.2.2.2.1 (Fin.last M) (by simp [h1.ne'])).2
      refine ⟨mem_univ _, mem_univ _, s.2.2.1,
        fun j _ => ⟨h2.trans (Fin.zero_le _), (Fin.le_last _).trans h3⟩, ?_⟩
      have := s.2.2.2.2
      lia
    -- compare the differential of the boundary at the full subset, which is zero
    have key := diff_boundary y.1 (D.coeff y) s'
      (fun j hj => ho _ _ _ _ (s'.above hj) (hoU s' j hj))
      (fun j hj => ho _ _ _ _ (s'.below hj) (hoL s' j hj))
    rw [bdU a b m s', diff_zero, sum_eq_single_of_mem i (hiU s') (fun j hj hji => by
      rw [ho _ _ _ _ (s'.erase hj) (hoE j hji), sub_self, smul_zero])] at key
    have key' := congrArg (fun z => signAt univ i • z) key
    simp only [smul_zero, smul_smul] at key'
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul] at key'
    exact sub_eq_zero.1 key'.symm
  · refine Sigma.ext rfl (heq_of_eq ?_)
    funext J a b q s
    rw [pullback_snd_of_injOn α y s hα.injOn, pullback_snd_of_injOn α x s hα.injOn, ← coeff_of,
      ← coeff_of]
    exact yh _ _ _ _ (s.image α hα.injOn) (h.mono (image_subset_image (subset_univ J)))

/-- Every model of the differential graded nerve is a quasicategory. -/
theorem NerveModel.quasicategory (M : D.NerveModel) : M.toSSet.Quasicategory := by
  refine SSet.quasicategory_of_filler M.toSSet fun n i σ₀ h0 h1 => ?_
  have hmem : ∀ (l : ℕ) (α : Fin (l + 1) →o Fin (n + 2 + 1)), InHorn i (univ.image α) →
      (SSet.stdSimplex.objEquiv.{max w v}.symm (SimplexCategory.Hom.mk α) :
        (Δ[n + 2] : SSet.{max w v}) _⦋l⦌) ∈
          (Λ[n + 2, i] : (Δ[n + 2] : SSet.{max w v}).Subcomplex).obj (.op ⦋l⦌) := by
    rintro l α ⟨j, hj, hj'⟩
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨j, hj, fun ⟨a, ha⟩ => hj' ?_⟩
    exact mem_image.2 ⟨a, mem_univ _, ha⟩
  let G : ∀ (l : ℕ) (α : Fin (l + 1) →o Fin (n + 2 + 1)), InHorn i (univ.image α) → D.Family l :=
    fun l α h => (M.equiv l (σ₀.app (.op ⦋l⦌) ⟨_, hmem l α h⟩)).1
  obtain ⟨x, hx⟩ := exists_family_of_faces i (by lia) G (by
    intro l l' β α h h'
    refine Eq.trans ?_ (M.equiv_map l l' (SimplexCategory.Hom.mk β) _)
    refine congrArg (fun z => (M.equiv l z).1) ?_
    exact NatTrans.naturality_apply σ₀
      (show ⦋l⦌ ⟶ ⦋l'⦌ from SimplexCategory.Hom.mk β).op ⟨_, hmem l' α h⟩)
  obtain ⟨y, hy, hxy⟩ := exists_isCoherent_of_horn i h0 h1 x (by
    intro I a b m s hI
    obtain ⟨l, α, a, b, hα, im, rfl, rfl, s0⟩ := s.exists_orderHom
    have hH : InHorn i (univ.image α) := by rw [im]; exact hI
    have h2 : D.IsCoherent (D.pullback α x) := by
      rw [← hx l α hH hα]; exact (M.equiv l _).2
    have h3 := (isCoherent_iff _).1 h2 univ a b m s0
    change D.diff (pullbackCoeff α x univ a b m) =
      D.boundary (fun j => x.1 (α j)) (pullbackCoeff α x) univ a b m at h3
    rw [pullbackCoeff_of_injOn α x s0 hα.injOn,
      boundary_image x.1 (D.coeff x) α (pullbackCoeff α x) s0 hα.injOn
        (fun I a b q _ hs => pullbackCoeff_of_injOn α x hs hα.injOn)] at h3
    rw [← im]; exact h3)
  refine ⟨(M.equiv _).symm ⟨y, hy⟩, fun j hj => (M.equiv _).injective (Subtype.ext ?_)⟩
  have hH : InHorn i (univ.image (SimplexCategory.δ j).toOrderHom) :=
    ⟨j, hj, by simp only [mem_image, not_exists, not_and]; exact fun a _ => Fin.succAbove_ne j a⟩
  refine (M.equiv_map _ _ (SimplexCategory.δ j) _).trans ?_
  rw [Equiv.apply_symm_apply]
  refine (hxy _ _ hH Fin.succAbove_right_injective).trans
    ((hx _ _ hH Fin.succAbove_right_injective).symm.trans ?_)
  rfl

/-- The differential graded nerve is a quasicategory. -/
instance quasicategory_nerve : D.nerve.Quasicategory :=
  D.nerveModel.quasicategory

end DGCategory

end HigherAlgebra
