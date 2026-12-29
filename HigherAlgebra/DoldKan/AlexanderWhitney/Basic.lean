module

public import HigherAlgebra.Homology.MultiAdditiveTotalLift
public import HigherAlgebra.SimplexCategory.Block
public import Mathlib.AlgebraicTopology.DoldKan.Notations
import HigherAlgebra.Additive.MultiAdditiveComposition
import Mathlib.Tactic.Ring

/-!
# The Alexander–Whitney map of a multi-additive functor

Let `F` be a multi-additive functor of variables `j` in a finite linear order `J`, and let `X j` be
simplicial objects. Applying `F` in each degree gives the simplicial object `Functor.pi' X ⋙ F`. Let
`T` be the extension of `F` to nonnegatively graded chain complexes, given by a decomposition
`t : NatTotalComplexData F T`. The Alexander–Whitney map is a chain map from the alternating face
map complex of `Functor.pi' X ⋙ F` to the value of `T` on the complexes `K[X j]`. Its component at a
family of degrees `p` with sum `m` is `F` applied to the restrictions of the `X j` to the block of
`j` in the simplex `⦋m⦌`.

To see that this is a chain map, compare the components at a family of degrees `q` with sum `m`. The
differential of `T` contributes the faces of the blocks, where the block of one variable `i` is made
longer by one. The inner faces give the faces of `⦋m + 1⦌` in the interior of the block of `i`. The
last face for `i` cancels against the first face for the next variable. What remains are the first
and the last face of `⦋m + 1⦌`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.MultiAdditive HigherAlgebra.SimplexCategory
open HigherAlgebra.LinearOrderSum
open scoped Simplicial DoldKan

universe v v' u u' w

namespace HigherAlgebra.DoldKan

variable {J : Type w} [Fintype J] [LinearOrder J] {A : J → Type u} [∀ j, Category.{v} (A j)]
  {B : Type u'} [Category.{v'} B]

/-- A functor of several variables, applied in each degree to a family of simplicial objects. -/
@[expose] def levelwise (F : (∀ j, A j) ⥤ B) :
    (∀ j, SimplicialObject (A j)) ⥤ SimplicialObject B where
  obj X := Functor.pi' X ⋙ F
  map f :=
    { app k := F.map fun j => (f j).app k
      naturality _ _ g := (F.map_comp _ _).symm.trans <|
        (congrArg F.map (funext fun j => (f j).naturality g)).trans (F.map_comp _ _) }
  map_id _ := NatTrans.ext (funext fun _ => F.map_id _)
  map_comp _ _ := NatTrans.ext (funext fun _ => F.map_comp _ _)

variable [∀ j, Preadditive (A j)] [Preadditive B]

section Faces

variable (F : (∀ j, A j) ⥤ B) (X : ∀ j, SimplicialObject (A j)) {m : ℕ} (q : J → ℕ)
  (hq : ∑ j, q j = m)

/-- The inclusion of the block of `k` in `⦋m⦌`, composed with an inclusion in `⦋m + 1⦌`. The
predicate `P` says which vertices stay in place. The others are moved up by one. -/
private def shiftedBlock (P : J → ℕ → Prop) [∀ k l, Decidable (P k l)]
    (hP : ∀ k l l', l ≤ l' → P k l' → P k l) (k : J) : ⦋q k⦌ ⟶ ⦋m + 1⦌ :=
  SimplexCategory.mkHom
    { toFun l := ⟨∑ i with i < k, q i + l + if P k l then 0 else 1, by
        have := sum_lt_add_le_sum q k
        split_ifs <;> omega⟩
      monotone' l l' h := Fin.mk_le_mk.2 (by
        have h : (l : ℕ) ≤ l' := h
        have := hP k l l' h
        split_ifs <;> first | omega | tauto) }

/-- The value of `F` on the restrictions of the `X k` to the shifted blocks. -/
private def shiftedMap (P : J → ℕ → Prop) [∀ k l, Decidable (P k l)]
    (hP : ∀ k l l', l ≤ l' → P k l' → P k l) :
    K[Functor.pi' X ⋙ F].X (m + 1) ⟶ F.obj (termFamily (fun k => K[X k]) q) :=
  F.map fun k => (X k).map (shiftedBlock q hq P hP k).op

omit [∀ j, Preadditive (A j)] [Preadditive B] in
private lemma shiftedBlock_congr {P P' : J → ℕ → Prop} [∀ k l, Decidable (P k l)]
    [∀ k l, Decidable (P' k l)] {hP : ∀ k l l', l ≤ l' → P k l' → P k l}
    {hP' : ∀ k l l', l ≤ l' → P' k l' → P' k l} (k : J)
    (h : ∀ l ≤ q k, (P k l ↔ P' k l)) : shiftedBlock q hq P hP k = shiftedBlock q hq P' hP' k :=
  hom_ext_val fun l => congrArg (_ + ·) (if_congr (h l (Nat.lt_succ_iff.1 l.isLt)) rfl rfl)

private lemma shiftedMap_congr {P P' : J → ℕ → Prop} [∀ k l, Decidable (P k l)]
    [∀ k l, Decidable (P' k l)] {hP : ∀ k l l', l ≤ l' → P k l' → P k l}
    {hP' : ∀ k l l', l ≤ l' → P' k l' → P' k l} (h : ∀ k, ∀ l ≤ q k, (P k l ↔ P' k l)) :
    shiftedMap F X q hq P hP = shiftedMap F X q hq P' hP' :=
  congrArg F.map (funext fun k => by rw [shiftedBlock_congr q hq k (h k)])

/-- The faces of the longer blocks of the variables `i` add up to the faces of `⦋m + 1⦌`. -/
private lemma sum_shiftedMap :
    ∑ i, (-1 : ℤ) ^ (∑ k with k < i, q k) • ∑ j : Fin (q i + 2), (-1 : ℤ) ^ (j : ℕ) •
        shiftedMap F X q hq (fun k l => k < i ∨ k = i ∧ l < j) (by grind) =
      ∑ c : Fin (m + 2), (-1 : ℤ) ^ (c : ℕ) •
        shiftedMap F X q hq (fun k l => ∑ i with i < k, q i + l < c) (by grind) := by
  let f (c : ℕ) := (-1 : ℤ) ^ c •
    shiftedMap F X q hq (fun k l => ∑ i with i < k, q i + l < c) (by grind)
  let t (s : Finset J) := (-1 : ℤ) ^ (∑ k ∈ s, q k) •
    shiftedMap F X q hq (fun k _ => k ∈ s) (by grind)
  have hf : ∑ c ∈ Finset.range (m + 2), f c = t ∅ - t Finset.univ +
      ∑ c ∈ Finset.range (∑ k, q k), f (c + 1) := by
    have h₀ : f 0 = t ∅ := by
      dsimp only [f, t]
      rw [Finset.sum_empty, shiftedMap_congr F X q hq (P' := fun k _ => k ∈ (∅ : Finset J))]
      simp
    have h₁ : f (m + 1) = -t Finset.univ := by
      dsimp only [f, t]
      rw [hq, pow_succ, mul_neg_one, neg_smul,
        shiftedMap_congr F X q hq (P' := fun k _ => k ∈ (Finset.univ : Finset J))]
      intro k l hl
      have := sum_lt_add_le_sum q k
      simp only [Finset.mem_univ, iff_true]
      omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ', h₀, h₁, hq]
    abel
  refine Eq.trans ?_ (hf.symm.trans (Finset.sum_range f))
  rw [← sum_initialSegment_sub, ← sum_blocks, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, smul_add, smul_add, Finset.smul_sum,
    Finset.sum_range, ← add_assoc, add_right_comm, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · refine congrArg _ ((one_smul ℤ _).trans (shiftedMap_congr F X q hq (by simp)))
  · have h : ∑ k with k ≤ i, q k = ∑ k with k < i, q k + q i := by
      rw [add_comm, ← Finset.sum_insert (by simp)]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      simp [le_iff_eq_or_lt]
    dsimp only [t]
    rw [smul_smul, ← neg_smul, h]
    refine congrArg₂ (· • ·) (by simp; ring) (shiftedMap_congr F X q hq fun k l hl => ?_)
    simp only [Fin.val_succ, Fin.val_last, Finset.mem_filter, Finset.mem_univ, true_and,
      le_iff_lt_or_eq]
    refine or_congr_right (and_iff_left_of_imp ?_)
    rintro rfl
    omega
  · dsimp only [f]
    rw [smul_smul, ← pow_add]
    refine congrArg₂ (· • ·) rfl (shiftedMap_congr F X q hq fun k l hl => ?_)
    rw [Fin.val_succ, Fin.val_castSucc]
    have hj := j.isLt
    rcases lt_trichotomy k i with hk | rfl | hk
    · have := sum_lt_add_le_sum_lt q hk
      simp only [hk, true_or, true_iff]
      omega
    · simp only [lt_irrefl, true_and, false_or]
      omega
    · have := sum_lt_add_le_sum_lt q hk
      simp only [hk.not_gt, hk.ne', false_and, or_self, false_iff]
      omega

end Faces

section Differential

variable {C : Type u} [Category.{v} C] [Preadditive C] (Y : SimplicialObject C)

/-- The differential of the alternating face map complex after a simplicial operator. -/
private lemma map_comp_d {M a a' : ℕ} (e : a' + 1 = a) (θ : ⦋a⦌ ⟶ ⦋M⦌)
    (φ : Fin (a' + 2) → (⦋a'⦌ ⟶ ⦋M⦌))
    (h : ∀ j (l : Fin (a' + 1)), ((φ j).toOrderHom l : ℕ) = θ.toOrderHom
      ⟨if (l : ℕ) < j then l else l + 1, by have := l.isLt; dsimp; split_ifs <;> omega⟩) :
    Y.map θ.op ≫ K[Y].d a a' = ∑ j : Fin (a' + 2), (-1 : ℤ) ^ (j : ℕ) • Y.map (φ j).op := by
  subst e
  rw [AlternatingFaceMapComplex.obj_d_eq, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => (Preadditive.comp_zsmul _ _ _).trans (congrArg _ ?_)
  refine (Y.map_comp _ _).symm.trans (congrArg (fun φ => Y.map (Quiver.Hom.op φ)) ?_)
  exact hom_ext_val fun l => ((h j l).trans (congrArg (fun l => (θ.toOrderHom l : ℕ))
    (Fin.ext (δ_val j l).symm))).symm

/-- The identification of terms of equal degrees after a simplicial operator. -/
private lemma map_comp_XIsoOfEq_hom {M a a' : ℕ} (e : a = a') (θ : ⦋a⦌ ⟶ ⦋M⦌) (φ : ⦋a'⦌ ⟶ ⦋M⦌)
    (h : ∀ l : Fin (a' + 1), (φ.toOrderHom l : ℕ) = θ.toOrderHom ⟨l, by subst e; exact l.isLt⟩) :
    Y.map θ.op ≫ (K[Y].XIsoOfEq e).hom = Y.map φ.op := by
  subst e
  obtain rfl : φ = θ := hom_ext_val h
  exact Category.comp_id _

end Differential

variable {F : (∀ j, A j) ⥤ B} (hF : IsMultiAdditive F)
  {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ} (t : NatTotalComplexData F T)
  (X : ∀ j, SimplicialObject (A j))

/-- The value of `F` on the restrictions of the `X j` to the blocks of the variables. -/
@[expose] def mapBlocks (F : (∀ j, A j) ⥤ B) {m : ℕ} (p : J → ℕ) (hp : ∑ j, p j = m) :
    K[Functor.pi' X ⋙ F].X m ⟶ F.obj (termFamily (fun j => K[X j]) p) :=
  F.map fun j => (X j).map (blockInclusion p hp j).op

include hF in
/-- The differential of the variable `i` after the restriction to the blocks. -/
private lemma mapBlocks_comp_partialDifferential {m : ℕ} (p : J → ℕ) (hp : ∑ j, p j = m + 1)
    (i : J) (h : ∑ j, lowerDegree p i j = m) :
    mapBlocks X F p hp ≫ F.map (partialDifferential (fun j => K[X j]) p i) =
      ∑ j : Fin (lowerDegree p i i + 2), (-1 : ℤ) ^ (j : ℕ) •
        shiftedMap F X (lowerDegree p i) h (fun k l => k < i ∨ k = i ∧ l < j) (by grind) := by
  have hi := (sum_lowerDegree_eq_iff hp i).1 h
  have hself : lowerDegree p i i = p i - 1 := Function.update_self i _ p
  let f : (fun k => (X k) _⦋m + 1⦌) ⟶ termFamily (fun k => K[X k]) (lowerDegree p i) := fun k =>
    (X k).map (shiftedBlock (lowerDegree p i) h (fun k _ => k < i) (by grind) k).op
  let g (j : Fin (lowerDegree p i i + 2)) := shiftedBlock (lowerDegree p i) h
    (fun k l => k < i ∨ k = i ∧ l < j) (by grind)
  have hg (j) : F.map (Function.update f i ((X i).map (g j i).op)) =
      shiftedMap F X (lowerDegree p i) h (fun k l => k < i ∨ k = i ∧ l < j) (by grind) := by
    refine congrArg F.map (funext fun k => ?_)
    by_cases hk : k = i
    · subst hk
      exact Function.update_self k _ f
    · refine (Function.update_of_ne hk _ f).trans ?_
      refine congrArg (fun φ => (X k).map (Quiver.Hom.op φ)) (shiftedBlock_congr _ _ k ?_)
      simp [hk]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hg j))
  refine Eq.trans ?_ (hF.map_update_sum_zsmul f i Finset.univ _ _)
  refine (F.map_comp _ _).symm.trans (congrArg F.map (funext fun k => ?_))
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    refine (congrArg (_ ≫ ·) (dite_eq_left rfl)).trans
      (map_comp_d (X k) (by omega) _ (fun j => g j k) fun j l => ?_)
    have hs : ∑ i with i < k, lowerDegree p k i = ∑ i with i < k, p i :=
      Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.mem_filter.1 hl).2.ne _ _
    rw [blockInclusion_val]
    change _ + _ + _ = _
    rw [hs, add_assoc]
    simp only [lt_irrefl, true_and, false_or]
    split_ifs <;> rfl
  · rw [Function.update_of_ne hk]
    refine (congrArg (_ ≫ ·) (dite_eq_right hk)).trans
      (map_comp_XIsoOfEq_hom (X k) _ _ _ fun l => ?_)
    rw [blockInclusion_val]
    change _ + _ + _ = _
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · rw [ite_eq_left hk', add_zero]
      refine congrArg (· + _) (Finset.sum_congr rfl fun l hl => Function.update_of_ne ?_ _ _)
      exact ((Finset.mem_filter.1 hl).2.trans hk').ne
    · have hik : i ∈ Finset.univ.filter (· < k) := by simpa using hk'
      rw [ite_eq_right hk'.not_gt, Finset.sum_update_of_mem hik,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem hik p]
      dsimp only
      omega

/-- A sum over all ways to lower one degree by one, rearranged by the lowered degrees. -/
private lemma sum_piAntidiag_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (Ψ : (J → ℕ) → J → M) :
    ∑ p ∈ Finset.univ.piAntidiag (m + 1), ∑ i, (if p i = 0 then 0 else Ψ (lowerDegree p i) i) =
      ∑ q ∈ Finset.univ.piAntidiag m, ∑ i, Ψ q i := by
  simp only [← ite_not (p := _ = 0)]
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => (lowerDegree x.1 x.2, x.2))
    (fun x => (Function.update x.1 x.2 (x.1 x.2 + 1), x.2)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨p, i⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_piAntidiag, Finset.mem_univ,
      implies_true, and_true] at h ⊢
    exact (sum_lowerDegree_eq_iff h.1 i).2 (by omega)
  · rintro ⟨q, i⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_piAntidiag, Finset.mem_univ,
      implies_true, and_true, Function.update_self] at h ⊢
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) q] at h
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    omega
  · rintro ⟨p, i⟩ h
    have : p i ≠ 0 := (Finset.mem_filter.1 h).2
    have : p i - 1 + 1 = p i := by omega
    simp [this]
  · rintro ⟨q, i⟩ h
    simp

include hF in
private lemma lift_comp_d (m : ℕ) :
    t.lift (mapBlocks X F (m := m + 1)) ≫ (T.obj fun j => K[X j]).d (m + 1) m =
      K[Functor.pi' X ⋙ F].d (m + 1) m ≫ t.lift (mapBlocks X F) := by
  let Ψ (q : J → ℕ) (i : J) : K[Functor.pi' X ⋙ F].X (m + 1) ⟶ (T.obj fun j => K[X j]).X m :=
    if hq : ∑ j, q j = m then
      ((-1 : ℤ) ^ (∑ k with k < i, q k) • ∑ j : Fin (q i + 2), (-1 : ℤ) ^ (j : ℕ) •
        shiftedMap F X q hq (fun k l => k < i ∨ k = i ∧ l < j) (by grind)) ≫ t.ι _ m q hq
    else 0
  have hL : t.lift (mapBlocks X F (m := m + 1)) ≫ (T.obj fun j => K[X j]).d (m + 1) m =
      ∑ p ∈ Finset.univ.piAntidiag (m + 1), ∑ i,
        if p i = 0 then 0 else Ψ (lowerDegree p i) i := by
    rw [t.lift_eq_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp := (Finset.mem_piAntidiag.1 hp).1
    rw [dite_eq_left hp, Category.assoc, t.ι_d, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := sum_lowerDegree_eq_iff hp i
    by_cases h : ∑ j, lowerDegree p i j = m
    · have hs : ∑ k with k < i, lowerDegree p i k = ∑ k with k < i, p k :=
        Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.mem_filter.1 hl).2.ne _ _
      rw [dite_eq_left h, ite_eq_right (by have := hi.1 h; omega)]
      dsimp only [Ψ]
      rw [dite_eq_left h, Preadditive.comp_zsmul, ← Category.assoc,
        mapBlocks_comp_partialDifferential hF, Preadditive.zsmul_comp, hs]
    · rw [dite_eq_right h, comp_zero, ite_eq_left]
      by_contra h'
      exact h (hi.2 (by omega))
  rw [hL, sum_piAntidiag_succ, t.lift_eq_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq := (Finset.mem_piAntidiag.1 hq).1
  rw [dite_eq_left hq, ← Category.assoc]
  dsimp only [Ψ]
  simp only [dite_eq_left hq]
  rw [← Preadditive.sum_comp, sum_shiftedMap, AlternatingFaceMapComplex.obj_d_eq]
  refine congrArg (· ≫ t.ι (fun j => K[X j]) m q hq) (Eq.trans ?_
    (Preadditive.sum_comp _ _ _).symm)
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans (congrArg _ ?_) (Preadditive.zsmul_comp _ _ _).symm
  refine Eq.trans (congrArg F.map (funext fun k => ?_)) (F.map_comp _ _)
  refine Eq.trans (congrArg (fun φ => (X k).map (Quiver.Hom.op φ)) ?_) ((X k).map_comp _ _)
  refine hom_ext_val fun l => Eq.trans ?_ (δ_val c _).symm
  change _ + _ + _ = if ∑ i with i < k, q i + (l : ℕ) < c then _ else _
  split_ifs <;> rfl

/-- The Alexander–Whitney map of a multi-additive functor. -/
noncomputable def alexanderWhitney : K[Functor.pi' X ⋙ F] ⟶ T.obj fun j => K[X j] where
  f _ := t.lift (mapBlocks X F)
  comm' := by
    rintro _ m rfl
    exact lift_comp_d hF t X m

/-- The Alexander–Whitney map in degree `m` is given by its components. -/
theorem alexanderWhitney_f (m : ℕ) :
    (alexanderWhitney hF t X).f m = t.lift (mapBlocks X F) := by
  rfl

/-- The Alexander–Whitney map in degree `m` is a sum over all families of degrees with sum `m`. They
can be listed by any finite set `S`. -/
theorem alexanderWhitney_f_eq_sum (m : ℕ) (S : Finset (J → ℕ))
    (hS : ∀ p, p ∈ S ↔ ∑ j, p j = m) :
    (alexanderWhitney hF t X).f m = ∑ p ∈ S.attach,
      F.map (Y := termFamily (fun j => K[X j]) p.1)
        (fun j => (X j).map (blockInclusion p.1 ((hS p.1).1 p.2) j).op) ≫
          t.ι (fun j => K[X j]) m p.1 ((hS p.1).1 p.2) :=
  t.lift_eq_sum_attach _ S hS

/-- The Alexander–Whitney map is natural in the family of simplicial objects. -/
@[reassoc]
theorem alexanderWhitney_naturality {X Y : ∀ j, SimplicialObject (A j)} (f : X ⟶ Y) :
    AlternatingFaceMapComplex.map (X := Functor.pi' X ⋙ F) (Y := Functor.pi' Y ⋙ F)
        ((levelwise F).map f) ≫ alexanderWhitney hF t Y =
      alexanderWhitney hF t X ≫
        T.map (X := fun j => K[X j]) (Y := fun j => K[Y j])
          fun j => AlternatingFaceMapComplex.map (f j) := by
  ext m
  refine (t.comp_lift _ _).trans (Eq.trans ?_ (t.lift_comp_map_f _ _).symm)
  refine congrArg _ (funext fun p => funext fun hp => ?_)
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact congrArg F.map (funext fun j => ((f j).naturality _).symm)

/-- The Alexander–Whitney maps for two choices of the extension of `F` agree under the canonical
isomorphism. -/
@[reassoc]
theorem alexanderWhitney_comp_iso_hom {T' : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ}
    (t' : NatTotalComplexData F T') :
    alexanderWhitney hF t X ≫ (t.iso t').hom.app _ = alexanderWhitney hF t' X := by
  ext m
  exact t.lift_comp_iso_hom_app_f t' _

end HigherAlgebra.DoldKan
