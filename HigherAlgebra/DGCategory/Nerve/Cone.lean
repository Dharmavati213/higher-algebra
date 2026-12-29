module

public import HigherAlgebra.DGCategory.Nerve.Family
public import HigherAlgebra.DoldKan.ConeFamily

/-!
# Families that are constant away from the last vertex

Let `x` and `y` be families on a point, which are objects `X` and `Y` of a differential graded
category. A family on `Fin (n + 2)` is a cone from `x` to `y` if its restriction to the elements
before the last one is constant at `x` and its last object is `Y`. The remaining data are the
elements at the subsets that contain the last vertex. All of them lie in the complex `D.Map X Y`,
so they form a cone family of this complex.

This file shows that cones from `x` to `y` are the same as cone families of `D.Map X Y`, and that
the family is coherent if and only if the cone family is coherent. In the condition of coherence at
a subset `I` with least element `a`, at most one composite with the constant part is not zero. It
belongs to the second element of `I` and gives the term for `I.erase a`.
-/

@[expose] public section

open CategoryTheory Finset
open HigherAlgebra.DoldKan (ConeFamily IsCone cone isCone_cone countAfter)
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} {n : ℕ}

/-- The restriction of `F` to the elements before the last one is constant at `x`, and the
restriction to the last element is `y`. -/
def IsConeOver (x y : D.Family 0) (F : D.Family (n + 1)) : Prop :=
  D.pullback ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ F =
      D.pullback (OrderHom.const _ 0) x ∧
    D.pullback (OrderHom.const _ (Fin.last (n + 1))) F = y

/-- The elements of the family `F` at the subsets that contain the last vertex are given by the cone
family `f`. This is an equality of triples, because the objects of `F` agree with `X` and `Y` only
up to equality. -/
def HasConeFamily {X Y : C} (F : D.Family (n + 1)) (f : ConeFamily (D.Map X Y) n) : Prop :=
  ∀ (I : Finset (Fin (n + 2))) (a : Fin (n + 2)) (m : ℤ) (h : HasEnds I a (Fin.last (n + 1)) m)
    (h' : IsCone I m), (⟨_, _, F.2 I h⟩ : Σ X Y : C, (D.Map X Y).X m) = ⟨X, Y, f I h'⟩

section Transport

variable {X X' X'' Y Y' Y'' : C}

/-- Transport of morphisms along equalities of objects. -/
private def castHom (h : X = X') (h' : Y = Y') (m : ℤ) :
    (D.Map X Y).X m →+ (D.Map X' Y').X m := by
  subst h h'; exact AddMonoidHom.id _

private theorem castHom_diff (h : X = X') (h' : Y = Y') (m : ℤ) (f : (D.Map X Y).X m) :
    castHom h h' (m - 1) (D.diff f) = D.diff (castHom h h' m f) := by
  subst h h'; rfl

private theorem castHom_castHom (g : X = X') (g' : Y = Y') (h : X' = X'') (h' : Y' = Y'') (m : ℤ)
    (f : (D.Map X Y).X m) :
    castHom h h' m (castHom g g' m f) = castHom (g.trans h) (g'.trans h') m f := by
  subst h h' g g'; rfl

private theorem castHom_injective (h : X = X') (h' : Y = Y') (m : ℤ) :
    Function.Injective (castHom (D := D) h h' m) := by
  subst h h'; exact fun _ _ h => h

private theorem sigma_eq_iff {m : ℤ} (f : (D.Map X Y).X m) (g : (D.Map X' Y').X m) :
    (⟨X, Y, f⟩ : Σ X Y : C, (D.Map X Y).X m) = ⟨X', Y', g⟩ ↔ ∃ h h', castHom h h' m f = g := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem heq_of_castHom {m : ℤ} {f : (D.Map X Y).X m} {g : (D.Map X' Y').X m}
    (h : X = X') (h' : Y = Y') (e : castHom h h' m f = g) : HEq f g := by
  subst h h' e; rfl

open Classical in
/-- The identity if the objects are equal and the degree is zero, and zero otherwise. -/
private noncomputable def oneOrZero (D : DGCategory.{w, v} k C) (X Y : C) (m : ℤ) :
    (D.Map X Y).X m :=
  if h : X = Y ∧ m = 0 then D.castOne X Y m h else 0

private theorem oneOrZero_of_ne {m : ℤ} (hm : m ≠ 0) : D.oneOrZero X Y m = 0 :=
  dite_eq_right fun h => hm h.2

private theorem castHom_oneOrZero (h : X = X') (h' : Y = Y') (m : ℤ) :
    castHom h h' m (D.oneOrZero X Y m) = D.oneOrZero X' Y' m := by
  subst h h'; rfl

private theorem compose_oneOrZero (h : X = X') (F : ∀ p, (D.Map X' Y).X p) {m p q : ℤ}
    (hq : q = 0) (hp : p = m) :
    D.compose m (F p) (D.oneOrZero X X' q) = castHom h.symm rfl m (F m) := by
  subst h hq hp
  rw [oneOrZero, dite_eq_left ⟨rfl, rfl⟩, compose_of (add_zero p)]
  exact D.comp_one _

private theorem compose_oneOrZero_of_ne {p : ℤ} (g : (D.Map X' Y).X p) {m q : ℤ} (hq : q ≠ 0) :
    D.compose m g (D.oneOrZero X X' q) = 0 := by
  rw [oneOrZero_of_ne hq, compose_zero]

end Transport

section Subsets

/-- A subset that contains the last vertex has a least element. -/
theorem exists_hasEnds_of_isCone {I : Finset (Fin (n + 2))} {m : ℤ} (h : IsCone I m) :
    ∃ a, HasEnds I a (Fin.last (n + 1)) m := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne : I.Nonempty := ⟨_, h2⟩
  refine ⟨I.min' hne, min'_mem _ _, h2, lt_of_le_of_ne (Fin.le_last _) fun e => ?_,
    fun i hi => ⟨min'_le _ _ hi, Fin.le_last _⟩, h3⟩
  have := card_le_card (show I ⊆ {Fin.last (n + 1)} from fun i hi =>
    mem_singleton.2 (le_antisymm (Fin.le_last _) (e ▸ min'_le _ _ hi)))
  rw [card_singleton] at this
  lia

/-- A subset whose greatest element is the last vertex. -/
theorem isCone_of_hasEnds {I : Finset (Fin (n + 2))} {a : Fin (n + 2)} {m : ℤ}
    (h : HasEnds I a (Fin.last (n + 1)) m) : IsCone I m :=
  ⟨h.nonneg, h.2.1, h.2.2.2.2⟩

private theorem exists_image_castSucc {J : Finset (Fin (n + 2))} {a b : Fin (n + 2)} {q : ℤ}
    (h : HasEnds J a b q) (hb : b ≠ Fin.last (n + 1)) :
    ∃ (J' : Finset (Fin (n + 1))) (a' b' : Fin (n + 1)), J'.image Fin.castSucc = J ∧
      a'.castSucc = a ∧ b'.castSucc = b ∧ HasEnds J' a' b' q := by
  obtain ⟨J', rfl⟩ := DoldKan.exists_image_castSucc_eq (J := J) fun hj =>
    hb (le_antisymm (Fin.le_last _) (h.2.2.2.1 _ hj).2)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a', ha', rfl⟩ := mem_image.1 h1
  obtain ⟨b', hb', rfl⟩ := mem_image.1 h2
  refine ⟨J', a', b', rfl, rfl, rfl, ha', hb', h3, fun i hi => h4 _ (mem_image_of_mem _ hi), ?_⟩
  rw [← h5, card_image_of_injective J' (Fin.castSucc_injective _)]

variable {N : ℕ} {I : Finset (Fin (N + 1))} {a b i j : Fin (N + 1)} {m : ℤ}

private theorem signAt_eq (h : HasEnds I a b m) (hi : i ∈ between I a b) :
    signAt I i = -(-1 : ℤ) ^ #{j ∈ I | i < j ∧ j < b} := by
  have : {j ∈ I | i < j} = insert b {j ∈ I | i < j ∧ j < b} := by grind
  rw [signAt, this, card_insert_of_notMem (by simp), pow_succ]
  simp

private theorem filter_lt_eq (h : HasEnds I a b m) :
    {i ∈ I | i < b} = insert a (between I a b) := by
  grind

private theorem not_nonneg_sub_one (h : HasEnds I a b m) (h' : between I a b = ∅) :
    ¬ 0 ≤ m - 1 := by
  have := card_le_card (show I ⊆ {a, b} from fun j hj => by
    have : j ∉ between I a b := by simp [h']
    grind)
  rw [card_pair h.2.2.1.ne] at this
  have := h.2.2.2.2
  lia

/-- Let `i` be the least element between the ends. The part below `i` has degree zero, and the part
above `i` is `I` without its least element. -/
private theorem second (h : HasEnds I a b m) (hi : i ∈ between I a b)
    (hm : ∀ j ∈ between I a b, i ≤ j) : (#(below I i) - 2 : ℤ) = 0 ∧
      (#(above I i) - 2 : ℤ) = m - 1 ∧ above I i = I.erase a ∧
      #{j ∈ I | a < j ∧ j < b} = #{j ∈ I | i < j ∧ j < b} + 1 := by
  have hm' (j) (h1 : j ∈ I) (h2 : a < j) (h3 : j < b) : i ≤ j := hm j (by grind)
  clear hm
  have h0 : (#(below I i) - 2 : ℤ) = 0 := by
    rw [show below I i = {a, i} by grind, card_pair (by grind)]; rfl
  refine ⟨h0, by have := h.degree_add hi; lia, by grind, ?_⟩
  rw [← card_insert_of_notMem (a := i) (s := {j ∈ I | i < j ∧ j < b}) (by simp)]
  congr 1; grind

private theorem card_below_ne (h : HasEnds I a b m) (hi : i ∈ between I a b)
    (hj : j ∈ between I a b) (hij : i < j) : (#(below I j) - 2 : ℤ) ≠ 0 := by
  have h5 := card_le_card (show {a, i, j} ⊆ below I j by grind)
  rw [card_eq_three.2 ⟨a, i, j, by grind⟩] at h5
  lia

end Subsets

section Shape

/-- The concrete description of cones: the objects before the last one are `X`, the last one is `Y`,
and the elements at subsets without the last vertex are identities or zero. -/
private structure IsConeShape (F : D.Family (n + 1)) (X Y : C) : Prop where
  obj : ∀ i, i ≠ Fin.last (n + 1) → F.1 i = X
  last : F.1 (Fin.last (n + 1)) = Y
  const : ∀ J a b q, HasEnds J a b q → b ≠ Fin.last (n + 1) →
    D.coeff F J a b q = D.oneOrZero (F.1 a) (F.1 b) q

private theorem castHom_coeff {F G : D.Family n} (h : F = G) (I a b m) :
    castHom (congrArg (fun F => F.1 a) h) (congrArg (fun F => F.1 b) h) m (D.coeff F I a b m) =
      D.coeff G I a b m := by
  subst h; rfl

private theorem coeff_const (x : D.Family 0) {J : Finset (Fin (n + 1))} {a b : Fin (n + 1)} {q : ℤ}
    (h : HasEnds J a b q) : D.coeff (D.pullback (OrderHom.const _ 0) x) J a b q =
      D.oneOrZero (x.1 0) (x.1 0) q := by
  by_cases hq : q = 0
  · exact (pullbackCoeff_of_eq (OrderHom.const _ 0) x h rfl hq).trans
      (dite_eq_left ⟨rfl, hq⟩).symm
  · exact (pullbackCoeff_eq_zero (OrderHom.const _ 0) x
      (fun hh => h.2.2.1.ne (hh h.1 h.2.1 rfl)) fun hh => hq hh.2).trans
        (oneOrZero_of_ne hq).symm

private theorem isConeOver_iff (F : D.Family (n + 1)) (x y : D.Family 0) :
    IsConeOver x y F ↔ IsConeShape F (x.1 0) (y.1 0) := by
  let ι : Fin (n + 1) →o Fin (n + 2) := ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
  have hι (J : Finset (Fin (n + 1))) : Set.InjOn ι J := (Fin.castSucc_injective _).injOn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, congrArg (fun G => G.1 0) h2, fun J a b q h hb => ?_⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      exact congrArg (fun G => G.1 i) h1
    · obtain ⟨J', a', b', rfl, rfl, rfl, h'⟩ := exists_image_castSucc h hb
      have e := castHom_coeff h1 J' a' b' q
      rw [coeff_const _ h'] at e
      apply castHom_injective (congrArg (fun F => F.1 a') h1) (congrArg (fun F => F.1 b') h1)
      refine Eq.trans ?_ (e.trans (castHom_oneOrZero _ _ _).symm)
      exact congrArg _ (pullbackCoeff_of_injOn ι F h' (hι J')).symm
  · intro h
    refine ⟨family_ext (funext fun i => h.obj _ (Fin.castSucc_lt_last i).ne) fun J a b q hJ => ?_,
      family_ext (funext fun i => ?_) fun J a b q hJ => ?_⟩
    · refine heq_of_castHom (h.obj _ (Fin.castSucc_lt_last a).ne)
        (h.obj _ (Fin.castSucc_lt_last b).ne) ?_
      rw [← coeff_of _ hJ, ← coeff_of (D.pullback (OrderHom.const _ 0) x) hJ, coeff_const _ hJ]
      exact (congrArg _ ((pullbackCoeff_of_injOn ι F hJ (hι J)).trans
        (h.const _ _ _ _ (hJ.image ι (hι J)) (Fin.castSucc_lt_last b).ne))).trans
          (castHom_oneOrZero _ _ _)
    · rw [Subsingleton.elim (α := Fin 1) i 0]; exact h.last
    · exact absurd hJ.2.2.1 (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)

variable {X Y : C}

private theorem IsConeShape.hasConeFamily_iff {F : D.Family (n + 1)} (hF : IsConeShape F X Y)
    (f : ConeFamily (D.Map X Y) n) :
    HasConeFamily F f ↔ ∀ I a m (h : HasEnds I a (Fin.last (n + 1)) m),
      castHom (hF.obj a h.2.2.1.ne) hF.last m (D.coeff F I a (Fin.last (n + 1)) m) =
        f.coeff I m := by
  refine forall₄_congr fun I a m h => ?_
  rw [coeff_of _ h, f.coeff_of (isCone_of_hasEnds h)]
  constructor
  · intro h1
    obtain ⟨_, _, e⟩ := (sigma_eq_iff _ _).1 (h1 (isCone_of_hasEnds h))
    exact e
  · exact fun h1 _ => (sigma_eq_iff _ _).2 ⟨hF.obj a h.2.2.1.ne, hF.last, h1⟩

private theorem castHom_boundary {F : D.Family (n + 1)} (hF : IsConeShape F X Y)
    {f : ConeFamily (D.Map X Y) n} (hf : HasConeFamily F f) {I : Finset (Fin (n + 2))}
    {a : Fin (n + 2)} {m : ℤ} (h : HasEnds I a (Fin.last (n + 1)) m) :
    castHom (hF.obj a h.2.2.1.ne) hF.last (m - 1)
        (D.boundary F.1 (D.coeff F) I a (Fin.last (n + 1)) m) =
      -∑ i ∈ I with i < Fin.last (n + 1), (-1 : ℤ) ^ countAfter I i •
        f.coeff (I.erase i) (m - 1) := by
  rw [hF.hasConeFamily_iff] at hf
  have comp : ∑ i ∈ between I a (Fin.last (n + 1)), signAt I i • castHom (hF.obj a h.2.2.1.ne)
      hF.last (m - 1) (D.compose (m - 1) (D.coeff F (above I i) i (Fin.last (n + 1))
        (#(above I i) - 2)) (D.coeff F (below I i) a i (#(below I i) - 2))) =
      (-1 : ℤ) ^ countAfter I a • f.coeff (I.erase a) (m - 1) := by
    rcases (between I a (Fin.last (n + 1))).eq_empty_or_nonempty with h1 | h1
    · rw [h1, sum_empty, f.coeff_eq_zero fun hh => not_nonneg_sub_one h h1 hh.1, smul_zero]
    · obtain ⟨i, hi, hm⟩ : ∃ i ∈ between I a (Fin.last (n + 1)),
          ∀ j ∈ between I a (Fin.last (n + 1)), i ≤ j :=
        ⟨_, min'_mem _ h1, fun j hj => min'_le _ _ hj⟩
      have hl {j} (hj : j ∈ between I a (Fin.last (n + 1))) : j ≠ Fin.last (n + 1) :=
        (mem_filter.1 hj).2.2.ne
      obtain ⟨e1, e4, e2, e3⟩ := second h hi hm
      rw [sum_eq_single_of_mem i hi]
      · rw [hF.const _ _ _ _ (h.below hi) (hl hi), compose_oneOrZero
          ((hF.obj a h.2.2.1.ne).trans (hF.obj i (hl hi)).symm)
          (fun p => D.coeff F (above I i) i (Fin.last (n + 1)) p) e1 e4, castHom_castHom,
          hf _ i (m - 1) (e4 ▸ h.above hi), signAt_eq h hi, e2, countAfter, e3, pow_succ]
        simp
      · intro j hj hji
        rw [hF.const _ _ _ _ (h.below hj) (hl hj), compose_oneOrZero_of_ne _
          (card_below_ne h hi hj (lt_of_le_of_ne (hm j hj) hji.symm)), map_zero, smul_zero]
  rw [boundary, map_sum, filter_lt_eq h, sum_insert (by simp), ← comp, neg_add, ← sum_neg_distrib,
    ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [map_zsmul, map_sub, hf _ _ _ (h.erase hi), signAt_eq h hi, smul_sub, neg_smul, neg_smul]
  abel

end Shape

variable {x y : D.Family 0} {F : D.Family (n + 1)}

/-- A cone is determined by its cone family. -/
theorem IsConeOver.eq_of_hasConeFamily {G : D.Family (n + 1)} (hF : IsConeOver x y F)
    (hG : IsConeOver x y G) {f : ConeFamily (D.Map (x.1 0) (y.1 0)) n} (h1 : HasConeFamily F f)
    (h2 : HasConeFamily G f) : F = G := by
  rw [isConeOver_iff] at hF hG
  have ho (i) : F.1 i = G.1 i := by
    by_cases hi : i = Fin.last (n + 1)
    · rw [hi, hF.last, hG.last]
    · rw [hF.obj i hi, hG.obj i hi]
  refine family_ext (funext ho) fun J a b q h => ?_
  by_cases hb : b = Fin.last (n + 1)
  · subst hb
    obtain ⟨e, e', e''⟩ := (sigma_eq_iff _ _).1
      ((h1 _ _ _ h (isCone_of_hasEnds h)).trans (h2 _ _ _ h (isCone_of_hasEnds h)).symm)
    exact heq_of_castHom _ _ e''
  · refine heq_of_castHom (ho a) (ho b) ?_
    rw [← coeff_of F h, ← coeff_of G h, hF.const _ _ _ _ h hb, hG.const _ _ _ _ h hb,
      castHom_oneOrZero]

/-- A family has at most one cone family. -/
theorem HasConeFamily.unique {X Y : C} {f g : ConeFamily (D.Map X Y) n} (h1 : HasConeFamily F f)
    (h2 : HasConeFamily F g) : f = g := by
  funext I m h
  obtain ⟨a, ha⟩ := exists_hasEnds_of_isCone h
  obtain ⟨_, _, e⟩ := (sigma_eq_iff _ _).1 ((h1 _ _ _ ha h).symm.trans (h2 _ _ _ ha h))
  exact e

/-- Every cone has a cone family. -/
theorem IsConeOver.exists_hasConeFamily (hF : IsConeOver x y F) :
    ∃ f : ConeFamily (D.Map (x.1 0) (y.1 0)) n, HasConeFamily F f := by
  rw [isConeOver_iff] at hF
  choose a ha using fun I m (h : IsCone (n := n) I m) => exists_hasEnds_of_isCone h
  refine ⟨fun I m h => castHom (hF.obj _ (ha I m h).2.2.1.ne) hF.last m (F.2 I (ha I m h)), ?_⟩
  intro I b m h h'
  obtain rfl : b = a I m h' :=
    le_antisymm (h.2.2.2.1 _ (ha I m h').1).1 ((ha I m h').2.2.2.1 _ h.1).1
  exact (sigma_eq_iff _ _).2 ⟨_, _, rfl⟩

open Classical in
/-- Every cone family belongs to a cone. -/
theorem exists_isConeOver_hasConeFamily (x y : D.Family 0)
    (f : ConeFamily (D.Map (x.1 0) (y.1 0)) n) :
    ∃ F : D.Family (n + 1), IsConeOver x y F ∧ HasConeFamily F f := by
  let O : Fin (n + 2) → C := fun i => if i = Fin.last (n + 1) then y.1 0 else x.1 0
  have hO : ∀ i, i ≠ Fin.last (n + 1) → O i = x.1 0 := fun i hi => ite_eq_right hi
  have hY : O (Fin.last (n + 1)) = y.1 0 := ite_eq_left rfl
  let F : D.Family (n + 1) := ⟨O, fun I a b m h =>
    if hb : b = Fin.last (n + 1) then
      castHom (hO a (hb ▸ h.2.2.1.ne)).symm ((congrArg O hb).trans hY).symm m (f.coeff I m)
    else D.oneOrZero (O a) (O b) m⟩
  have hF : IsConeShape F (x.1 0) (y.1 0) := ⟨hO, hY, fun J a b q h hb => by
    rw [coeff_of _ h]; exact dite_eq_right hb⟩
  refine ⟨F, (isConeOver_iff _ _ _).2 hF, (hF.hasConeFamily_iff f).2 fun I a m h => ?_⟩
  rw [coeff_of _ h]
  exact (congrArg _ (dite_eq_left rfl)).trans (castHom_castHom _ _ _ _ _ _)

/-- A cone is coherent if and only if its cone family is coherent. -/
theorem IsConeOver.isCoherent_iff (hF : IsConeOver x y F)
    {f : ConeFamily (D.Map (x.1 0) (y.1 0)) n} (h : HasConeFamily F f) :
    D.IsCoherent F ↔ f.IsCoherent := by
  have h2 := hF.1
  rw [isConeOver_iff] at hF
  have hf := (hF.hasConeFamily_iff f).1 h
  rw [DGCategory.isCoherent_iff, f.isCoherent_iff]
  constructor
  · rintro h1 I m _ rfl hI
    obtain ⟨a, ha⟩ := exists_hasEnds_of_isCone hI
    refine neg_eq_iff_eq_neg.2 (Eq.trans ?_ (castHom_boundary hF h ha))
    rw [← h1 _ _ _ _ ha, castHom_diff, hf _ _ _ ha]
    rfl
  · intro h1 I a b m hI
    by_cases hb : b = Fin.last (n + 1)
    · subst hb
      apply castHom_injective (hF.obj a hI.2.2.1.ne) hF.last
      rw [castHom_boundary hF h hI, ← h1 _ _ _ rfl (isCone_of_hasEnds hI), castHom_diff,
        hf _ _ _ hI, neg_neg]
      rfl
    · let ι : Fin (n + 1) →o Fin (n + 2) := ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩
      have h3 : D.IsCoherent (D.pullback ι F) := h2 ▸ IsCoherent.pullback _ fun J a b _ h =>
        (h.2.2.1.ne (Subsingleton.elim (α := Fin 1) a b)).elim
      obtain ⟨J', a', b', rfl, rfl, rfl, h'⟩ := exists_image_castSucc hI hb
      have hι (J : Finset (Fin (n + 1))) : Set.InjOn ι J := (Fin.castSucc_injective _).injOn
      have h4 := (DGCategory.isCoherent_iff _).1 h3 _ _ _ _ h'
      exact (congrArg D.diff (pullbackCoeff_of_injOn ι F h' (hι J'))).symm.trans
        (h4.trans (boundary_image F.1 (D.coeff F) ι (pullbackCoeff ι F) h' (hι J')
          fun I a b q _ hI => pullbackCoeff_of_injOn ι F hI (hι I)))

/-- Let `β` be the extension of `α` that preserves the last vertex. If a cone has the cone family
`f`, then the restriction of the cone along `β` has the cone family that corresponds to the
restriction along `α` of the simplex family of `f`. -/
theorem HasConeFamily.toSimplexFamily_pullback {l : ℕ} {X Y : C} (α : ⦋l⦌ ⟶ ⦋n⦌)
    (β : Fin (l + 2) →o Fin (n + 2)) (hβ : ∀ i, β (Fin.castSucc i) = (α.toOrderHom i).castSucc)
    (hβ' : β (Fin.last (l + 1)) = Fin.last (n + 1)) {f : ConeFamily (D.Map X Y) n}
    {g : ConeFamily (D.Map X Y) l} (hf : HasConeFamily F f)
    (hg : HasConeFamily (D.pullback β F) g) :
    g.toSimplexFamily = f.toSimplexFamily.pullback α := by
  funext m σ
  change _ = f.toSimplexFamily m (σ ≫ α)
  by_cases hσ : Function.Injective σ.toOrderHom
  · have hc := isCone_cone hσ
    obtain ⟨a, ha⟩ := exists_hasEnds_of_isCone hc
    have hg' := hg _ a _ ha hc
    have im : (cone σ.toOrderHom).image β = cone (σ ≫ α).toOrderHom := by
      rw [cone, image_insert, hβ', image_image]
      exact congrArg _ (image_congr fun i _ => hβ _)
    have hinj : Function.Injective (σ ≫ α).toOrderHom ↔ Set.InjOn β (cone σ.toOrderHom) := by
      rw [← card_image_iff, im, card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
        card_image_of_injective univ (f := fun i => (σ.toOrderHom i).castSucc)
          fun a b hh => hσ (Fin.castSucc_injective _ hh), add_left_inj, card_image_iff]
      exact ⟨fun h => ((Fin.castSucc_injective _).comp h).injOn,
        fun h a b e => h (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) (congrArg _ e)⟩
    rw [g.toSimplexFamily_of_injective hσ, g.coeff_of hc]
    by_cases h : Function.Injective (σ ≫ α).toOrderHom
    · rw [f.toSimplexFamily_of_injective h, f.coeff_of (isCone_cone h)]
      have key (J : Finset (Fin (n + 2))) (b c) (hJ : HasEnds J b c m) (hc : c = Fin.last (n + 1))
          (e : J = cone (σ ≫ α).toOrderHom) : (⟨_, _, F.2 J hJ⟩ : Σ X Y : C, (D.Map X Y).X m) =
            ⟨X, Y, f _ (isCone_cone h)⟩ := by
        subst hc e; exact hf _ _ _ hJ _
      rw [pullback_snd_of_injOn β F ha (hinj.1 h)] at hg'
      obtain ⟨_, _, e⟩ := (sigma_eq_iff _ _).1
        (hg'.symm.trans (key _ _ _ (ha.image β (hinj.1 h)) hβ' im))
      exact congrArg _ e
    · have ha' : β a ≠ β (Fin.last (l + 1)) := by
        obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha.2.2.1.ne
        rw [hβ, hβ']; exact (Fin.castSucc_lt_last _).ne
      rw [f.toSimplexFamily_eq_zero h]
      obtain ⟨_, _, e⟩ := (sigma_eq_iff _ _).1 hg'
      rw [← e, pullback_snd ha]
      refine (congrArg _ ((congrArg _ (pullbackCoeff_eq_zero β F (hinj.not.1 h)
        fun hh => ha' hh.1)).trans (map_zero _))).trans (smul_zero _)
  · rw [g.toSimplexFamily_eq_zero hσ,
      f.toSimplexFamily_eq_zero (α := σ ≫ α) fun h => hσ (Function.Injective.of_comp h)]

end HigherAlgebra.DGCategory
