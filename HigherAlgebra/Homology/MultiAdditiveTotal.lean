module

public import HigherAlgebra.Additive.MultiAdditive
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# The total complex of a multi-additive functor

Let `F` be a multi-additive functor of finitely many ordered variables, and let `K j` be a family of
chain complexes. The total complex has in degree `m` the coproduct of the objects
`F.obj fun j => (K j).X (p j)` over all families of degrees `p` with sum `m`. On the summand of `p`
its differential is the sum over `i` of the maps induced by the differential of `K i`. The sign of
the term `i` depends on the sum of the degrees `p j` with `j < i`.

The degrees lie in a cancellative commutative monoid `I` such as `ℕ` or `ℤ`. The differential of
`K i` goes from degree `p i` to degree `p i - 1`. A term is left out if this does not lower the
total degree by one, which happens in `ℕ` for `p i = 0`. No property of the subtraction is assumed.

`TotalComplexData s F T` consists of a coproduct decomposition of this form for a functor `T`, where
`s` gives the signs. The functor `total` has such a decomposition, and a functor has one exactly
when it is isomorphic to `total`. Every such functor is multi-additive.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w w'

namespace HigherAlgebra.MultiAdditive

variable {J : Type w} [Fintype J] [LinearOrder J] {A : J → Type u} [∀ j, Category.{v} (A j)]
  [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B] [Preadditive B]
variable {I : Type w'} [AddCancelCommMonoid I] [One I] [Sub I] [DecidableEq I]

/-- The terms of degrees `p j` of a family of chain complexes. -/
abbrev termFamily (K : ∀ j, ChainComplex (A j) I) (p : J → I) : ∀ j, A j :=
  fun j => (K j).X (p j)

/-- The family of degrees `p` with `p i` replaced by `p i - 1`. -/
abbrev lowerDegree (p : J → I) (i : J) : J → I :=
  Function.update p i (p i - 1)

/-- The differential of `K i` in the place `i` and the identity in the other places. -/
@[expose]
def partialDifferential (K : ∀ j, ChainComplex (A j) I) (p : J → I) (i : J) :
    termFamily K p ⟶ termFamily K (lowerDegree p i) :=
  fun j => if h : j = i then (K j).d _ _
    else ((K j).XIsoOfEq (Function.update_of_ne h _ _).symm).hom

/-- A decomposition of the terms of the complexes `T.obj K` as coproducts of values of `F`, with
the formulas for the differentials and for the maps `T.map f`. The function `s` gives the sign that
belongs to a sum of degrees. -/
structure TotalComplexData (s : I → ℤ) (F : (∀ j, A j) ⥤ B)
    (T : (∀ j, ChainComplex (A j) I) ⥤ ChainComplex B I) where
  /-- The inclusion of the summand of a family of degrees. -/
  ι (K : ∀ j, ChainComplex (A j) I) (m : I) (p : J → I) (hp : ∑ j, p j = m) :
    F.obj (termFamily K p) ⟶ (T.obj K).X m
  /-- The inclusions form a coproduct. -/
  isColimit (K : ∀ j, ChainComplex (A j) I) (m : I) :
    IsColimit (Cofan.mk ((T.obj K).X m) fun p : {p : J → I // ∑ j, p j = m} => ι K m p.1 p.2)
  /-- The differential on a summand. -/
  ι_d (K : ∀ j, ChainComplex (A j) I) (m : I) (p : J → I) (hp : ∑ j, p j = m + 1) :
    ι K (m + 1) p hp ≫ (T.obj K).d (m + 1) m =
      ∑ i, if h : ∑ j, lowerDegree p i j = m then
          s (∑ j with j < i, p j) • F.map (partialDifferential K p i) ≫ ι K m (lowerDegree p i) h
        else 0
  /-- A family of chain maps acts on each summand separately. -/
  ι_map (K L : ∀ j, ChainComplex (A j) I) (f : K ⟶ L) (m : I) (p : J → I) (hp : ∑ j, p j = m) :
    ι K m p hp ≫ (T.map f).f m = F.map (fun j => (f j).f (p j)) ≫ ι L m p hp

namespace TotalComplexData

variable {s : I → ℤ} {F : (∀ j, A j) ⥤ B}
  {T T' : (∀ j, ChainComplex (A j) I) ⥤ ChainComplex B I}

/-- Maps out of a term of `T.obj K` are determined on the summands. -/
theorem hom_ext (t : TotalComplexData s F T) {K : ∀ j, ChainComplex (A j) I} {m : I} {Z : B}
    {f g : (T.obj K).X m ⟶ Z} (h : ∀ p hp, t.ι K m p hp ≫ f = t.ι K m p hp ≫ g) : f = g :=
  (t.isColimit K m).hom_ext fun ⟨p, hp⟩ => h p hp

/-- A functor with a decomposition is multi-additive if `F` is. -/
theorem isMultiAdditive (t : TotalComplexData s F T) (hF : IsMultiAdditive F) :
    IsMultiAdditive T := by
  intro K L f i g g'
  ext m
  refine t.hom_ext fun p hp => ?_
  have key (g'' : K i ⟶ L i) : (fun k => (Function.update f i g'' k).f (p k)) =
      Function.update (fun k => (f k).f (p k)) i (g''.f (p i)) := by
    funext k
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, t.ι_map, t.ι_map, t.ι_map, key, key,
    key, ← Preadditive.add_comp, HomologicalComplex.add_f_apply]
  exact congrArg (· ≫ _) (hF _ _ _ _ _ _)

/-- A decomposition is transported along an isomorphism of functors. -/
def ofIso (t : TotalComplexData s F T) (e : T ≅ T') : TotalComplexData s F T' where
  ι K m p hp := t.ι K m p hp ≫ (e.hom.app K).f m
  isColimit K m := (t.isColimit K m).ofIsoColimit
    (Cofan.ext ((HomologicalComplex.eval _ _ m).mapIso (e.app K)) fun _ => rfl)
  ι_d K m p hp := by
    simp only [Category.assoc, HomologicalComplex.Hom.comm]
    rw [reassoc_of% (t.ι_d K m p hp), Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [Preadditive.zsmul_comp]
  ι_map K L f m p hp := by
    have h := HomologicalComplex.congr_hom (e.hom.naturality f) m
    simp only [HomologicalComplex.comp_f] at h
    rw [Category.assoc, ← h, reassoc_of% (t.ι_map K L f m p hp)]

/-- Two functors with a decomposition are isomorphic. -/
noncomputable def iso (t : TotalComplexData s F T) (t' : TotalComplexData s F T') : T ≅ T' :=
  let e (K) (m) : (T.obj K).X m ≅ (T'.obj K).X m :=
    (t.isColimit K m).coconePointUniqueUpToIso (t'.isColimit K m)
  have he (K m p hp) : t.ι K m p hp ≫ (e K m).hom = t'.ι K m p hp :=
    (t.isColimit K m).comp_coconePointUniqueUpToIso_hom (t'.isColimit K m) ⟨⟨p, hp⟩⟩
  NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents (e K) (by
      rintro _ m rfl
      refine t.hom_ext fun p hp => ?_
      rw [reassoc_of% (he K _ p hp), t'.ι_d, reassoc_of% (t.ι_d K _ p hp), Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [he, Preadditive.zsmul_comp]))
    (fun {K L} f => by
      ext m
      refine t.hom_ext fun p hp => ?_
      simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f]
      rw [reassoc_of% (he K _ p hp), t'.ι_map, reassoc_of% (t.ι_map K L f m p hp), he])

end TotalComplexData

/-- Only finitely many families of nonnegative degrees have a given sum. -/
theorem finite_setOf_nonneg_sum_eq {J I : Type*} [Fintype J] [AddCommMonoid I] [PartialOrder I]
    [IsOrderedAddMonoid I] [LocallyFiniteOrder I] (m : I) :
    {p : J → I | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = m}.Finite := by
  refine (Set.Finite.pi' fun _ : J => Set.finite_Icc (0 : I) m).subset fun p hp i => ⟨hp.1 i, ?_⟩
  exact hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

section Degrees

omit [DecidableEq I] in
private lemma sum_lowerDegree (p : J → I) (i : J) :
    ∑ j, lowerDegree p i j + p i = ∑ j, p j + (p i - 1) := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) p]
  ac_rfl

omit [DecidableEq I] in
/-- Lowering the degree `p i` lowers the total degree by one exactly when `p i - 1 + 1 = p i`. -/
theorem sum_lowerDegree_eq_iff {p : J → I} {m : I} (hp : ∑ j, p j = m + 1) (i : J) :
    ∑ j, lowerDegree p i j = m ↔ p i - 1 + 1 = p i := by
  have h := sum_lowerDegree p i
  rw [hp] at h
  constructor
  · intro h'
    rw [h', add_assoc] at h
    rw [add_comm]
    exact (add_left_cancel h).symm
  · intro h'
    refine add_right_cancel (b := p i) (h.trans ?_)
    rw [add_assoc, add_comm 1, h']

omit [Fintype J] [AddCancelCommMonoid I] [DecidableEq I] in
private lemma lowerDegree_comm (p : J → I) {i j : J} (h : i ≠ j) :
    lowerDegree (lowerDegree p i) j = lowerDegree (lowerDegree p j) i := by
  simp only [lowerDegree, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  exact Function.update_comm h _ _ _

end Degrees

omit [Sub I] [DecidableEq I] in
private lemma f_comp_XIsoOfEq_hom {C : Type*} [Category* C] [Preadditive C]
    {K L : ChainComplex C I} (f : K ⟶ L) {p q : I} (e : p = q) :
    f.f p ≫ (L.XIsoOfEq e).hom = (K.XIsoOfEq e).hom ≫ f.f q := by
  subst e; simp

section Construction

variable (s : I → ℤ) (F : (∀ j, A j) ⥤ B)
  [∀ m : I, HasCoproductsOfShape {p : J → I // ∑ j, p j = m} B]

/-- The terms of the total complex. -/
private noncomputable abbrev totalX (K : ∀ j, ChainComplex (A j) I) (m : I) : B :=
  ∐ fun p : {p : J → I // ∑ j, p j = m} => F.obj (termFamily K p.1)

/-- The inclusion of a summand. -/
private noncomputable def totalι (K : ∀ j, ChainComplex (A j) I) (m : I) (p : J → I)
    (hp : ∑ j, p j = m) : F.obj (termFamily K p) ⟶ totalX F K m :=
  Sigma.ι (fun p : {p : J → I // ∑ j, p j = m} => F.obj (termFamily K p.1)) ⟨p, hp⟩

omit [LinearOrder J] [Preadditive B] [Sub I] [DecidableEq I] in
variable {F} in
private lemma totalX_hom_ext {K : ∀ j, ChainComplex (A j) I} {m : I} {Z : B}
    {f g : totalX F K m ⟶ Z} (h : ∀ p hp, totalι F K m p hp ≫ f = totalι F K m p hp ≫ g) :
    f = g :=
  Sigma.hom_ext _ _ fun ⟨p, hp⟩ => h p hp

/-- The differential of the total complex, for all pairs of degrees. -/
private noncomputable def totalD (K : ∀ j, ChainComplex (A j) I) (m' m : I) :
    totalX F K m' ⟶ totalX F K m :=
  Sigma.desc fun p => ∑ i, if h : ∑ j, lowerDegree p.1 i j = m then
    s (∑ j with j < i, p.1 j) • F.map (partialDifferential K p.1 i) ≫
      totalι F K m (lowerDegree p.1 i) h else 0

@[reassoc]
private lemma totalι_totalD (K : ∀ j, ChainComplex (A j) I) (m' m : I) (p : J → I)
    (hp : ∑ j, p j = m') :
    totalι F K m' p hp ≫ totalD s F K m' m = ∑ i, if h : ∑ j, lowerDegree p i j = m then
      s (∑ j with j < i, p j) • F.map (partialDifferential K p i) ≫
        totalι F K m (lowerDegree p i) h else 0 :=
  Sigma.ι_comp_desc _ _

omit [LinearOrder J] [Preadditive B] [Sub I] [DecidableEq I] in
/-- Two maps to summands agree if they agree up to the identification of equal degrees. -/
private lemma map_totalι_congr (K : ∀ j, ChainComplex (A j) I) (m : I) (X : ∀ j, A j)
    (q q' : J → I) (e : q = q') (hq : ∑ j, q j = m) (hq' : ∑ j, q' j = m)
    (g : X ⟶ termFamily K q) (g' : X ⟶ termFamily K q')
    (h : ∀ k, g k ≫ ((K k).XIsoOfEq (congrFun e k)).hom = g' k) :
    F.map g ≫ totalι F K m q hq = F.map g' ≫ totalι F K m q' hq' := by
  subst e
  have : g = g' := by
    funext k
    simpa using h k
  rw [this]

variable {F s} (hF : IsMultiAdditive F) (hs₁ : s 1 = -1) (hs : ∀ a b, s (a + b) = s a * s b)

include hF hs₁ hs in
private lemma totalD_comp_totalD (K : ∀ j, ChainComplex (A j) I) (m : I) :
    totalD s F K (m + 1 + 1) (m + 1) ≫ totalD s F K (m + 1) m = 0 := by
  refine totalX_hom_ext fun p hp => ?_
  rw [comp_zero, totalι_totalD_assoc, Preadditive.sum_comp]
  -- The composite is a double sum with terms `a i j`.
  let a (i j : J) : F.obj (termFamily K p) ⟶ totalX F K m :=
    if h : ∑ k, lowerDegree p i k = m + 1 then
      if h' : ∑ k, lowerDegree (lowerDegree p i) j k = m then
        (s (∑ k with k < i, p k) * s (∑ k with k < j, lowerDegree p i k)) •
          F.map (partialDifferential K p i ≫ partialDifferential K (lowerDegree p i) j) ≫
            totalι F K m (lowerDegree (lowerDegree p i) j) h'
      else 0
    else 0
  have ha (i) : (if h : ∑ j, lowerDegree p i j = m + 1 then
      s (∑ j with j < i, p j) • F.map (partialDifferential K p i) ≫
        totalι F K (m + 1) (lowerDegree p i) h else 0) ≫ totalD s F K (m + 1) m = ∑ j, a i j := by
    by_cases h : ∑ j, lowerDegree p i j = m + 1
    · simp only [a, h, dite_true, Preadditive.zsmul_comp, Category.assoc, totalι_totalD,
        Preadditive.comp_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [Preadditive.comp_zsmul, mul_smul, F.map_comp_assoc]
      · simp
    · simp [a, h]
  rw [Finset.sum_congr rfl fun i _ => ha i]
  -- The terms `a i i` contain the square of a differential.
  have hii (i) : a i i = 0 := by
    dsimp only [a]
    split_ifs
    · rw [hF.map_eq_zero _ i, zero_comp, smul_zero]
      simp [partialDifferential]
    · rfl
    · rfl
  -- The terms `a i j` and `a j i` cancel.
  have hij (i j) (hlt : i < j) : a i j + a j i = 0 := by
    have hne : i ≠ j := hlt.ne
    have e₁ := sum_lowerDegree_eq_iff hp i
    have e₂ := sum_lowerDegree_eq_iff hp j
    dsimp only [a]
    by_cases h₁ : ∑ k, lowerDegree p i k = m + 1
    · have e₃ := sum_lowerDegree_eq_iff h₁ j
      rw [show lowerDegree p i j = p j from Function.update_of_ne hne.symm _ _] at e₃
      by_cases h₂ : ∑ k, lowerDegree p j k = m + 1
      · have h₃ := e₃.2 (e₂.1 h₂)
        have h₄ : ∑ k, lowerDegree (lowerDegree p j) i k = m := by
          rw [← lowerDegree_comm p hne]; exact h₃
        rw [dite_eq_left h₁, dite_eq_left h₂, dite_eq_left h₃, dite_eq_left h₄]
        have hsum : ∑ k with k < i, lowerDegree p j k = ∑ k with k < i, p k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne
            ((Finset.mem_filter.1 hk).2.trans hlt).ne _ _
        have hsum' : ∑ k with k < j, lowerDegree p i k + 1 = ∑ k with k < j, p k := by
          have hi : i ∈ Finset.univ.filter (· < j) := by simpa using hlt
          rw [Finset.sum_update_of_mem hi, Finset.sum_eq_add_sum_sdiff_singleton_of_mem hi p,
            add_right_comm, e₁.1 h₁]
        have hmaps := map_totalι_congr F K m _ _ _ (lowerDegree_comm p hne) h₃ h₄
          (partialDifferential K p i ≫ partialDifferential K (lowerDegree p i) j)
          (partialDifferential K p j ≫ partialDifferential K (lowerDegree p j) i) (by
            intro k
            by_cases hk : k = i
            · subst hk
              simp [partialDifferential, hne]
            · by_cases hk' : k = j
              · subst hk'
                simp [partialDifferential, hk]
              · simp [partialDifferential, hk, hk'])
        rw [hmaps, hsum, ← hsum', hs, hs₁, ← add_smul]
        refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
        ring
      · have h₃ : ¬ ∑ k, lowerDegree (lowerDegree p i) j k = m := fun h => h₂ (e₂.2 (e₃.1 h))
        rw [dite_eq_left h₁, dite_eq_right h₂, dite_eq_right h₃, add_zero]
    · rw [dite_eq_right h₁, zero_add]
      by_cases h₂ : ∑ k, lowerDegree p j k = m + 1
      · have e₃ := sum_lowerDegree_eq_iff h₂ i
        rw [show lowerDegree p j i = p i from Function.update_of_ne hne _ _] at e₃
        rw [dite_eq_left h₂, dite_eq_right fun h => h₁ (e₁.2 (e₃.1 h))]
      · rw [dite_eq_right h₂]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i, j⟩ -
    rcases lt_trichotomy i j with h | h | h
    · exact hij i j h
    · subst h; simp [hii]
    · rw [add_comm]; exact hij j i h
  · rintro ⟨i, j⟩ - hne h
    obtain rfl : j = i := congrArg Prod.fst h
    exact hne (hii j)

variable (F) in
/-- The action of a family of chain maps on the terms of the total complex. -/
private noncomputable def totalMap {K L : ∀ j, ChainComplex (A j) I} (f : K ⟶ L) (m : I) :
    totalX F K m ⟶ totalX F L m :=
  Sigma.desc fun p => F.map (fun j => (f j).f (p.1 j)) ≫ totalι F L m p.1 p.2

omit [LinearOrder J] [Preadditive B] [Sub I] [DecidableEq I] in
variable (F) in
@[reassoc]
private lemma totalι_totalMap {K L : ∀ j, ChainComplex (A j) I} (f : K ⟶ L) (m : I) (p : J → I)
    (hp : ∑ j, p j = m) :
    totalι F K m p hp ≫ totalMap F f m = F.map (fun j => (f j).f (p j)) ≫ totalι F L m p hp :=
  Sigma.ι_comp_desc _ _

variable (F s) in
private lemma totalMap_comp_totalD {K L : ∀ j, ChainComplex (A j) I} (f : K ⟶ L) (m' m : I) :
    totalMap F f m' ≫ totalD s F L m' m = totalD s F K m' m ≫ totalMap F f m := by
  refine totalX_hom_ext fun p hp => ?_
  rw [totalι_totalMap_assoc, totalι_totalD, totalι_totalD_assoc, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc, totalι_totalMap,
      ← F.map_comp_assoc, ← F.map_comp_assoc]
    congr 3
    funext k
    by_cases hk : k = i
    · subst hk; simp [partialDifferential]
    · simpa [partialDifferential, hk] using f_comp_XIsoOfEq_hom _ _
  · simp

/-- The total complex of a multi-additive functor. The function `s` gives the signs. It has to be
multiplicative with value `-1` on `1`. -/
noncomputable def total : (∀ j, ChainComplex (A j) I) ⥤ ChainComplex B I where
  obj K :=
    { X := totalX F K
      d := fun m' m => if m + 1 = m' then totalD s F K m' m else 0
      shape := fun m' m h => ite_eq_right h
      d_comp_d' := by
        rintro _ _ m rfl rfl
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact totalD_comp_totalD hF hs₁ hs K m }
  map f :=
    { f := totalMap F f
      comm' := by
        rintro _ m rfl
        dsimp only
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact totalMap_comp_totalD s F f _ m }
  map_id K := by
    refine HomologicalComplex.hom_ext _ _ fun m => totalX_hom_ext fun p hp => ?_
    refine (totalι_totalMap F (𝟙 K) m p hp).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact (congrArg (· ≫ totalι F K m p hp) (F.map_id (termFamily K p))).trans
      (Category.id_comp _)
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ fun m => totalX_hom_ext fun p hp => ?_
    refine (totalι_totalMap F (f ≫ g) m p hp).trans ?_
    refine Eq.trans ?_ (totalι_totalMap_assoc F f m p hp _).symm
    rw [totalι_totalMap, ← F.map_comp_assoc]
    rfl

/-- The decomposition of the total complex. -/
noncomputable def totalData : TotalComplexData s F (total hF hs₁ hs) where
  ι := totalι F
  isColimit _ _ := coproductIsCoproduct _
  ι_d K m p hp := by
    dsimp only [total]
    rw [ite_eq_left rfl]
    exact totalι_totalD s F K _ m p hp
  ι_map _ _ f m p hp := totalι_totalMap F f m p hp

/-- A functor has a decomposition as in `TotalComplexData` exactly when it is isomorphic to the
total complex functor. -/
theorem nonempty_totalComplexData_iff (T : (∀ j, ChainComplex (A j) I) ⥤ ChainComplex B I) :
    Nonempty (TotalComplexData s F T) ↔ Nonempty (T ≅ total hF hs₁ hs) :=
  ⟨fun ⟨t⟩ => ⟨t.iso (totalData hF hs₁ hs)⟩, fun ⟨e⟩ => ⟨(totalData hF hs₁ hs).ofIso e.symm⟩⟩

/-- The total complex functor of a multi-additive functor is multi-additive. -/
theorem isMultiAdditive_total : IsMultiAdditive (total hF hs₁ hs) :=
  (totalData hF hs₁ hs).isMultiAdditive hF

end Construction

end HigherAlgebra.MultiAdditive
