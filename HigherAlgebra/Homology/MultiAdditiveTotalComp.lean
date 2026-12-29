module

public import HigherAlgebra.Additive.MultiAdditiveComposition
public import HigherAlgebra.Homology.MultiAdditiveTotalLift
import HigherAlgebra.Order.LinearOrderSum

/-!
# The total complex of a composite of multi-additive functors

Let `α : J →o I` be an order-preserving map of finite linear orders. It divides the variables `j`
into groups. Let `F` be a multi-additive functor of variables `i`, and let `G i` be functors of the
variables `j` with `α j = i`. If functors `TF` and `TG i` extend `F` and `G i` to nonnegatively
graded chain complexes, then the composite of `TF` with the `TG i` extends the composite of `F` with
the `G i`.

The summand of a family of degrees `p` is found as follows. The degree of the group `i` is the sum
of the `p j` with `α j = i`. The inclusion is `F` applied to the inclusions of the summands for the
`G i`, followed by the inclusion of the summand for `F`. There is no sign, because the variables
before `j` are those in earlier groups and the earlier variables in the group of `j`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃ w w'

namespace HigherAlgebra.MultiAdditive

variable {I : Type w} [Fintype I] [LinearOrder I] {J : Type w'} [Fintype J] [LinearOrder J]
  (α : J →o I)

-- `lowerDegree` uses the decidable equality of the linear order, which is not definitionally equal
-- to `Subtype.instDecidableEq`. The change is local to this file.
attribute [-instance] Subtype.instDecidableEq

/-- The sum of the degrees in the group `i`. -/
abbrev groupDegree (p : J → ℕ) (i : I) : ℕ := ∑ j : {j // α j = i}, p j

/-- The degrees of the groups have the same sum as the degrees of the variables. -/
theorem sum_groupDegree (p : J → ℕ) : ∑ i, groupDegree α p i = ∑ j, p j :=
  Fintype.sum_fiberwise α p

omit [Fintype I] [Fintype J] in
private lemma lowerDegree_subtype (p : J → ℕ) {i : I} (j : {j // α j = i}) :
    lowerDegree (fun j' : {j // α j = i} => p j') j = fun j' => lowerDegree p j.1 j'.1 := by
  funext j'
  by_cases h : j' = j
  · subst h; simp
  · rw [lowerDegree, lowerDegree, Function.update_of_ne h,
      Function.update_of_ne fun h' => h (Subtype.ext h')]

omit [Fintype I] in
private lemma le_groupDegree (p : J → ℕ) {i : I} (j : {j // α j = i}) :
    p j ≤ groupDegree α p i :=
  Finset.single_le_sum (f := fun j' : {j // α j = i} => p j') (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)

omit [Fintype I] in
private lemma lowerDegree_groupDegree (p : J → ℕ) {i : I} (j : {j // α j = i}) (hj : p j ≠ 0) :
    lowerDegree (groupDegree α p) i = groupDegree α (lowerDegree p j.1) := by
  funext i'
  by_cases h : i' = i
  · subst h
    have h₁ : groupDegree α p i' = groupDegree α p i' - 1 + 1 := by
      have := le_groupDegree α p j
      omega
    have h₂ := (sum_lowerDegree_eq_iff (p := fun j' : {j // α j = i'} => p j') h₁ j).2 (by omega)
    rw [lowerDegree_subtype] at h₂
    exact (Function.update_self _ _ _).trans h₂.symm
  · rw [lowerDegree, Function.update_of_ne h]
    refine Finset.sum_congr rfl fun j' _ => (Function.update_of_ne (fun h' => h ?_) _ _).symm
    rw [← j'.2, h', j.2]

variable {A : J → Type u₁} [∀ j, Category.{v₁} (A j)] [∀ j, Preadditive (A j)]
  {B : I → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  {C : Type u₃} [Category.{v₃} C] [Preadditive C]
  {F : (∀ i, B i) ⥤ C} {G : ∀ i, (∀ j : {j // α j = i}, A j) ⥤ B i}
  {TF : (∀ i, ChainComplex (B i) ℕ) ⥤ ChainComplex C ℕ}
  {TG : ∀ i, (∀ j : {j // α j = i}, ChainComplex (A j) ℕ) ⥤ ChainComplex (B i) ℕ}

namespace TotalComplexData

variable (t : NatTotalComplexData F TF) (tG : ∀ i, NatTotalComplexData (G i) (TG i))
  (K : ∀ j, ChainComplex (A j) ℕ) {k : ℕ} (p : J → ℕ)

/-- The family of the complexes for the groups. -/
private abbrev groupComplex (TG : ∀ i, (∀ j : {j // α j = i}, ChainComplex (A j) ℕ) ⥤
    ChainComplex (B i) ℕ) : ∀ i, ChainComplex (B i) ℕ :=
  fun i => (TG i).obj fun j => K j

/-- The family of the values of the `G i`. -/
private abbrev groupValue (G : ∀ i, (∀ j : {j // α j = i}, A j) ⥤ B i) : ∀ i, B i :=
  fun i => (G i).obj fun j => (K j).X (p j)

/-- The inclusions of the summands for the groups. -/
private def groupι (q : I → ℕ) (hq : groupDegree α p = q) :
    groupValue α K p G ⟶ termFamily (groupComplex α K TG) q :=
  fun i => (tG i).ι (fun j => K j) (q i) (fun j => p j) (congrFun hq i)

/-- The projections to the summands for the groups. -/
private noncomputable def groupπ (q : I → ℕ) (hq : groupDegree α p = q) :
    termFamily (groupComplex α K TG) q ⟶ groupValue α K p G :=
  fun i => (tG i).π (fun j => K j) (q i) (fun j => p j) (congrFun hq i)

/-- The inclusion of a summand for the composite. -/
private def compι (hp : ∑ j, p j = k) :
    (groupedComp α F G).obj (termFamily K p) ⟶ ((groupedComp α TF TG).obj K).X k :=
  F.map (groupι α tG K p _ rfl) ≫
    t.ι (groupComplex α K TG) k (groupDegree α p) ((sum_groupDegree α p).trans hp)

private lemma compι_eq (hp : ∑ j, p j = k) (q : I → ℕ) (e : groupDegree α p = q)
    (hq : ∑ i, q i = k) :
    compι α t tG K p hp = F.map (groupι α tG K p q e) ≫ t.ι (groupComplex α K TG) k q hq := by
  subst e
  rfl

/-- The projection to a summand for the composite. -/
private noncomputable def compπ (hp : ∑ j, p j = k) :
    ((groupedComp α TF TG).obj K).X k ⟶ (groupedComp α F G).obj (termFamily K p) :=
  t.π (groupComplex α K TG) k (groupDegree α p) ((sum_groupDegree α p).trans hp) ≫
    F.map (groupπ α tG K p _ rfl)

private lemma compι_compπ (hp : ∑ j, p j = k) :
    compι α t tG K p hp ≫ compπ α t tG K p hp = 𝟙 _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (t.ι_π_assoc _ _ _ _ _)).trans ?_)
  refine (F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map (funext fun i => ?_)) (F.map_id _))
  exact (tG i).ι_π _ _ _ _

variable (hF : IsMultiAdditive F)

include hF in
private lemma compι_compπ_of_ne (hp : ∑ j, p j = k) (p' : J → ℕ) (hp' : ∑ j, p' j = k)
    (hne : p' ≠ p) : compι α t tG K p' hp' ≫ compπ α t tG K p hp = 0 := by
  by_cases e : groupDegree α p' = groupDegree α p
  · rw [compι_eq α t tG K p' hp' _ e ((sum_groupDegree α p).trans hp)]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (t.ι_π_assoc _ _ _ _ _)).trans ?_)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    refine (F.map_comp _ _).symm.trans (hF.map_eq_zero _ (α j) ?_)
    exact (tG (α j)).ι_π_of_ne _ _ _ _ fun h => hj (congrFun h ⟨j, rfl⟩)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((t.ι_π_of_ne_assoc _ _ _ _ e _).trans zero_comp)).trans comp_zero)

include hF in
variable {K} in
private lemma comp_hom_ext {Z : C} {f g : ((groupedComp α TF TG).obj K).X k ⟶ Z}
    (h : ∀ p hp, compι α t tG K p hp ≫ f = compι α t tG K p hp ≫ g) : f = g := by
  refine t.hom_ext fun q hq => ?_
  refine hF.hom_ext_of_id_eq_sum (X := termFamily (groupComplex α K TG) q)
    (fun i => Finset.univ.piAntidiag (q i)) _
    (fun i => ((tG i).lift_π_eq_id.symm.trans ((tG i).lift_eq_sum _))) fun P hP => ?_
  have hP (i) : ∑ j, P i j = q i := (Finset.mem_piAntidiag.1 (hP i)).1
  obtain ⟨p, rfl⟩ : ∃ p : J → ℕ, P = fun i j => p j.1 := by
    refine ⟨fun j => P (α j) ⟨j, rfl⟩, ?_⟩
    funext i ⟨j, hj⟩
    subst hj
    rfl
  have e : groupDegree α p = q := funext hP
  have hp : ∑ j, p j = k := by rw [← sum_groupDegree α, e, hq]
  have h₁ : F.map (X := termFamily (groupComplex α K TG) q)
      (Y := termFamily (groupComplex α K TG) q)
      (fun i => if hr : ∑ j : {j // α j = i}, p j = q i then
        (tG i).π (fun j => K j) (q i) (fun j => p j) hr ≫
          (tG i).ι (fun j => K j) (q i) (fun j => p j) hr else 0) =
      F.map (groupπ α tG K p q e) ≫ F.map (groupι α tG K p q e) := by
    refine Eq.trans (congrArg F.map (funext fun i => ?_)) (F.map_comp _ _)
    exact dite_eq_left (hP i)
  have h₂ (f : ((groupedComp α TF TG).obj K).X k ⟶ Z) :
      (F.map (groupπ α tG K p q e) ≫ F.map (groupι α tG K p q e)) ≫
        t.ι (groupComplex α K TG) k q hq ≫ f =
      F.map (groupπ α tG K p q e) ≫ compι α t tG K p hp ≫ f := by
    rw [compι_eq α t tG K p hp q e hq]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ _) h₁).trans ((h₂ f).trans (Eq.trans ?_
    ((congrArg (· ≫ _) h₁).trans (h₂ g)).symm))
  exact congrArg (_ ≫ ·) (h p hp)

/-- The inclusions of the summands form a coproduct. -/
private noncomputable def compIsColimit (k : ℕ) :
    IsColimit (Cofan.mk (((groupedComp α TF TG).obj K).X k)
      fun p : {p : J → ℕ // ∑ j, p j = k} => compι α t tG K p.1 p.2) :=
  have hfac (Z : C)
      (s : ∀ p : J → ℕ, ∑ j, p j = k → ((groupedComp α F G).obj (termFamily K p) ⟶ Z))
      (p : J → ℕ) (hp : ∑ j, p j = k) : compι α t tG K p hp ≫
        (∑ p' ∈ Finset.univ.piAntidiag k,
          if hp' : ∑ j, p' j = k then compπ α t tG K p' hp' ≫ s p' hp' else 0) = s p hp := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single p]
    · rw [dite_eq_left hp, ← Category.assoc, compι_compπ, Category.id_comp]
    · intro p' hp' hne
      rw [dite_eq_left (Finset.mem_piAntidiag.1 hp').1, ← Category.assoc,
        compι_compπ_of_ne α t tG K p' hF _ p hp hne.symm, zero_comp]
    · exact fun h => absurd (by simpa using hp) h
  Cofan.IsColimit.mk _ (fun s => ∑ p' ∈ Finset.univ.piAntidiag k,
      if hp' : ∑ j, p' j = k then compπ α t tG K p' hp' ≫ s.inj ⟨p', hp'⟩ else 0)
    (fun s p => hfac s.pt (fun p hp => s.inj ⟨p, hp⟩) p.1 p.2)
    fun s _ hf => comp_hom_ext α t tG hF fun p hp =>
      (hf ⟨p, hp⟩).trans (hfac s.pt (fun p hp => s.inj ⟨p, hp⟩) p hp).symm

include hF in
/-- The part of the differential that belongs to the group `i`. -/
private lemma compι_d_group (hp : ∑ j, p j = k + 1) (i : I) :
    F.map (groupι α tG K p _ rfl) ≫
      (if h : ∑ i', lowerDegree (groupDegree α p) i i' = k then
        (-1 : ℤ) ^ (∑ i' with i' < i, groupDegree α p i') •
          F.map (partialDifferential (groupComplex α K TG) (groupDegree α p) i) ≫
            t.ι (groupComplex α K TG) k (lowerDegree (groupDegree α p) i) h else 0) =
    ∑ j : {j // α j = i}, if h : ∑ j', lowerDegree p j.1 j' = k then
      (-1 : ℤ) ^ (∑ j' with j' < j.1, p j') •
        (groupedComp α F G).map (partialDifferential K p j.1) ≫
          compι α t tG K (lowerDegree p j.1) h else 0 := by
  have hq : ∑ i, groupDegree α p i = k + 1 := (sum_groupDegree α p).trans hp
  have hc := sum_lowerDegree_eq_iff hq i
  have hc' (j) := sum_lowerDegree_eq_iff hp j
  by_cases h₀ : groupDegree α p i = 0
  · rw [dite_eq_right (by rw [hc]; omega), comp_zero]
    refine (Finset.sum_eq_zero fun j _ => dite_eq_right ?_).symm
    rw [hc' j.1]
    have := le_groupDegree α p j
    omega
  have h₁ : ∑ i', lowerDegree (groupDegree α p) i i' = k := hc.2 (by omega)
  rw [dite_eq_left h₁]
  let b : ℕ := lowerDegree (groupDegree α p) i i
  have hb : groupDegree α p i = b + 1 := by
    simp only [b, Function.update_self]
    omega
  let f : groupValue α K p G ⟶
      termFamily (groupComplex α K TG) (lowerDegree (groupDegree α p) i) :=
    groupι α tG K p _ rfl ≫ partialDifferential (groupComplex α K TG) (groupDegree α p) i
  -- The terms of the differential of the complex for the group `i`.
  let x (j : {j // α j = i}) : groupValue α K p G i ⟶
      termFamily (groupComplex α K TG) (lowerDegree (groupDegree α p) i) i :=
    show groupValue α K p G i ⟶ ((TG i).obj fun j => K j).X b from
    if h : ∑ j', lowerDegree (fun j' : {j // α j = i} => p j') j j' = b then
      (G i).map (partialDifferential (fun j : {j // α j = i} => K j) (fun j => p j) j) ≫
        (tG i).ι (fun j => K j) b (lowerDegree (fun j' : {j // α j = i} => p j') j) h else 0
  have hf : f = Function.update f i
      (∑ j : {j // α j = i}, (-1 : ℤ) ^ (∑ j' with j' < j, p j') • x j) := by
    refine (Function.update_eq_self i f).symm.trans (congrArg (Function.update f i) ?_)
    have h (a : ℕ) (ha : a = b + 1) (hp : ∑ j : {j // α j = i}, p j = a) :
        (tG i).ι (fun j => K j) a (fun j => p j) hp ≫ ((TG i).obj fun j => K j).d a b =
          ∑ j : {j // α j = i}, (-1 : ℤ) ^ (∑ j' with j' < j, p j') • x j := by
      subst ha
      refine ((tG i).ι_d _ _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
      dsimp only [x]
      split_ifs
      · rfl
      · exact (smul_zero _).symm
    exact (congrArg (_ ≫ ·) (dite_eq_left rfl)).trans (h _ hb rfl)
  have h₂ : F.map (groupι α tG K p _ rfl) ≫
      F.map (partialDifferential (groupComplex α K TG) (groupDegree α p) i) =
      ∑ j : {j // α j = i}, (-1 : ℤ) ^ (∑ j' with j' < j, p j') •
        F.map (Function.update f i (x j)) :=
    (F.map_comp _ _).symm.trans ((congrArg F.map hf).trans
      (hF.map_update_sum_zsmul f i Finset.univ _ x))
  rw [Preadditive.comp_zsmul, ← Category.assoc, h₂, Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, smul_smul, ← pow_add, LinearOrderSum.sum_lt_fiber_add α p i j]
  have hgroup := sum_lowerDegree_eq_iff (p := fun j' : {j // α j = i} => p j') hb j
  by_cases hj : p j = 0
  · have hx : x j = 0 := dite_eq_right (by rw [hgroup]; omega)
    rw [dite_eq_right (by rw [hc' j.1]; omega), hx,
      hF.map_eq_zero (Function.update f i 0) i (Function.update_self i _ f), zero_comp, smul_zero]
    rfl
  have h₃ : ∑ j', lowerDegree p j.1 j' = k := (hc' j.1).2 (by omega)
  have h₄ : ∑ j', lowerDegree (fun j' : {j // α j = i} => p j') j j' = b := hgroup.2 (by omega)
  rw [dite_eq_left h₃]
  refine congrArg _ (Eq.trans ?_ ((congrArg (· ≫ t.ι (groupComplex α K TG) k
    (groupDegree α (lowerDegree p j.1)) ((sum_groupDegree α _).trans h₃)) (F.map_comp
      (X := groupValue α K p G) (Y := groupValue α K (lowerDegree p j.1) G)
      (fun i' => (G i').map fun j' => partialDifferential K p j.1 j')
      (groupι α tG K (lowerDegree p j.1) _ rfl))).trans (Category.assoc _ _ _)))
  have h₅ := t.map_comp_ι_congr (groupComplex α K TG) (lowerDegree_groupDegree α p j hj) rfl h₁
    ((sum_groupDegree α _).trans h₃) (Function.update f i (x j))
    ((fun i' => (G i').map fun j' => partialDifferential K p j.1 j') ≫
      groupι α tG K (lowerDegree p j.1) _ rfl) fun i' => ?_
  · rwa [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id] at h₅
  by_cases hi : i' = i
  · subst hi
    refine (congrArg (· ≫ _) ((Function.update_self i' (x j) f).trans (dite_eq_left h₄))).trans
      ((Category.assoc _ _ _).trans ?_)
    refine (tG i').map_comp_ι_congr (fun j => K j) (lowerDegree_subtype α p j)
      (congrFun (lowerDegree_groupDegree α p j hj) i') h₄ rfl _ _ fun j' => ?_
    by_cases h : j' = j
    · subst h
      simp [partialDifferential]
    · have h' : j'.1 ≠ j.1 := fun h' => h (Subtype.ext h')
      simp [partialDifferential, h, h']
  · rw [Function.update_of_ne hi]
    have h₆ (j' : {j // α j = i'}) : j'.1 ≠ j.1 := fun h' => hi (by rw [← j'.2, h', j.2])
    have h₇ : groupDegree α p i' = groupDegree α (lowerDegree p j.1) i' :=
      (Function.update_of_ne hi _ _).symm.trans
        (congrFun (lowerDegree_groupDegree α p j hj) i')
    have h₈ := (tG i').map_comp_ι_congr (fun j => K j)
      (q := fun j' => p j') (q' := fun j' => lowerDegree p j.1 j')
      (funext fun j' => (Function.update_of_ne (h₆ j') _ _).symm) h₇ rfl rfl (𝟙 _)
      (fun j' => partialDifferential K p j.1 j') fun j' => by simp [partialDifferential, h₆ j']
    refine Eq.trans ?_ h₈
    rw [(G i').map_id, Category.id_comp]
    refine (Category.assoc _ _ _).trans (congrArg ((tG i').ι (fun j => K j) (groupDegree α p i')
      (fun j => p j) rfl ≫ ·) ?_)
    refine (congrArg (· ≫ _) (dite_eq_right hi)).trans ?_
    exact HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom _ _ _

/-- The composite of extensions of functors to chain complexes is an extension of the composite
functor. -/
noncomputable def groupedComp : NatTotalComplexData (MultiAdditive.groupedComp α F G)
    (MultiAdditive.groupedComp α TF TG) where
  ι K _ p hp := compι α t tG K p hp
  isColimit K k := compIsColimit α t tG K hF k
  ι_d K k p hp := by
    refine (Category.assoc _ _ _).trans ((congrArg (F.map _ ≫ ·)
      (t.ι_d _ k (groupDegree α p) ((sum_groupDegree α p).trans hp))).trans ?_)
    refine (Preadditive.comp_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (Fintype.sum_fiberwise α _))
    exact compι_d_group α t tG K p hF hp i
  ι_map K L f k p hp := by
    have h := t.ι_map _ _ ((Functor.pi' fun i => Functor.pi' (fun j : {j // α j = i} =>
      Pi.eval (fun j => ChainComplex (A j) ℕ) j) ⋙ TG i).map f) k (groupDegree α p)
        ((sum_groupDegree α p).trans hp)
    refine (Category.assoc _ _ _).trans ((congrArg (F.map _ ≫ ·) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ t.ι (groupComplex α L TG) k (groupDegree α p) _) ?_
    refine (F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map (funext fun i => ?_))
      (F.map_comp _ _))
    exact (tG i).ι_map (fun j => K j) (fun j => L j) (fun j => f j) _ _ rfl

/-- The inclusions of the summands for a composite functor. -/
theorem groupedComp_ι (hp : ∑ j, p j = k) :
    (groupedComp α t tG hF).ι K k p hp =
      F.map (X := fun i => (G i).obj fun j => (K j).X (p j))
          (Y := termFamily (fun i => (TG i).obj fun j => K j) (groupDegree α p))
          (fun i => (tG i).ι (fun j => K j) (groupDegree α p i) (fun j => p j) rfl) ≫
        t.ι (fun i => (TG i).obj fun j => K j) k (groupDegree α p)
          ((sum_groupDegree α p).trans hp) := by
  rfl

/-- The projections to the summands for a composite functor. -/
theorem groupedComp_π (hp : ∑ j, p j = k) :
    (groupedComp α t tG hF).π K k p hp =
      t.π (fun i => (TG i).obj fun j => K j) k (groupDegree α p)
          ((sum_groupDegree α p).trans hp) ≫
        F.map (X := termFamily (fun i => (TG i).obj fun j => K j) (groupDegree α p))
          (Y := fun i => (G i).obj fun j => (K j).X (p j))
          fun i => (tG i).π (fun j => K j) (groupDegree α p i) (fun j => p j) rfl := by
  refine comp_hom_ext α t tG hF fun p' hp' => ?_
  by_cases h : p' = p
  · subst h
    exact ((groupedComp α t tG hF).ι_π K k p' hp').trans (compι_compπ α t tG K p' hp').symm
  · exact ((groupedComp α t tG hF).ι_π_of_ne K k hp hp' h).trans
      (compι_compπ_of_ne α t tG K p hF hp p' hp' h).symm

end TotalComplexData

end HigherAlgebra.MultiAdditive
