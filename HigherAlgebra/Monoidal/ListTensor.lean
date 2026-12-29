module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Ordered tensor products in a symmetric monoidal category

For a family of objects `X i` and a list `l` of indices, `listTensor X l` is the tensor product of
the `X i` in the order of `l`. If two lists without repetitions are permutations of each other,
there is a canonical isomorphism `permute` between their tensor products.

The main result is `exists_permute`: for a list `l₀` without repetitions, the tensor products of all
permutations of `l₀` map to the tensor product of `l₀` so that every exchange of two neighbours
commutes with these maps. The proof is by induction on `l₀ = a :: t`. It moves `a` to the front and
uses the maps for `t`. The two cases that need the axioms of a symmetric monoidal category are an
exchange with `a`, which uses that the braiding is its own inverse, and an exchange of two entries
that `a` passes, which uses the Yang-Baxter relation.

`permute_induction` proves equalities for all permutations from the case of one exchange.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u

namespace HigherAlgebra

namespace ListTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The exchange `P ⊗ (Q ⊗ R) ⟶ Q ⊗ (P ⊗ R)`. -/
def exchange (P Q R : C) : P ⊗ (Q ⊗ R) ⟶ Q ⊗ (P ⊗ R) :=
  (α_ _ _ _).inv ≫ (β_ P Q).hom ▷ R ≫ (α_ _ _ _).hom

/-- The exchange is natural. -/
@[reassoc]
lemma exchange_naturality {P P' Q Q' R R' : C} (f : P ⟶ P') (g : Q ⟶ Q') (h : R ⟶ R') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ exchange P' Q' R' = exchange P Q R ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  simp only [exchange, Category.assoc, associator_inv_naturality_assoc]
  congr 1
  rw [← associator_naturality, tensorHom_def (f ⊗ₘ g) h, tensorHom_def (g ⊗ₘ f) h, Category.assoc,
    Category.assoc, ← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality,
    comp_whiskerRight_assoc, whisker_exchange_assoc]

/-- The exchange is its own inverse. -/
@[reassoc]
lemma exchange_exchange (P Q R : C) : exchange P Q R ≫ exchange Q P R = 𝟙 _ := by
  simp [exchange, ← comp_whiskerRight_assoc]

instance (P Q R : C) : IsIso (exchange P Q R) := by unfold exchange; infer_instance

/-- The Yang-Baxter relation. -/
@[reassoc]
lemma exchange_yang_baxter (P Q A R : C) :
    P ◁ exchange Q A R ≫ exchange P A (Q ⊗ R) ≫ A ◁ exchange P Q R =
      exchange P Q (A ⊗ R) ≫ Q ◁ exchange P A R ≫ exchange Q A (P ⊗ R) := by
  simp only [exchange]
  calc
    _ = 𝟙 _ ⊗≫ (P ◁ (β_ Q A).hom ⊗≫ (β_ P A).hom ▷ Q ⊗≫ A ◁ (β_ P Q).hom) ▷ R ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ P Q).hom ▷ A ⊗≫ Q ◁ (β_ P A).hom ⊗≫ (β_ Q A).hom ▷ P) ▷ R ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.yang_baxter']; monoidal
    _ = _ := by monoidal

/-- The exchange of a tensor product `P ⊗ Q` with `A` is done in two steps. -/
@[reassoc]
lemma exchange_tensor_left (P Q A R : C) :
    P ◁ exchange Q A R ≫ exchange P A (Q ⊗ R) ≫ A ◁ (α_ P Q R).inv = (α_ P Q (A ⊗ R)).inv ≫ exchange
      (P ⊗ Q) A R := by
  simp only [exchange, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The exchange with the unit object is given by unitors. -/
lemma exchange_tensorUnit (Q R : C) : exchange (𝟙_ C) Q R = (λ_ _).hom ≫ Q ◁ (λ_ _).inv := by
  simp only [exchange, braiding_tensorUnit_left]
  monoidal

/-! ### Lists -/

variable {I : Type w} (X : I → C)

/-- The tensor product of the objects `X i` in the order of a list. It ends with the unit object. -/
@[reducible]
def listTensor : List I → C
  | [] => 𝟙_ C
  | i :: l => X i ⊗ listTensor l

/-- `l'` is `l` with `a` inserted. -/
inductive Insertion (a : I) : List I → List I → Type w
  | head (l) : Insertion a l (a :: l)
  | tail (b) {l l'} : Insertion a l l' → Insertion a (b :: l) (b :: l')

/-- `l'` is `l` with two neighbours exchanged. -/
inductive AdjSwap : List I → List I → Type w
  | head (x y r) : AdjSwap (x :: y :: r) (y :: x :: r)
  | tail (b) {l l'} : AdjSwap l l' → AdjSwap (b :: l) (b :: l')

/-- Move an entry to the front. -/
def moveFront {a : I} : ∀ {l l' : List I}, Insertion a l l' →
    (listTensor X l' ⟶ X a ⊗ listTensor X l)
  | _, _, .head _ => 𝟙 _
  | _, _, .tail b i => X b ◁ moveFront i ≫ exchange _ _ _

/-- The exchange of two neighbours. -/
def swap : ∀ {l l' : List I}, AdjSwap l l' → (listTensor X l ⟶ listTensor X l')
  | _, _, .head _ _ _ => exchange _ _ _
  | _, _, .tail b s => X b ◁ swap s

/-- Moving an entry to the front is an isomorphism. -/
instance isIso_moveFront {a : I} : ∀ {l l' : List I} (i : Insertion a l l'), IsIso (moveFront X i)
  | _, _, .head _ => by unfold moveFront; infer_instance
  | _, _, .tail b i => by have := isIso_moveFront i; unfold moveFront; infer_instance

/-- The exchange of two neighbours is an isomorphism. -/
instance isIso_swap : ∀ {l l' : List I} (s : AdjSwap l l'), IsIso (swap X s)
  | _, _, .head _ _ _ => by unfold swap; infer_instance
  | _, _, .tail b i => by have := isIso_swap i; unfold swap; infer_instance

/-- Inserting `a` gives a permutation of `a :: l`. -/
lemma Insertion.perm {a : I} {l l' : List I} (i : Insertion a l l') : l'.Perm (a :: l) := by
  induction i with
  | head l => rfl
  | tail b i ih => exact (ih.cons b).trans (List.Perm.swap _ _ _)

/-- Exchanging two neighbours gives a permutation. -/
lemma AdjSwap.perm {l l' : List I} (s : AdjSwap l l') : l.Perm l' := by
  induction s with
  | head x y r => exact List.Perm.swap _ _ _
  | tail b i ih => exact ih.cons b

/-- A list that contains `a` is a list with `a` inserted. -/
lemma exists_insertion {a : I} : ∀ {l : List I}, a ∈ l → ∃ m, Nonempty (Insertion a m l)
  | b :: l, h => by
    by_cases hb : a = b
    · subst hb; exact ⟨l, ⟨.head l⟩⟩
    · obtain ⟨m, ⟨i⟩⟩ := exists_insertion ((List.mem_cons.1 h).resolve_left hb)
      exact ⟨b :: m, ⟨.tail b i⟩⟩

/-- An entry of a list without repetitions is inserted in one way. -/
lemma insertion_unique {a : I} {m l : List I} (i : Insertion a m l) (hl : l.Nodup) :
    ∀ {m'} (i' : Insertion a m' l), (⟨m, i⟩ : Σ m, Insertion a m l) = ⟨m', i'⟩ := by
  induction i with
  | head l =>
    intro m' i'
    cases i' with
    | head => rfl
    | tail _ i' => exact absurd (i'.perm.mem_iff.2 List.mem_cons_self) (List.nodup_cons.1 hl).1
  | tail b i ih =>
    intro m' i'
    cases i' with
    | head => exact absurd (i.perm.mem_iff.2 List.mem_cons_self) (List.nodup_cons.1 hl).1
    | tail _ i' =>
      have := ih (List.nodup_cons.1 hl).2 i'
      cases this
      rfl

/-- The exchange of `x` and `y` after the list `p`. -/
def swapAfter (p : List I) (x y : I) (r : List I) :
    listTensor X (p ++ x :: y :: r) ⟶ listTensor X (p ++ y :: x :: r) :=
  List.rec ((α_ _ _ _).inv ≫ (β_ (X x) (X y)).hom ▷ listTensor X r ≫ (α_ _ _ _).hom)
    (fun i _ f ↦ X i ◁ f) p

/-- The exchange of `x` and `y` after the list `p`, as an element of `AdjSwap`. -/
def AdjSwap.after (x y : I) (r : List I) :
    ∀ p : List I, AdjSwap (p ++ x :: y :: r) (p ++ y :: x :: r)
  | [] => .head x y r
  | b :: p => .tail b (after x y r p)

/-- `swapAfter` is the exchange for `AdjSwap.after`. -/
lemma swap_after (x y : I) (r p : List I) :
    swap X (AdjSwap.after x y r p) = swapAfter X p x y r := by
  induction p with
  | nil => rfl
  | cons b p ih => exact congrArg (X b ◁ ·) ih

/-- Every exchange of two neighbours has the form `AdjSwap.after`. -/
lemma AdjSwap.exists_eq_after {l l' : List I} (s : AdjSwap l l') :
    ∃ p x y r, ∃ (_ : l = p ++ x :: y :: r) (_ : l' = p ++ y :: x :: r),
      HEq s (AdjSwap.after x y r p) := by
  induction s with
  | head x y r => exact ⟨[], x, y, r, rfl, rfl, HEq.rfl⟩
  | tail b s ih =>
    obtain ⟨p, x, y, r, rfl, rfl, h⟩ := ih
    obtain rfl := eq_of_heq h
    exact ⟨b :: p, x, y, r, rfl, rfl, HEq.rfl⟩

/-- `Step X l l' g` says that `g` is an identity or an exchange of two neighbours. -/
inductive Step : ∀ (l l' : List I), (listTensor X l ⟶ listTensor X l') → Prop
  | refl (l) : Step l l (𝟙 _)
  | swap {l l'} (s : AdjSwap l l') : Step l l' (swap X s)

/-- An identity or an exchange stays one if an entry is added at the front. -/
lemma Step.cons (b : I) {l l' : List I} {g : listTensor X l ⟶ listTensor X l'} (h : Step X l l' g) :
    Step X (b :: l) (b :: l') (X b ◁ g) := by
  cases h with
  | refl => rw [MonoidalCategory.whiskerLeft_id]; exact .refl _
  | swap s => exact .swap (.tail b s)

/-- Moving an entry to the front commutes with an exchange of two neighbours. The exchange becomes
an identity if it involves the entry. -/
lemma exists_step_moveFront {a : I} {l l' : List I} (s : AdjSwap l l') : ∀ {m}
    (i : Insertion a m l),
    ∃ (m' : List I) (i' : Insertion a m' l') (g : listTensor X m ⟶ listTensor X m'), Step X m m' g ∧
      moveFront X i ≫ X a ◁ g = swap X s ≫ moveFront X i' := by
  induction s with
  | head x y r =>
    intro m i
    cases i with
    | head =>
      refine ⟨_, .tail y (.head r), 𝟙 _, .refl _, ?_⟩
      simp only [moveFront, swap, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id]
      exact (exchange_exchange (X a) (X y) (listTensor X r)).symm
    | tail _ i =>
      cases i with
      | head =>
        refine ⟨_, .head _, 𝟙 _, .refl _, ?_⟩
        simp only [moveFront, swap, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.comp_id]
      | tail _ i =>
        refine ⟨_, .tail y (.tail x i), _, .swap (.head x y _), ?_⟩
        simp only [moveFront, swap, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        have h := exchange_naturality (𝟙 (X x)) (𝟙 (X y)) (moveFront X i)
        simp only [id_tensorHom] at h
        rw [← reassoc_of% h, exchange_yang_baxter]
  | tail b s ih =>
    intro m i
    cases i with
    | head =>
      refine ⟨_, .head _, _, .swap s, ?_⟩
      simp only [moveFront, swap]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | tail _ i =>
      obtain ⟨m', i', g, hg, e⟩ := ih i
      refine ⟨_, .tail b i', _, hg.cons X b, ?_⟩
      simp only [moveFront, swap, Category.assoc]
      have h := exchange_naturality (𝟙 (X b)) (𝟙 (X a)) g
      simp only [id_tensorHom] at h
      rw [← h, ← MonoidalCategory.whiskerLeft_comp_assoc, e,
        MonoidalCategory.whiskerLeft_comp_assoc]

/-- Coherence for permutations. The tensor products of the permutations of a list `l₀` without
repetitions have isomorphisms to the tensor product of `l₀` that commute with every exchange of two
neighbours, and the one for `l₀` itself is the identity. -/
theorem exists_permute (l₀ : List I) (h₀ : l₀.Nodup) :
    ∃ N : ∀ l, l.Perm l₀ → (listTensor X l ⟶ listTensor X l₀), (∀ h, N l₀ h = 𝟙 _) ∧
      (∀ l h, IsIso (N l h)) ∧
      ∀ l l' h h' (s : AdjSwap l l'), N l h = swap X s ≫ N l' h' := by
  induction l₀ with
  | nil =>
    refine ⟨fun l h ↦ eqToHom (by rw [h.eq_nil]), fun h ↦ rfl, fun l h ↦ inferInstance, ?_⟩
    intro l l' h h' s
    cases h.eq_nil
    cases s
  | cons a t ih =>
    obtain ⟨N, h1, h2, h3⟩ := ih (List.nodup_cons.1 h₀).2
    have ins (l : List I) (h : l.Perm (a :: t)) : ∃ m, ∃ _ : Insertion a m l, m.Perm t := by
      obtain ⟨m, ⟨i⟩⟩ := exists_insertion (h.mem_iff.2 (List.mem_cons_self (a := a)))
      exact ⟨m, i, List.Perm.cons_inv (i.perm.symm.trans h)⟩
    choose m i hm using ins
    let M (l) (h : l.Perm (a :: t)) : listTensor X l ⟶ listTensor X (a :: t) :=
      moveFront X (i l h) ≫ X a ◁ N _ (hm l h)
    have key (l) (h : l.Perm (a :: t)) {m'} (i' : Insertion a m' l) (hm' : m'.Perm t) :
        M l h = moveFront X i' ≫ X a ◁ N _ hm' := by
      have aux : ∀ (p q : Σ m, Insertion a m l), p = q → ∀ (hp : p.1.Perm t) (hq : q.1.Perm t),
          moveFront X p.2 ≫ X a ◁ N _ hp = moveFront X q.2 ≫ X a ◁ N _ hq := by
        rintro p _ rfl _ _; rfl
      exact aux ⟨_, i l h⟩ ⟨_, i'⟩ (insertion_unique (i l h) (h.nodup_iff.2 h₀) i') _ _
    refine ⟨M, fun h ↦ ?_, fun l h ↦ ?_, fun l l' h h' s ↦ ?_⟩
    · rw [key _ h (.head t) (List.Perm.refl _), h1, MonoidalCategory.whiskerLeft_id]
      exact Category.comp_id _
    · have := h2 _ (hm l h)
      exact inferInstanceAs (IsIso (moveFront X (i l h) ≫ X a ◁ N _ (hm l h)))
    · obtain ⟨m', i', g, hg, e⟩ := exists_step_moveFront X s (i l h)
      have hm' : m'.Perm t := by
        cases hg with
        | refl => exact hm l h
        | swap s => exact s.perm.symm.trans (hm l h)
      rw [key l' h' i' hm', ← reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp]
      change moveFront X (i l h) ≫ X a ◁ N _ (hm l h) = _
      congr 2
      cases hg with
      | refl => rw [Category.id_comp]
      | swap s => exact h3 _ _ _ _ s

/-- The canonical map between the tensor products along two orders of the same entries. -/
noncomputable def permute (l l₀ : List I) (h : l.Perm l₀) (h₀ : l₀.Nodup) :
    listTensor X l ⟶ listTensor X l₀ :=
  (exists_permute X l₀ h₀).choose l h

/-- The canonical map from a tensor product to itself is the identity. -/
lemma permute_self (l : List I) (h) (h₀) : permute X l l h h₀ = 𝟙 _ :=
  (exists_permute X l h₀).choose_spec.1 h

instance (l l₀ : List I) (h : l.Perm l₀) (h₀ : l₀.Nodup) : IsIso (permute X l l₀ h h₀) :=
  (exists_permute X l₀ h₀).choose_spec.2.1 l h

/-- The canonical maps commute with every exchange of two neighbours. -/
lemma permute_swap {l l' l₀ : List I} (h) (h') (h₀) (s : AdjSwap l l') :
    permute X l l₀ h h₀ = swap X s ≫ permute X l' l₀ h' h₀ :=
  (exists_permute X l₀ h₀).choose_spec.2.2 l l' h h' s

/-- Permutations are generated by exchanges of neighbours. -/
lemma reflTransGen_adjSwap {l l₀ : List I} (h : l.Perm l₀) :
    Relation.ReflTransGen (fun l l' : List I ↦ Nonempty (AdjSwap l l')) l l₀ := by
  induction h with
  | nil => exact .refl
  | cons b _ ih => exact ih.lift (b :: ·) fun _ _ ⟨s⟩ ↦ ⟨.tail b s⟩
  | swap x y r => exact .single ⟨.head _ _ _⟩
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A family of maps that is compatible with exchanges is compatible with `permute`. -/
theorem permute_induction {D : Type*} [Category* D] (Φ : C ⥤ D) {Z : D} {l₀ : List I}
    (h₀ : l₀.Nodup)
    (F : ∀ l, l.Perm l₀ → (Φ.obj (listTensor X l) ⟶ Z))
    (hF : ∀ l l' h h' (s : AdjSwap l l'), F l h = Φ.map (swap X s) ≫ F l' h') (l : List I)
    (h : l.Perm l₀) : F l h = Φ.map (permute X l l₀ h h₀) ≫ F l₀ (List.Perm.refl _) := by
  induction reflTransGen_adjSwap h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [permute_self, Φ.map_id, Category.id_comp]
  | head h' h'' ih =>
    obtain ⟨s⟩ := h'
    have hp := s.perm.symm.trans h
    rw [hF _ _ h hp s, ih hp, permute_swap X h hp h₀ s, Φ.map_comp, Category.assoc]

/-- The canonical maps compose. -/
@[reassoc]
lemma permute_trans {l l₀ l₁ : List I} (h : l.Perm l₀) (h₀ : l₀.Nodup) (h' : l₀.Perm l₁)
    (h₁ : l₁.Nodup) : permute X l l₀ h h₀ ≫ permute X l₀ l₁ h' h₁ =
      permute X l l₁ (h.trans h') h₁ :=
  (permute_induction X (𝟭 C) h₀ (fun l hl ↦ permute X l l₁ (hl.trans h') h₁)
    (fun _ _ _ _ s ↦ permute_swap X _ _ _ s) l h).symm

/-- The canonical map for lists with the same first entry. -/
lemma permute_cons (b : I) {l l₀ : List I} (h : l.Perm l₀) (h₀ : (b :: l₀).Nodup) :
    permute X (b :: l) (b :: l₀) (h.cons b) h₀ =
      X b ◁ permute X l l₀ h (List.nodup_cons.1 h₀).2 := by
  have := permute_induction X (tensorLeft (X b)) (List.nodup_cons.1 h₀).2
    (fun l hl ↦ permute X (b :: l) (b :: l₀) (hl.cons b) h₀)
    (fun _ _ _ _ s ↦ permute_swap X _ _ _ (.tail b s)) l h
  rw [this, permute_self]
  exact Category.comp_id _

end ListTensor

end HigherAlgebra
