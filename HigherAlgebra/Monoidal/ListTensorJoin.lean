module

public import HigherAlgebra.Monoidal.ListTensor
public import Mathlib.Data.List.Basic

/-!
# Concatenation of ordered tensor products

The tensor product along `l ++ r` is the tensor product of those along `l` and `r`, by the
isomorphism `split`. For a list `m` of indices `j` with a block `l j` each, `join` combines maps out
of the tensor products of the blocks to a map out of the tensor product along `m.flatMap l`.

The file proves that `split` and `join` are compatible with the canonical maps `permute`, with
renaming the indices, and with each other. In particular, `permute_blocks` says that two blocks are
exchanged by the braiding, and `join_flatMap` says that `join` is associative.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v u

namespace HigherAlgebra

namespace ListTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {I : Type w}
  (X : I → C)

/-! ### Concatenation -/

/-- The map from the tensor product along `l ++ r` to the tensor product of those along `l` and
`r`. -/
def split : ∀ l r : List I, listTensor X (l ++ r) ⟶ listTensor X l ⊗ listTensor X r
  | [], _ => (λ_ _).inv
  | a :: l, r => X a ◁ split l r ≫ (α_ _ _ _).inv

/-- `split` is an isomorphism. -/
instance isIso_split : ∀ l r : List I, IsIso (split X l r)
  | [], _ => by unfold split; infer_instance
  | a :: l, r => by have := isIso_split l r; unfold split; infer_instance

/-- An exchange of two neighbours in the left part of a concatenation. -/
def AdjSwap.right (r : List I) : ∀ {l l' : List I}, AdjSwap l l' → AdjSwap (l ++ r) (l' ++ r)
  | _, _, .head x y l => .head x y (l ++ r)
  | _, _, .tail b s => .tail b (s.right r)

/-- An exchange of two neighbours in the right part of a concatenation. -/
def AdjSwap.left {r r' : List I} (s : AdjSwap r r') : ∀ l : List I, AdjSwap (l ++ r) (l ++ r')
  | [] => s
  | b :: l => .tail b (s.left l)

/-- `split` is compatible with an exchange in the left part. -/
lemma swap_append_right (r : List I) {l l' : List I} (s : AdjSwap l l') :
    swap X (s.right r) ≫ split X l' r = split X l r ≫ swap X s ▷ listTensor X r := by
  induction s with
  | head x y l =>
    simp only [AdjSwap.right, swap, split]
    have h := exchange_naturality (𝟙 (X x)) (𝟙 (X y)) (split X l r)
    simp only [id_tensorHom] at h
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← reassoc_of% h]
    simp only [exchange]
    monoidal
  | tail b s ih =>
    simp only [AdjSwap.right, swap, split, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    monoidal

/-- `split` is compatible with an exchange in the right part. -/
lemma swap_append_left {r r' : List I} (s : AdjSwap r r') (l : List I) :
    swap X (s.left l) ≫ split X l r' = split X l r ≫ listTensor X l ◁ swap X s := by
  induction l with
  | nil => simp only [AdjSwap.left, split]; monoidal
  | cons b l ih =>
    simp only [AdjSwap.left, swap, split, Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    monoidal

/-- `split` is compatible with permutations of both parts. -/
@[reassoc]
lemma permute_append {l l₀ r r₀ : List I} (hl : l.Perm l₀) (hr : r.Perm r₀)
    (h₀ : (l₀ ++ r₀).Nodup) :
    permute X (l ++ r) (l₀ ++ r₀) (hl.append hr) h₀ ≫ split X l₀ r₀ = split X l r ≫
      (permute X l l₀ hl (List.nodup_append.1 h₀).1 ⊗ₘ permute X r r₀ hr
        (List.nodup_append.1 h₀).2.1) := by
  have hl₀ := (List.nodup_append.1 h₀).1
  have hr₀ := (List.nodup_append.1 h₀).2.1
  have e1 := permute_induction X (tensorRight (listTensor X r)) hl₀
    (fun l hl ↦ inv (split X l r) ≫ permute X (l ++ r) (l₀ ++ r₀) (hl.append hr) h₀ ≫ split X l₀ r₀)
    (fun l l' h h' s ↦ by
      rw [IsIso.inv_comp_eq, permute_swap X _ (h'.append hr) h₀ (s.right r)]
      have := swap_append_right X r s
      change _ = split X l r ≫ swap X s ▷ listTensor X r ≫ _
      rw [← reassoc_of% this, IsIso.hom_inv_id_assoc, Category.assoc]) l hl
  have e2 := permute_induction X (tensorLeft (listTensor X l₀)) hr₀
    (fun r hr ↦ inv (split X l₀ r) ≫ permute X (l₀ ++ r) (l₀ ++ r₀) (hr.append_left l₀) h₀ ≫
      split X l₀ r₀)
    (fun r r' h h' s ↦ by
      rw [IsIso.inv_comp_eq, permute_swap X _ (h'.append_left l₀) h₀ (s.left l₀)]
      have := swap_append_left X s l₀
      change _ = split X l₀ r ≫ listTensor X l₀ ◁ swap X s ≫ _
      rw [← reassoc_of% this, IsIso.hom_inv_id_assoc, Category.assoc]) r hr
  rw [IsIso.inv_comp_eq] at e1
  rw [e1]
  congr 1
  erw [e2]
  rw [permute_self, Category.id_comp, IsIso.inv_hom_id]
  erw [Category.comp_id]
  exact (tensorHom_def _ _).symm

/-- The insertion of `a` between `l` and `r`. -/
def Insertion.mid (a : I) (r : List I) : ∀ l : List I, Insertion a (l ++ r) (l ++ a :: r)
  | [] => .head r
  | b :: l => .tail b (Insertion.mid a r l)

/-- The recursion for moving a middle entry to the front. -/
lemma moveFront_middle_cons (a b : I) (r l : List I) : moveFront X (Insertion.mid a r (b :: l)) =
    X b ◁ moveFront X (Insertion.mid a r l) ≫ exchange (X b) (X a) (listTensor X (l ++ r)) := rfl

omit [SymmetricCategory C] in
/-- The recursion for `split`. -/
lemma split_cons (b : I) (l r : List I) :
    split X (b :: l) r = X b ◁ split X l r ≫ (α_ _ _ _).inv := rfl

/-- Moving an entry past the list `l` is the exchange with the tensor product along `l`. -/
@[reassoc]
lemma moveFront_middle (a : I) (r l : List I) :
    moveFront X (Insertion.mid a r l) ≫ X a ◁ split X l r =
      split X l (a :: r) ≫ exchange _ _ _ := by
  induction l with
  | nil =>
    simp only [Insertion.mid, moveFront, split, exchange_tensorUnit]
    exact (Category.id_comp _).trans (Iso.inv_hom_id_assoc _ _).symm
  | cons b l ih =>
    rw [moveFront_middle_cons, split_cons, split_cons]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    have h := exchange_naturality (𝟙 (X b)) (𝟙 (X a)) (split X l r)
    simp only [id_tensorHom] at h
    rw [← reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_comp_assoc, exchange_tensor_left]

/-- Moving an entry to the front is a canonical map. -/
lemma permute_moveFront {a : I} {l l' : List I} (i : Insertion a l l') (h) (h₀) :
    permute X l' (a :: l) h h₀ = moveFront X i := by
  induction i with
  | head l => rw [permute_self]; rfl
  | tail b i ih =>
    rename_i l l'
    have hn : (a :: b :: l).Nodup := h₀
    have h1 : (b :: a :: l).Nodup := (List.Perm.swap b a l).nodup_iff.1 hn
    rw [← permute_trans X (i.perm.cons b : (b :: l').Perm (b :: a :: l)) h1
      (List.Perm.swap _ _ _) h₀,
      permute_cons X b i.perm h1, ih,
      permute_swap X _ (List.Perm.refl _) _ (.head b a l), permute_self]
    exact congrArg (X b ◁ moveFront X i ≫ ·) (Category.comp_id _)

/-- The canonical map that exchanges two blocks is the braiding of their tensor products. -/
lemma permute_blocks (l m r : List I) (h) (h₀ : (m ++ (l ++ r)).Nodup) :
    permute X (l ++ (m ++ r)) (m ++ (l ++ r)) h h₀ ≫ split X m (l ++ r) ≫
      listTensor X m ◁ split X l r =
      split X l (m ++ r) ≫ listTensor X l ◁ split X m r ≫ exchange _ _ _ := by
  induction l with
  | nil =>
    have e : permute X ([] ++ (m ++ r)) (m ++ ([] ++ r)) h h₀ = 𝟙 _ := permute_self X (m ++ r) h h₀
    rw [e, exchange_tensorUnit]
    simp only [split]
    refine (Category.id_comp _).trans ?_
    simp
  | cons a l ih =>
    have h1 : (m ++ (l ++ r)).Nodup :=
      (List.nodup_cons.1 ((List.perm_middle (l₁ := m) (l₂ := l ++ r)).nodup_iff.1 h₀)).2
    have hp : (l ++ (m ++ r)).Perm (m ++ (l ++ r)) := List.perm_append_comm_assoc _ _ _
    have h2 : (a :: (m ++ (l ++ r))).Nodup := List.perm_middle.nodup_iff.1 h₀
    have e1 : permute X (a :: (l ++ (m ++ r))) (a :: (m ++ (l ++ r))) (hp.cons a) h2 ≫
        permute X (a :: (m ++ (l ++ r))) (m ++ a :: (l ++ r)) List.perm_middle.symm h₀ =
        permute X ((a :: l) ++ (m ++ r)) (m ++ ((a :: l) ++ r)) h h₀ := permute_trans X _ _ _ _
    have e2 : moveFront X (Insertion.mid a (l ++ r) m) ≫
        permute X (a :: (m ++ (l ++ r))) (m ++ a :: (l ++ r)) List.perm_middle.symm h₀ = 𝟙 _ := by
      rw [← permute_moveFront X (Insertion.mid a (l ++ r) m) List.perm_middle h2, permute_trans,
        permute_self]
    have e3 : permute X (a :: (m ++ (l ++ r))) (m ++ a :: (l ++ r)) List.perm_middle.symm h₀ ≫
        split X m (a :: (l ++ r)) = X a ◁ split X m (l ++ r) ≫ exchange _ _ _ := by
      rw [← cancel_epi (moveFront X (Insertion.mid a (l ++ r) m)), reassoc_of% e2,
        moveFront_middle_assoc, exchange_exchange]
      exact (Category.comp_id _).symm
    have h := exchange_naturality (𝟙 (X a)) (𝟙 (listTensor X m)) (split X l r)
    simp only [id_tensorHom] at h
    have ih' := ih hp h1
    rw [← e1, permute_cons X a hp h2]
    change (X a ◁ _ ≫ _) ≫ split X m (a :: (l ++ r)) ≫ listTensor X m ◁ split X (a :: l) r = _
    rw [Category.assoc, reassoc_of% e3, split_cons, MonoidalCategory.whiskerLeft_comp,
      ← reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ih']
    change _ = split X (a :: l) (m ++ r) ≫ _
    rw [split_cons]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [exchange_tensor_left]
    simp only [associator_inv_naturality_right_assoc]

/-- `split` is associative. -/
lemma split_assoc (a b c : List I) (h) (h₀ : (a ++ (b ++ c)).Nodup) :
    permute X ((a ++ b) ++ c) (a ++ (b ++ c)) h h₀ ≫ split X a (b ++ c) ≫
      listTensor X a ◁ split X b c =
      split X (a ++ b) c ≫ split X a b ▷ listTensor X c ≫ (α_ _ _ _).hom := by
  induction a with
  | nil =>
    have e : permute X (([] ++ b) ++ c) ([] ++ (b ++ c)) h h₀ = 𝟙 _ := permute_self X (b ++ c) h h₀
    rw [e]
    simp only [split]
    refine (Category.id_comp _).trans ?_
    simp
  | cons x a ih =>
    have hp : ((a ++ b) ++ c).Perm (a ++ (b ++ c)) := by rw [List.append_assoc]
    have h1 : (a ++ (b ++ c)).Nodup := (List.nodup_cons.1 h₀).2
    have e1 : permute X (((x :: a) ++ b) ++ c) ((x :: a) ++ (b ++ c)) h h₀ =
      X x ◁ permute X ((a ++ b) ++ c) (a ++ (b ++ c)) hp h1 := permute_cons X x hp h₀
    rw [e1, split_cons, Category.assoc, ← associator_inv_naturality_right,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, ih hp h1]
    change _ = split X (x :: (a ++ b)) c ≫ _
    rw [split_cons, split_cons]
    monoidal

/-! ### Joining blocks -/

section Join

variable {J : Type w} {Y : J → C} {l : J → List I} (φ : ∀ j, listTensor X (l j) ⟶ Y j)

/-- The tensor product of the maps `φ j` for `j` in `m`, as a map out of the tensor
product along all blocks. -/
def join : ∀ m : List J, listTensor X (m.flatMap l) ⟶ listTensor Y m
  | [] => 𝟙 _
  | j :: m => split X (l j) (m.flatMap l) ≫ (φ j ⊗ₘ join m)

omit [SymmetricCategory C] in
/-- The recursion for `join`. -/
lemma join_cons (j : J) (m : List J) :
    join X φ (j :: m) = split X (l j) (m.flatMap l) ≫ (φ j ⊗ₘ join X φ m) := rfl

/-- `join` is compatible with permutations inside the blocks. -/
lemma permute_join_left {l' : J → List I} (φ' : ∀ j, listTensor X (l' j) ⟶ Y j)
    (hl : ∀ j, (l j).Perm (l' j))
    (hn : ∀ j, (l' j).Nodup) (hφ : ∀ j, φ j = permute X (l j) (l' j) (hl j) (hn j) ≫ φ' j)
    (m : List J) (h) (h₀) :
    permute X (m.flatMap l) (m.flatMap l') h h₀ ≫ join X φ' m = join X φ m := by
  induction m with
  | nil =>
    rw [show permute X (List.flatMap l []) (List.flatMap l' []) h h₀ = 𝟙 _ from
      permute_self X [] h h₀]
    exact Category.id_comp _
  | cons j m ih =>
    have hp : (m.flatMap l).Perm (m.flatMap l') := List.Perm.flatMap_left m fun j _ ↦ hl j
    have h1 : (l' j ++ m.flatMap l').Nodup := h₀
    have := permute_append_assoc X (hl j) hp h1 (φ' j ⊗ₘ join X φ' m)
    rw [join_cons, join_cons]
    refine this.trans ?_
    rw [tensorHom_comp_tensorHom, ih hp, hφ]

/-- `join` is compatible with an exchange of two blocks. -/
lemma join_swap {m m' : List J} (s : AdjSwap m m') (h) (h₀) :
    join X φ m ≫ swap Y s = permute X (m.flatMap l) (m'.flatMap l) h h₀ ≫ join X φ m' := by
  induction s with
  | head x y r =>
    have hb := permute_blocks X (l x) (l y) (r.flatMap l) h h₀
    have hn := exchange_naturality (φ x) (φ y) (join X φ r)
    simp only [join_cons, swap, Category.assoc]
    have e (j k) : (φ j ⊗ₘ split X (l k) (r.flatMap l) ≫ (φ k ⊗ₘ join X φ r)) =
        listTensor X (l j) ◁ split X (l k) (r.flatMap l) ≫ (φ j ⊗ₘ (φ k ⊗ₘ join X φ r)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    erw [e, e]
    rw [Category.assoc, hn]
    have := congrArg (· ≫ (φ y ⊗ₘ (φ x ⊗ₘ join X φ r))) hb
    simp only [Category.assoc] at this
    exact this.symm
  | tail b s ih =>
    rename_i m m'
    have hp : (m.flatMap l).Perm (m'.flatMap l) := s.perm.flatMap_right l
    have h1 : (l b ++ m'.flatMap l).Nodup := h₀
    have := permute_append_assoc X (List.Perm.refl (l b)) hp h1 (φ b ⊗ₘ join X φ m')
    rw [join_cons, join_cons]
    refine Eq.trans ?_ this.symm
    rw [tensorHom_comp_tensorHom, ← ih hp, permute_self, Category.id_comp, Category.assoc]
    simp only [swap]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- `join` is compatible with permutations of the blocks. -/
lemma permute_join_right {m m' : List J} (hm : m.Perm m') (hn : m'.Nodup) (h) (h₀) :
    permute X (m.flatMap l) (m'.flatMap l) h h₀ ≫ join X φ m' =
      join X φ m ≫ permute Y m m' hm hn := by
  induction reflTransGen_adjSwap hm using Relation.ReflTransGen.head_induction_on with
  | refl => rw [permute_self, permute_self, Category.id_comp, Category.comp_id]
  | head h' h'' ih =>
    obtain ⟨s⟩ := h'
    have hm' := s.perm.symm.trans hm
    have hp := hm'.flatMap_right l
    rw [permute_swap Y hm hm' hn s, ← Category.assoc, join_swap X φ s (s.perm.flatMap_right l)
      (hp.nodup_iff.2 h₀), Category.assoc, ← ih hm' hp, permute_trans_assoc]

/-- `join` is compatible with `split`. -/
lemma join_append (a b : List J) (h) (h₀) :
    join X φ (a ++ b) ≫ split Y a b = permute X ((a ++ b).flatMap l)
      (a.flatMap l ++ b.flatMap l) h h₀ ≫
      split X _ _ ≫ (join X φ a ⊗ₘ join X φ b) := by
  induction a with
  | nil =>
    refine Eq.trans ?_ (congrArg (· ≫ _) (permute_self X (b.flatMap l) h h₀).symm)
    refine Eq.trans ?_ (Category.id_comp _).symm
    simp only [split, join]
    exact (leftUnitor_inv_naturality _).trans (by rw [id_tensorHom]; rfl)
  | cons j a ih =>
    have h0' : (l j ++ (a.flatMap l ++ b.flatMap l)).Nodup := by
      have := h₀
      rwa [List.flatMap_cons, List.append_assoc] at this
    have hp : ((a ++ b).flatMap l).Perm (a.flatMap l ++ b.flatMap l) := by rw [List.flatMap_append]
    have h1 := (List.nodup_append.1 h0').2.1
    have h2 : (l j ++ (a.flatMap l ++ b.flatMap l)).Perm ((l j ++ a.flatMap l) ++ b.flatMap l) := by
      rw [List.append_assoc]
    have e1 := permute_append X (List.Perm.refl (l j)) hp h0'
    have e2 := split_assoc X (l j) (a.flatMap l) (b.flatMap l) h2.symm h0'
    have e3 : permute X (l j ++ (a ++ b).flatMap l) (l j ++ (a.flatMap l ++ b.flatMap l))
        (hp.append_left _) h0' ≫ permute X _ ((l j ++ a.flatMap l) ++ b.flatMap l) h2 h₀ =
        permute X (((j :: a) ++ b).flatMap l) ((j :: a).flatMap l ++ b.flatMap l) h h₀ :=
      permute_trans X _ _ _ _
    have e4 : permute X _ ((l j ++ a.flatMap l) ++ b.flatMap l) h2 h₀ ≫
        split X (l j ++ a.flatMap l) (b.flatMap l) ≫ split X (l j) (a.flatMap l) ▷ _ =
        split X (l j) (a.flatMap l ++ b.flatMap l) ≫ listTensor X (l j) ◁ split X _ _ ≫
          (α_ _ _ _).inv := by
      rw [← cancel_mono (α_ _ _ _).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← e2, permute_trans_assoc, permute_self, Category.id_comp]
    have e5 : (join X φ (j :: a) ⊗ₘ join X φ b) = split X (l j) (a.flatMap l) ▷ _ ≫
        ((φ j ⊗ₘ join X φ a) ⊗ₘ join X φ b) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, join_cons]
    rw [e5, ← e3, Category.assoc]
    change (split X (l j) ((a ++ b).flatMap l) ≫ (φ j ⊗ₘ join X φ (a ++ b))) ≫
      (Y j ◁ split Y a b ≫ (α_ _ _ _).inv) = _
    change _ = _ ≫ permute X _ ((l j ++ a.flatMap l) ++ b.flatMap l) h2 h₀ ≫
        split X (l j ++ a.flatMap l) (b.flatMap l) ≫ split X (l j) (a.flatMap l) ▷ _ ≫ _
    rw [reassoc_of% e4, reassoc_of% e1, permute_self, Category.assoc, ← associator_inv_naturality]
    simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
    rw [ih hp h1]

/-- Joining blocks with one entry each is the canonical map. -/
lemma join_singletons (m : List I) (h) (h₀) :
    join X (l := fun j ↦ [j]) (Y := X) (fun j ↦ (ρ_ (X j)).hom) m = permute X _ m h h₀ := by
  induction m with
  | nil => exact (permute_self X [] h h₀).symm
  | cons j m ih =>
    have hp : (m.flatMap fun j ↦ [j]).Perm m := by simp
    rw [join_cons, ih hp (List.nodup_cons.1 h₀).2]
    refine Eq.trans ?_ (permute_cons X j hp h₀).symm
    simp only [split]
    simp [tensorHom_def]

/-- Joining is associative. -/
lemma join_flatMap {K : Type w} {Z : K → C} {n : K → List J} (ψ : ∀ k, listTensor Y (n k) ⟶ Z k)
    (m : List K)
    (h) (h₀) :
    join X (l := fun k ↦ (n k).flatMap l) (fun k ↦ join X φ (n k) ≫ ψ k) m =
      permute X _ ((m.flatMap n).flatMap l) h h₀ ≫ join X φ (m.flatMap n) ≫ join Y ψ m := by
  induction m with
  | nil =>
    refine Eq.trans ?_ (congrArg (· ≫ _) (permute_self X [] h h₀).symm)
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  | cons k m ih =>
    have e1 : (m.flatMap fun k ↦ (n k).flatMap l) = (m.flatMap n).flatMap l :=
      (List.flatMap_assoc ..).symm
    have hp : (m.flatMap fun k ↦ (n k).flatMap l).Perm ((m.flatMap n).flatMap l) := by rw [e1]
    have e2 : ((n k ++ m.flatMap n).flatMap l) = (n k).flatMap l ++ (m.flatMap n).flatMap l :=
      List.flatMap_append
    have h1 : ((n k).flatMap l ++ (m.flatMap n).flatMap l).Nodup := e2 ▸ h₀
    have h2 : ((n k ++ m.flatMap n).flatMap l).Perm
      ((n k).flatMap l ++ (m.flatMap n).flatMap l) := by rw [e2]
    have h3 : ((n k).flatMap l ++ m.flatMap fun k ↦ (n k).flatMap l).Perm
      ((n k ++ m.flatMap n).flatMap l) := h
    have a1 := join_append X φ (n k) (m.flatMap n) h2 h1
    have a2 := permute_append X (List.Perm.refl ((n k).flatMap l)) hp h1
    change split X ((n k).flatMap l) (m.flatMap fun k ↦ (n k).flatMap l) ≫ _ =
      permute X ((n k).flatMap l ++ m.flatMap fun k ↦ (n k).flatMap l)
        ((n k ++ m.flatMap n).flatMap l)
        h3 h₀ ≫ join X φ (n k ++ m.flatMap n) ≫ split Y (n k) (m.flatMap n) ≫ _
    rw [reassoc_of% a1, permute_trans_assoc, reassoc_of% a2, permute_self,
      ih hp (List.nodup_append.1 h1).2.1]
    simp only [tensorHom_comp_tensorHom, Category.id_comp]

end Join

section Rename

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {I A : Type w}

/-- The tensor product along `l.map g` is the tensor product along `l` of the renamed family. -/
lemma listTensor_map {X : I → C} {W : A → C} {g : A → I} (h : ∀ a, W a = X (g a)) (l : List A) :
    listTensor X (l.map g) = listTensor W l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change X (g a) ⊗ listTensor X (l.map g) = W a ⊗ listTensor W l
    rw [h, ih]

/-- The identification of the tensor product along `l.map g` with the tensor product along `l`. -/
def rename {X : I → C} {W : A → C} {g : A → I} (h : ∀ a, W a = X (g a)) (l : List A) :
    listTensor X (l.map g) ⟶ listTensor W l := eqToHom (listTensor_map h l)

instance {X : I → C} {W : A → C} {g : A → I} (h : ∀ a, W a = X (g a)) (l : List A) :
    IsIso (rename h l) := by unfold rename; infer_instance

/-- The identification of two tensor products is the tensor product of the identifications. -/
lemma eqToHom_tensor {P P' Q Q' : C} (h : P = P') (h' : Q = Q') (e : P ⊗ Q = P' ⊗ Q') :
    eqToHom e = eqToHom h ⊗ₘ eqToHom h' := by subst h h'; simp

/-- The recursion for `rename`. -/
lemma rename_cons {X : I → C} {W : A → C} {g : A → I} (h : ∀ a, W a = X (g a)) (a : A)
    (l : List A) :
    rename h (a :: l) = eqToHom (h a).symm ⊗ₘ rename h l :=
  eqToHom_tensor (h a).symm (listTensor_map h l) _

/-- `split` is compatible with equalities of both parts. -/
@[reassoc]
lemma split_eqToHom {X : I → C} {a a' b b' : List I} (ha : a = a') (hb : b = b') (h) :
    eqToHom h ≫ split X a' b' =
      split X a b ≫ (eqToHom (congrArg (listTensor X) ha) ⊗ₘ eqToHom
        (congrArg (listTensor X) hb)) := by
  subst ha hb; simp

/-- `split` is compatible with renaming. -/
@[reassoc]
lemma split_rename {X : I → C} {g : A → I} (l r : List A) (h) :
    eqToHom h ≫ split (fun a ↦ X (g a)) l r = split X (l.map g) (r.map g) ≫
      (rename (X := X) (fun _ ↦ rfl) l ⊗ₘ rename (X := X) (fun _ ↦ rfl) r) := by
  induction l with
  | nil =>
    refine (leftUnitor_inv_naturality (rename (X := X) (g := g) (fun _ ↦ rfl) r)).trans ?_
    rw [← id_tensorHom]
    rfl
  | cons a l ih =>
    have h1 : listTensor X ((l ++ r).map g) = listTensor (fun a ↦ X (g a)) (l ++ r)  :=
      listTensor_map (X := X) (g := g) (fun _ ↦ rfl) _
    have h2 : listTensor X (l.map g ++ r.map g) = listTensor (fun a ↦ X (g a)) (l ++ r) := by
      rw [← h1, List.map_append]
    have e1 : eqToHom h = X (g a) ◁ eqToHom h2 :=
      (eqToHom_tensor (C := C) rfl h2 _).trans (by simp)
    have e2 := ih h2
    rw [e1, rename_cons]
    change _ ≫ (X (g a) ◁ split (fun a ↦ X (g a)) l r ≫ _) = (X (g a) ◁ split X _ _ ≫ _) ≫ _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, e2]
    simp only [eqToHom_refl, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← associator_inv_naturality, id_tensorHom]

/-- Joining after renaming. -/
lemma join_rename {F H J : Type w} {W : I → C} {X : J → C} (p : J → List I)
    (φ : ∀ j, listTensor W (p j) ⟶ X j)
    (u : F → J) (v : H → I) (q : F → List H) (hq : ∀ a, (q a).map v = p (u a))
    (φ' : ∀ a, listTensor (fun b ↦ W (v b)) (q a) ⟶ X (u a))
    (hφ : ∀ a, rename (X := W) (fun _ ↦ rfl) (q a) ≫ φ' a =
      eqToHom (congrArg (listTensor W) (hq a)) ≫ φ (u a)) (n : List F) (h) :
    rename (X := W) (fun _ ↦ rfl) (n.flatMap q) ≫ join (fun b ↦ W (v b))
      (Y := fun a ↦ X (u a)) φ' n =
      eqToHom h ≫ join W φ (n.map u) ≫ rename (X := X) (fun _ ↦ rfl) n := by
  induction n with
  | nil =>
    change 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)
    simp
  | cons a n ih =>
    have h1 : (n.flatMap q).map v = (n.map u).flatMap p := by
      rw [List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun a _ ↦ hq a
    have h2 : listTensor W ((n.flatMap q).map v) = listTensor W ((n.map u).flatMap p) :=
      congrArg _ h1
    have h3 : listTensor W ((q a).map v ++ (n.flatMap q).map v) = listTensor (fun b ↦ W (v b))
      (q a ++ n.flatMap q) := by
      rw [← List.map_append]; exact listTensor_map (X := W) (g := v) (fun _ ↦ rfl) _
    have h4 : (((a :: n).flatMap q).map v) = (q a).map v ++ (n.flatMap q).map v :=
      List.map_append
    have e1 : rename (X := W) (fun _ ↦ rfl) ((a :: n).flatMap q) =
        eqToHom (congrArg (listTensor W) h4) ≫ eqToHom h3 := by simp [rename]
    have e2 : eqToHom h = eqToHom (congrArg (listTensor W) h4) ≫
        eqToHom (congrArg (listTensor W) (congrArg₂ (· ++ ·) (hq a) h1)) := by simp
    rw [e1, e2, Category.assoc, Category.assoc]
    congr 1
    refine (split_rename_assoc (X := W) (q a) (n.flatMap q) h3 (φ' a ⊗ₘ join _ φ' n)).trans ?_
    rw [tensorHom_comp_tensorHom, ih h2, hφ]
    change _ = eqToHom _ ≫ (split W (p (u a)) ((n.map u).flatMap p) ≫
      (φ (u a) ⊗ₘ join W φ (n.map u))) ≫ _
    rw [rename_cons, Category.assoc, split_eqToHom_assoc (hq a) h1]
    simp only [tensorHom_comp_tensorHom, eqToHom_refl, Category.comp_id]

variable [SymmetricCategory C]

/-- The canonical map between equal lists is the identification. -/
lemma permute_eq_eqToHom (X : I → C) {l l' : List I} (h : l = l') (hp) (hn) :
    permute X l l' hp hn = eqToHom (congrArg (listTensor X) h) := by
  subst h; exact permute_self _ _ _ _

/-- Renaming is compatible with permutations. -/
@[reassoc]
lemma permute_rename (X : I → C) (g : A → I) {l l' : List A} (hp : l.Perm l') (hn : l'.Nodup) (hp')
    (hn') :
    permute X (l.map g) (l'.map g) hp' hn' ≫ rename (X := X) (fun _ ↦ rfl) l' =
      rename (X := X) (fun _ ↦ rfl) l ≫ permute (fun a ↦ X (g a)) l l' hp hn := by
  have := join_rename (W := X) (X := fun a ↦ X (g a)) (H := A) (F := A) (I := I) (J := A)
    (fun a ↦ [g a]) (fun a ↦ (ρ_ (X (g a))).hom) id g (fun a ↦ [a]) (fun _ ↦ rfl)
    (fun a ↦ (ρ_ (X (g a))).hom) (fun a ↦ rfl)
  induction reflTransGen_adjSwap hp using Relation.ReflTransGen.head_induction_on with
  | refl => rw [permute_self, permute_self, Category.id_comp, Category.comp_id]
  | head h h' ih =>
    obtain ⟨s⟩ := h
    rename_i a c
    have hc := s.perm.symm.trans hp
    have key : ∀ {l l' : List A} (s : AdjSwap l l'), ∃ s' : AdjSwap (l.map g) (l'.map g),
        swap X s' ≫ rename (X := X) (fun _ ↦ rfl) l' =
          rename (X := X) (fun _ ↦ rfl) l ≫ swap (fun a ↦ X (g a)) s := by
      intro l l' s
      induction s with
      | head x y r =>
        refine ⟨.head _ _ _, ?_⟩
        rw [rename_cons, rename_cons, rename_cons, rename_cons]
        simp only [eqToHom_refl, swap]
        exact (exchange_naturality _ _ _).symm
      | tail b s ih =>
        obtain ⟨s', h⟩ := ih
        refine ⟨.tail _ s', ?_⟩
        rw [rename_cons, rename_cons]
        simp only [eqToHom_refl, swap, id_tensorHom]
        rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
    obtain ⟨s', hs⟩ := key s
    have hc' : (c.map g).Perm (l'.map g) := hc.map g
    rw [permute_swap X hp' hc' hn' s', Category.assoc, ih hc hc', reassoc_of% hs,
      permute_swap _ hp hc hn s]

end Rename

/-! ### Joining one or two blocks -/

section Blocks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {I J : Type w} (X : I → C)

/-- Splitting off an empty list at the end is the inverse unitor. -/
lemma split_nil (m : List I) (h : listTensor X (m ++ []) = listTensor X m) :
    split X m [] ≫ (ρ_ (listTensor X m)).hom = eqToHom h := by
  induction m with
  | nil =>
    change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    monoidal
  | cons a m ih =>
    have h' : listTensor X (m ++ []) = listTensor X m := by rw [List.append_nil]
    have e1 : eqToHom h = X a ◁ eqToHom h' := (eqToHom_tensor (C := C) rfl h' _).trans (by simp)
    rw [e1, ← ih h', split_cons]
    monoidal

variable {Y : J → C} {l : J → List I} (φ : ∀ j, listTensor X (l j) ⟶ Y j)

/-- Joining one block. -/
lemma join_singleton (j : J) (h) :
    join X φ [j] = eqToHom h ≫ φ j ≫ (ρ_ (Y j)).inv := by
  rw [← split_nil X (l j) h, join_cons]
  change split X (l j) [] ≫ (φ j ⊗ₘ 𝟙 (𝟙_ C)) = _
  rw [tensorHom_id, Category.assoc, ← rightUnitor_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Joining one block that contains everything. -/
lemma join_punit (m : List I) {Z : C} (f : listTensor X m ⟶ Z) (h) :
    join X (Y := fun _ : PUnit.{w + 1} ↦ Z)
      (fun _ ↦ rename (X := X) (g := fun a ↦ a) (fun _ ↦ rfl) m
      ≫ f) [PUnit.unit] ≫ (ρ_ Z).hom = eqToHom h ≫ f := by
  have h' : listTensor X (m.map fun a ↦ a) = listTensor X m := by rw [List.map_id']
  rw [join_singleton X (Y := fun _ : PUnit.{w + 1} ↦ Z) _ PUnit.unit (h.trans h'.symm)]
  simp [rename]

/-- Joining two blocks. -/
lemma join_pair (j k : J) (h : listTensor X ([j, k].flatMap l) = listTensor X (l j ++ l k)) :
    join X φ [j, k] =
      eqToHom h ≫ split X (l j) (l k) ≫ (φ j ⊗ₘ φ k) ≫ Y j ◁ (ρ_ (Y k)).inv := by
  have e : l k ++ [] = l k := List.append_nil _
  have := split_eqToHom (X := X) (rfl : l j = l j) e (congrArg (fun t ↦ listTensor X (l j ++ t)) e)
  rw [join_cons, join_singleton X φ k (congrArg (listTensor X) e), show eqToHom h =
    eqToHom (congrArg (fun t ↦ listTensor X (l j ++ t)) e) from rfl, reassoc_of% this]
  change split X (l j) (l k ++ []) ≫ _ = _
  simp only [eqToHom_refl, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    Category.comp_id]

end Blocks

/-! ### Joining maps that are given on renamed blocks -/

section JoinMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A I J : Type w} {F : J → Type w}

/-- The variant of `split` for a renamed first part. -/
def splitMap (g : A → I) (X : I → C) (l : List A) (r : List I) :
    listTensor X (l.map g ++ r) ⟶ listTensor (fun a ↦ X (g a)) l ⊗ listTensor X r :=
  List.rec (λ_ _).inv (fun a _ f ↦ X (g a) ◁ f ≫ (α_ _ _ _).inv) l

/-- The variant of `join` for blocks `F j` that are mapped to `I` by `g j`. -/
def joinMap (g : ∀ j, F j → I) (X : I → C) (Y : J → C) (o : ∀ j, List (F j))
    (φ : ∀ j, listTensor (fun a ↦ X (g j a)) (o j) ⟶ Y j) (l : List J) :
    listTensor X (l.flatMap fun j ↦ (o j).map (g j)) ⟶ listTensor Y l :=
  List.rec (𝟙 _) (fun j _ f ↦ splitMap (g j) X (o j) _ ≫ (φ j ⊗ₘ f)) l

/-- `splitMap` is `split`, followed by renaming the first part. -/
lemma splitMap_eq (g : A → I) (X : I → C) (l : List A) (r : List I) :
    splitMap g X l r = split X (l.map g) r ≫ rename (X := X) (fun _ ↦ rfl) l ▷ _ := by
  induction l with
  | nil =>
    exact ((congrArg ((λ_ _).inv ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _)).symm
  | cons a l ih =>
    change X (g a) ◁ splitMap g X l r ≫ _ = _
    rw [ih, rename_cons]
    change _ = (X (g a) ◁ split X (l.map g) r ≫ _) ≫ _
    simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_comp, Category.assoc, id_tensorHom]
    monoidal

/-- `joinMap` is `join` for the maps `φ j` on the renamed blocks. -/
lemma joinMap_eq (g : ∀ j, F j → I) (X : I → C) (Y : J → C) (o : ∀ j, List (F j))
    (φ : ∀ j, listTensor (fun a ↦ X (g j a)) (o j) ⟶ Y j) (l : List J) :
    joinMap g X Y o φ l = join X (fun j ↦ rename (X := X) (fun _ ↦ rfl) (o j) ≫ φ j) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change splitMap (g j) X (o j) _ ≫ (φ j ⊗ₘ joinMap g X Y o φ l) = _
    rw [ih, splitMap_eq, join_cons, ← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp]

end JoinMap

end ListTensor

end HigherAlgebra
