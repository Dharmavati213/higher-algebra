module

public import HigherAlgebra.ColoredOperad.Basic
public import HigherAlgebra.Monoidal.ListTensorJoin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Dedup

/-!
# The colored operad of a symmetric monoidal category

Let `C` be a symmetric monoidal category. The colored operad `ofSymmetricMonoidal C` has the objects
of `C` as colors. An operation with inputs `X i` for `i` in a finite type `I` and output `Y` is a
map from the tensor product of the `X i` to `Y`. The tensor product is taken in a chosen order of
`I`. By coherence for permutations, any other order gives the same operations, and composition can
be computed in any orders.

`IsOfSymmetricMonoidal E κ` says that a colored operad `E` has this form, where the bijections `κ`
describe the operations for every order. In such a colored operad, the category `C` is given by the
operations with one input, and the tensor product along an order is the universal output for the
given inputs (`isUniversal_and_existsUnique_iso`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v v' u

namespace HigherAlgebra

open ListTensor

/-! ### Orders of a finite type -/

section Order

variable {I J : Type w}

/-- The list `l` is an order of the type `I`. It contains every element exactly once. -/
def IsOrder (l : List I) : Prop := l.Nodup ∧ ∀ i, i ∈ l

namespace IsOrder

/-- Two orders are permutations of each other. -/
theorem perm {l l' : List I} (h : IsOrder l) (h' : IsOrder l') : l.Perm l' :=
  (List.perm_ext_iff_of_nodup h.1 h'.1).2 fun i ↦ ⟨fun _ ↦ h'.2 i, fun _ ↦ h.2 i⟩

/-- A permutation of an order is an order. -/
theorem of_perm {l l' : List I} (h : IsOrder l) (h' : l.Perm l') : IsOrder l' :=
  ⟨h'.nodup_iff.1 h.1, fun i ↦ h'.mem_iff.1 (h.2 i)⟩

/-- The order of a type with one element. -/
theorem punit : IsOrder [PUnit.unit.{w + 1}] :=
  ⟨List.nodup_singleton _, fun _ ↦ List.mem_singleton.2 rfl⟩

/-- Orders of the fibers and an order of `J` give an order of the total set. -/
theorem flatMap {F : J → Type w} (e : (Σ j, F j) ≃ I) {o : ∀ j, List (F j)}
    (ho : ∀ j, IsOrder (o j)) {l : List J} (hl : IsOrder l) :
    IsOrder (l.flatMap fun j ↦ (o j).map fun a ↦ e ⟨j, a⟩) := by
  constructor
  · refine List.nodup_flatMap.2 ⟨fun j _ ↦ (ho j).1.map fun a b h ↦ ?_,
      hl.1.imp fun {j k} hjk ↦ ?_⟩
    · simpa using e.injective h
    · intro x hx hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, _, h⟩ := List.mem_map.1 hy
      exact hjk (congrArg Sigma.fst (e.injective h)).symm
  · intro i
    exact List.mem_flatMap.2 ⟨(e.symm i).1, hl.2 _, List.mem_map.2 ⟨(e.symm i).2, (ho _).2 _,
      by simp⟩⟩

end IsOrder

/-- Every finite type has an order. -/
theorem exists_isOrder (I : Type w) [Finite I] : ∃ l : List I, IsOrder l := by
  have := Fintype.ofFinite I
  exact ⟨Finset.univ.toList, Finset.nodup_toList _, fun i ↦ by simp⟩

/-- A chosen order of a finite type. -/
noncomputable def order (I : Type w) [Finite I] : List I := (exists_isOrder I).choose

/-- The chosen order is an order. -/
theorem isOrder_order (I : Type w) [Finite I] : IsOrder (order I) :=
  (exists_isOrder I).choose_spec

end Order

namespace ColoredOperad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-! ### The construction -/

/-- The operations of the colored operad of a symmetric monoidal category. They are the maps out of
the tensor product along the chosen order of the index type. -/
abbrev TensorOperation (C : Type u) [Category.{v} C] [MonoidalCategory C] (I : Type w) [Finite I]
    (X : I → C) (Y : C) : Type v :=
  listTensor X (order I) ⟶ Y

namespace TensorOperation

section

variable {I J : Type w} [Finite I] [Finite J]

/-- Maps out of the tensor product along any order are the same as operations. -/
noncomputable def homEquiv (l : List I) (hl : IsOrder l) (X : I → C) (Y : C) :
    (listTensor X l ⟶ Y) ≃ TensorOperation C I X Y where
  toFun f := permute X (order I) l ((isOrder_order I).perm hl) hl.1 ≫ f
  invFun f := permute X l (order I) (hl.perm (isOrder_order I)) (isOrder_order I).1 ≫ f
  left_inv f := by simp only [permute_trans_assoc, permute_self, Category.id_comp]
  right_inv f := by simp only [permute_trans_assoc, permute_self, Category.id_comp]

/-- The operation of a map does not depend on the order. -/
theorem homEquiv_permute {l l' : List I} (hl : IsOrder l) (hl' : IsOrder l') (X : I → C) {Y : C}
    (f : listTensor X l' ⟶ Y) :
    homEquiv l hl X Y (permute X l l' (hl.perm hl') hl'.1 ≫ f) = homEquiv l' hl' X Y f :=
  permute_trans_assoc _ _ _ _ _ _

/-- Composition of operations. -/
noncomputable def comp {F : J → Type w} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → C}
    {W : ∀ j, F j → C} {Y : J → C} {Z : C} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, TensorOperation C (F j) (W j) (Y j)) (ψ : TensorOperation C J Y Z) :
    TensorOperation C I X Z :=
  homEquiv _ (.flatMap e (fun _ ↦ isOrder_order _) (isOrder_order J)) X Z
    (join X (fun j ↦ rename (h j) (order (F j)) ≫ φ j) (order J) ≫ ψ)

/-- Composition can be computed with any orders of the fibers and of the base. -/
theorem comp_homEquiv {F : J → Type w} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → C}
    {W : ∀ j, F j → C} {Y : J → C} {Z : C} (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    {o : ∀ j, List (F j)} (ho : ∀ j, IsOrder (o j)) {l : List J} (hl : IsOrder l)
    (φ : ∀ j, listTensor (W j) (o j) ⟶ Y j) (ψ : listTensor Y l ⟶ Z) :
    comp e h (fun j ↦ homEquiv (o j) (ho j) _ _ (φ j)) (homEquiv l hl Y Z ψ) =
      homEquiv _ (.flatMap e ho hl) X Z (join X (fun j ↦ rename (h j) (o j) ≫ φ j) l ≫ ψ) := by
  obtain rfl : W = fun j a ↦ X (e ⟨j, a⟩) := funext₂ h
  have hn := fun j ↦ (ho j).1.map (f := fun a ↦ e ⟨j, a⟩) fun a b h ↦ by
    simpa using e.injective h
  have ho' := fun j ↦ isOrder_order (F j)
  have hJ := (isOrder_order J).perm hl
  let α (j) := rename (X := X) (g := fun a ↦ e ⟨j, a⟩) (fun _ ↦ rfl) (order (F j)) ≫
    permute _ (order (F j)) (o j) ((ho' j).perm (ho j)) (ho j).1 ≫ φ j
  have e1 := permute_join_right X α hJ hl.1 (hJ.flatMap_right _) (IsOrder.flatMap e ho' hl).1
  have e2 := permute_join_left X α (fun j ↦ rename (X := X) (fun _ ↦ rfl) (o j) ≫ φ j)
    (fun j ↦ ((ho' j).perm (ho j)).map _) hn
    (fun j ↦ (permute_rename_assoc X _ ((ho' j).perm (ho j)) (ho j).1 _ _ _).symm) l
    ((IsOrder.flatMap e ho' hl).perm (.flatMap e ho hl)) (IsOrder.flatMap e ho hl).1
  rw [← homEquiv_permute (.flatMap e ho' (isOrder_order J)) (.flatMap e ho hl)]
  refine congrArg (homEquiv _ _ X Z) ?_
  change join X α (order J) ≫ permute _ _ _ _ _ ≫ ψ = _
  rw [← Category.assoc, ← e1, ← e2]
  simp only [Category.assoc, permute_trans_assoc]

omit [Finite J] in
/-- Every operation comes from a map out of the tensor product along a given order. -/
theorem exists_eq_homEquiv {l : List I} (hl : IsOrder l) {X : I → C} {Y : C}
    (φ : TensorOperation C I X Y) : ∃ f, φ = homEquiv l hl X Y f :=
  ⟨_, ((homEquiv l hl X Y).apply_symm_apply φ).symm⟩

omit [Finite J] in
/-- The operations for equal lists agree. -/
theorem homEquiv_congr {l l' : List I} (h : l = l') (hl : IsOrder l) (hl' : IsOrder l')
    (X : I → C) {Y : C} {f : listTensor X l ⟶ Y} {f' : listTensor X l' ⟶ Y}
    (hf : f = eqToHom (congrArg (listTensor X) h) ≫ f') :
    homEquiv l hl X Y f = homEquiv l' hl' X Y f' := by
  subst h; rw [hf]; simp

end

end TensorOperation

open TensorOperation in
/-- The colored operad of a symmetric monoidal category. -/
noncomputable def ofSymmetricMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : ColoredOperad C (fun (I : Type w) _ ↦ TensorOperation C I) where
  one X := homEquiv [PUnit.unit] .punit (fun _ ↦ X) X (ρ_ X).hom
  comp e _ _ _ _ h φ ψ := TensorOperation.comp e h φ ψ
  comp_one {I} _ X Y φ := by
    obtain ⟨f, rfl⟩ := exists_eq_homEquiv (isOrder_order I) φ
    refine (comp_homEquiv (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl)
      (fun _ ↦ isOrder_order I) .punit (fun _ ↦ f) (ρ_ Y).hom).trans ?_
    have h : ([PUnit.unit].flatMap fun _ : PUnit ↦ (order I).map fun a ↦ a) = order I := by simp
    exact homEquiv_congr h _ _ X (join_punit X (order I) f (congrArg _ h))
  one_comp {I} _ X Y φ := by
    obtain ⟨f, rfl⟩ := exists_eq_homEquiv (isOrder_order I) φ
    refine (comp_homEquiv (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun _ ↦ .punit) (isOrder_order I)
      (fun i ↦ (ρ_ (X i)).hom) f).trans ?_
    have h : ((order I).flatMap fun i ↦ [i]) = order I := by simp
    refine homEquiv_congr h _ _ X (congrArg (· ≫ f) ?_)
    refine Eq.trans ?_ ((join_singletons X (order I) (by rw [h]) (isOrder_order I).1).trans
      (permute_eq_eqToHom X h _ _))
    exact congrArg (join X · (order I)) (funext fun i ↦ Category.id_comp _)
  assoc {I J K} _ _ _ {G F H} _ _ _ g f h r hr {W X Y Z} φ ψ χ := by
    have oG := fun j ↦ isOrder_order (G j)
    have oF := fun k ↦ isOrder_order (F k)
    have oK := isOrder_order K
    choose φ' hφ using fun j ↦ exists_eq_homEquiv (oG j) (φ j)
    choose ψ' hψ using fun k ↦ exists_eq_homEquiv (oF k) (ψ k)
    obtain ⟨χ', rfl⟩ := exists_eq_homEquiv oK χ
    obtain rfl : φ = _ := funext hφ
    obtain rfl : ψ = _ := funext hψ
    have oJ := IsOrder.flatMap f oF oK
    have oI := IsOrder.flatMap g oG oJ
    refine (congrArg (TensorOperation.comp h (fun _ _ ↦ rfl) · _) (funext fun k ↦
      comp_homEquiv (r k) (X := fun b ↦ W (h ⟨k, b⟩)) (fun a x ↦ congrArg W (hr k a x))
        (fun a ↦ oG (f ⟨k, a⟩)) (oF k) (fun a ↦ φ' (f ⟨k, a⟩)) (ψ' k))).trans ?_
    refine (comp_homEquiv h (fun _ _ ↦ rfl)
      (fun k ↦ IsOrder.flatMap (r k) (fun a ↦ oG (f ⟨k, a⟩)) (oF k)) oK _ χ').trans ?_
    refine Eq.trans ?_ (congrArg (TensorOperation.comp g (fun _ _ ↦ rfl) _)
      (comp_homEquiv f (fun _ _ ↦ rfl) oF oK ψ' χ')).symm
    refine Eq.trans ?_ (comp_homEquiv g (fun _ _ ↦ rfl) oG oJ φ' _).symm
    -- The blocks of `I` over the elements of `J`, and the same blocks in the fibers over `K`.
    let p (j : J) : List I := (order (G j)).map fun x ↦ g ⟨j, x⟩
    let q (k : K) (a : F k) : List (H k) := (order (G (f ⟨k, a⟩))).map fun x ↦ r k ⟨a, x⟩
    let n (k : K) : List J := (order (F k)).map fun a ↦ f ⟨k, a⟩
    have hq (k a) : (q k a).map (fun b ↦ h ⟨k, b⟩) = p (f ⟨k, a⟩) := by
      simp only [q, p, List.map_map]
      exact List.map_congr_left fun x _ ↦ (hr k a x).symm
    have hl (k) : ((order (F k)).flatMap (q k)).map (fun b ↦ h ⟨k, b⟩) = (n k).flatMap p := by
      rw [List.map_flatMap, List.flatMap_map]
      exact List.flatMap_congr fun a _ ↦ hq k a
    have h1 : ((order K).flatMap fun k ↦ ((order (F k)).flatMap (q k)).map fun b ↦ h ⟨k, b⟩) =
        (order K).flatMap fun k ↦ (n k).flatMap p := List.flatMap_congr fun k _ ↦ hl k
    have h2 : ((order K).flatMap fun k ↦ (n k).flatMap p) = ((order K).flatMap n).flatMap p :=
      List.flatMap_assoc.symm
    let α (j : J) := rename (X := W) (g := fun x ↦ g ⟨j, x⟩) (fun _ ↦ rfl) (order (G j)) ≫ φ' j
    let β (k : K) (a : F k) : listTensor (fun b ↦ W (h ⟨k, b⟩)) (q k a) ⟶ X (f ⟨k, a⟩) :=
      rename (X := fun b ↦ W (h ⟨k, b⟩)) (fun x ↦ congrArg W (hr k a x)) _ ≫ φ' (f ⟨k, a⟩)
    have e2 (k) := join_rename (W := W) (X := X) p α (fun a ↦ f ⟨k, a⟩) (fun b ↦ h ⟨k, b⟩) (q k)
      (hq k) (β k) (fun a ↦ by simp [rename, α, β]) (order (F k)) (congrArg _ (hl k))
    have e3 := join_flatMap W α (n := n) (Z := Y)
      (fun k ↦ rename (X := X) (fun _ ↦ rfl) (order (F k)) ≫ ψ' k) (order K) (by rw [h2]) oI.1
    have hm : ((order K).flatMap fun k ↦ (n k).flatMap p).Nodup := h2 ▸ oI.1
    have e4 := permute_join_left W
      (fun k ↦ rename (X := W) (fun _ ↦ rfl) _ ≫ join _ (β k) (order (F k)) ≫ ψ' k)
      (fun k ↦ join W α (n k) ≫ rename (X := X) (fun _ ↦ rfl) (order (F k)) ≫ ψ' k)
      (fun k ↦ by rw [← hl]) (fun k ↦ (List.nodup_flatMap.1 hm).1 k (oK.2 k)) (fun k ↦ by
        rw [permute_eq_eqToHom W (hl k)]
        simpa only [Category.assoc] using congrArg (· ≫ ψ' k) (e2 k)) (order K)
      (by rw [h1]) hm
    refine homEquiv_congr (h1.trans h2) _ _ W ?_
    refine (congrArg (· ≫ χ') e4.symm).trans ?_
    rw [e3]
    simp only [Category.assoc, permute_trans_assoc]
    exact congrArg (· ≫ _) (permute_eq_eqToHom W (h1.trans h2) _ _)

/-! ### The characterization -/

/-- `E` is the colored operad of the symmetric monoidal category `C`. For every order `l` of the
index type, `κ l` identifies the maps out of the tensor product along `l` with the operations. Two
orders that differ by an exchange of neighbours are related by the symmetry. The unit is the right
unitor, and composition is the tensor product of maps along the blocks. -/
structure IsOfSymmetricMonoidal {Mul : ∀ (I : Type w) [Finite I], (I → C) → C → Type v'}
    (E : ColoredOperad C Mul) (κ : ∀ {I : Type w} [Finite I] (l : List I), IsOrder l →
      ∀ (X : I → C) (Y : C), (listTensor X l ⟶ Y) ≃ Mul I X Y) : Prop where
  /-- An exchange of two neighbours is the symmetry. -/
  apply_swapAfter : ∀ {I : Type w} [Finite I] (X : I → C) (Y : C) (p : List I) (x y : I)
    (r : List I)
    (h : IsOrder (p ++ x :: y :: r)) (h' : IsOrder (p ++ y :: x :: r))
    (f : listTensor X (p ++ y :: x :: r) ⟶ Y),
    κ (p ++ x :: y :: r) h X Y (swapAfter X p x y r ≫ f) = κ (p ++ y :: x :: r) h' X Y f
  /-- The unit is the right unitor. -/
  one : ∀ (X : C) (h : IsOrder [PUnit.unit]), E.one X = κ [PUnit.unit] h (fun _ ↦ X) X (ρ_ X).hom
  /-- Composition is the tensor product of maps along the blocks. -/
  comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) (X : I → C) (Y : J → C) (Z : C) (o : ∀ j, List (F j))
    (ho : ∀ j, IsOrder (o j)) (l : List J) (hl : IsOrder l)
    (h : IsOrder (l.flatMap fun j ↦ (o j).map fun a ↦ e ⟨j, a⟩))
    (φ : ∀ j, listTensor (fun a ↦ X (e ⟨j, a⟩)) (o j) ⟶ Y j) (ψ : listTensor Y l ⟶ Z),
    E.comp e (fun _ _ ↦ rfl) (fun j ↦ κ (o j) (ho j) (fun a ↦ X (e ⟨j, a⟩)) (Y j) (φ j))
      (κ l hl Y Z ψ) = κ _ h X Z (joinMap (fun j a ↦ e ⟨j, a⟩) X Y o φ l ≫ ψ)

/-- `ofSymmetricMonoidal C` is the colored operad of `C`. -/
theorem isOfSymmetricMonoidal_ofSymmetricMonoidal :
    IsOfSymmetricMonoidal (ofSymmetricMonoidal.{w} C) TensorOperation.homEquiv where
  apply_swapAfter X Y p x y r h h' f := by
    have := permute_swap X (h.perm h') (List.Perm.refl _) h'.1 (AdjSwap.after x y r p)
    rw [permute_self, Category.comp_id, swap_after] at this
    rw [← this]
    exact TensorOperation.homEquiv_permute h h' X f
  one _ _ := rfl
  comp e X Y Z o ho l hl h φ ψ := by
    rw [joinMap_eq]
    exact TensorOperation.comp_homEquiv e (fun _ _ ↦ rfl) ho hl φ ψ

namespace IsOfSymmetricMonoidal

variable {Mul : ∀ (I : Type w) [Finite I], (I → C) → C → Type v'} {E : ColoredOperad C Mul}
  {κ : ∀ {I : Type w} [Finite I] (l : List I), IsOrder l → ∀ (X : I → C) (Y : C),
    (listTensor X l ⟶ Y) ≃ Mul I X Y} {I : Type w} [Finite I] {l l' : List I}

section

omit [SymmetricCategory C]

/-- The operations for equal lists agree. -/
theorem congr_order (h : l = l') (hl : IsOrder l) (hl' : IsOrder l') (X : I → C) {Y : C}
    {f : listTensor X l ⟶ Y} {f' : listTensor X l' ⟶ Y}
    (hf : f = eqToHom (congrArg (listTensor X) h) ≫ f') : κ l hl X Y f = κ l' hl' X Y f' := by
  subst h; rw [hf]; simp

/-- Every operation comes from a map out of the tensor product along a given order. -/
theorem exists_eq (hl : IsOrder l) {X : I → C} {Y : C} (φ : Mul I X Y) :
    ∃ f, φ = κ l hl X Y f :=
  ⟨_, ((κ l hl X Y).apply_symm_apply φ).symm⟩

end

/-- The operation of a map does not change if two neighbours are exchanged. -/
theorem apply_swap (H : IsOfSymmetricMonoidal E κ) (hl : IsOrder l) (hl' : IsOrder l') (X : I → C)
    {Y : C} (s : AdjSwap l l') (f : listTensor X l' ⟶ Y) :
    κ l hl X Y (swap X s ≫ f) = κ l' hl' X Y f := by
  obtain ⟨p, x, y, r, rfl, rfl, h⟩ := s.exists_eq_after
  obtain rfl := eq_of_heq h
  rw [swap_after]
  exact H.apply_swapAfter X Y p x y r hl hl' f

/-- The operation of a map does not depend on the order. -/
theorem apply_permute (H : IsOfSymmetricMonoidal E κ) (hl : IsOrder l) (hl' : IsOrder l')
    (X : I → C) {Y : C} (f : listTensor X l' ⟶ Y) :
    κ l hl X Y (permute X l l' (hl.perm hl') hl'.1 ≫ f) = κ l' hl' X Y f := by
  have hp := hl.perm hl'
  induction reflTransGen_adjSwap hp using Relation.ReflTransGen.head_induction_on with
  | refl => rw [permute_self, Category.id_comp]
  | head h _ ih =>
    obtain ⟨s⟩ := h
    have hc := hl.of_perm s.perm
    rw [permute_swap X _ (hc.perm hl') _ s, Category.assoc, H.apply_swap hl hc]
    exact ih hc (hc.perm hl')

/-- Composition of operations is given by joining the maps and composing. -/
theorem comp_apply (H : IsOfSymmetricMonoidal E κ) {J : Type w} [Finite J] {F : J → Type w}
    [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) (X : I → C) (Y : J → C) (Z : C)
    {o : ∀ j, List (F j)} (ho : ∀ j, IsOrder (o j)) {l : List J} (hl : IsOrder l)
    (φ : ∀ j, listTensor (fun a ↦ X (e ⟨j, a⟩)) (o j) ⟶ Y j) (ψ : listTensor Y l ⟶ Z) :
    E.comp e (fun _ _ ↦ rfl) (fun j ↦ κ (o j) (ho j) (fun a ↦ X (e ⟨j, a⟩)) (Y j) (φ j))
      (κ l hl Y Z ψ) = κ _ (.flatMap e ho hl) X Z
        (join X (fun j ↦ rename (X := X) (fun _ ↦ rfl) (o j) ≫ φ j) l ≫ ψ) := by
  rw [H.comp e X Y Z o ho l hl (.flatMap e ho hl), joinMap_eq]

/-! ### Morphisms and universal operations -/

variable (κ) in
/-- The operation with one input that is given by a morphism. -/
abbrev unary {X Y : C} (f : X ⟶ Y) : Mul PUnit (fun _ ↦ X) Y :=
  κ [PUnit.unit] .punit (fun _ ↦ X) Y ((ρ_ X).hom ≫ f)

variable (E κ) in
/-- An operation followed by a morphism. -/
abbrev post {X : I → C} {Y Z : C} (φ : Mul I X Y) (f : Y ⟶ Z) : Mul I X Z :=
  E.comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (unary κ f)

variable (E κ) in
/-- The operation `u` with output `P` corepresents the functor that sends `Z` to the operations with
the same inputs and output `Z`. -/
abbrev IsUniversal {X : I → C} {P : C} (u : Mul I X P) : Prop :=
  ∀ Z : C, Function.Bijective fun f : P ⟶ Z ↦ post E κ u f

omit [SymmetricCategory C] in
variable (κ) in
/-- Morphisms are the same as operations with one input. -/
theorem unary_bijective (X Y : C) : Function.Bijective (unary κ : (X ⟶ Y) → _) :=
  (κ [PUnit.unit] .punit (fun _ ↦ X) Y).bijective.comp
    ⟨fun _ _ h ↦ (cancel_epi _).1 h, fun f ↦ ⟨(ρ_ X).inv ≫ f, by simp⟩⟩

/-- The operation of an identity morphism is the identity operation. -/
theorem unary_id (H : IsOfSymmetricMonoidal E κ) (X : C) : unary κ (𝟙 X) = E.one X :=
  (congrArg (κ _ _ (fun _ ↦ X) X) (Category.comp_id (ρ_ X).hom)).trans (H.one X .punit).symm

/-- An operation followed by a morphism is given by composition in `C`. -/
theorem post_apply (H : IsOfSymmetricMonoidal E κ) (hl : IsOrder l) (X : I → C) {Y Z : C}
    (g : listTensor X l ⟶ Y) (f : Y ⟶ Z) : post E κ (κ l hl X Y g) f = κ l hl X Z (g ≫ f) := by
  refine (H.comp_apply (Equiv.uniqueSigma fun _ : PUnit ↦ I) X (fun _ ↦ Y) Z (fun _ ↦ hl) .punit
    (fun _ ↦ g) ((ρ_ Y).hom ≫ f)).trans ?_
  have h : ([PUnit.unit].flatMap fun _ : PUnit ↦ l.map fun a ↦ a) = l := by simp
  refine congr_order h _ _ X ?_
  have := congrArg (· ≫ f) (join_punit X l g (congrArg _ h))
  simp only [Category.assoc] at this
  exact this

/-- Composition of operations with one input is composition of morphisms. -/
theorem comp_unary (H : IsOfSymmetricMonoidal E κ) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    E.comp (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ unary κ f) (unary κ g) =
      unary κ (f ≫ g) :=
  (H.post_apply (l := [PUnit.unit]) .punit (fun _ ↦ X) ((ρ_ X).hom ≫ f) g).trans
    (congrArg (κ _ _ (fun _ ↦ X) Z) (Category.assoc _ _ _))

/-- An operation is universal if and only if it is given by an isomorphism from the tensor
product. -/
theorem isUniversal_iff (H : IsOfSymmetricMonoidal E κ) (hl : IsOrder l) (X : I → C) {P : C}
    (g : listTensor X l ⟶ P) : IsUniversal E κ (κ l hl X P g) ↔ IsIso g := by
  simp only [IsUniversal, H.post_apply]
  refine Iff.trans (forall_congr' fun Z ↦ ?_) (isIso_iff_coyoneda_map_bijective g).symm
  exact (κ l hl X Z).bijective.of_comp_iff' _

/-- An isomorphism from the tensor product gives a universal operation, and any other universal
operation with the same inputs differs from it by a unique isomorphism. -/
theorem isUniversal_and_existsUnique_iso (H : IsOfSymmetricMonoidal E κ) (hl : IsOrder l)
    (X : I → C) {P : C} (g : listTensor X l ⟶ P) (hg : IsIso g) :
    IsUniversal E κ (κ l hl X P g) ∧ ∀ (Q : C) (u : Mul I X Q), IsUniversal E κ u →
      ∃! i : P ≅ Q, post E κ (κ l hl X P g) i.hom = u := by
  refine ⟨(H.isUniversal_iff hl X g).2 hg, fun Q u hu ↦ ?_⟩
  obtain ⟨g', rfl⟩ := exists_eq (κ := κ) hl u
  have := (H.isUniversal_iff hl X g').1 hu
  refine ⟨(asIso g).symm ≪≫ asIso g', (H.post_apply hl X g _).trans (by simp), fun i hi ↦ ?_⟩
  ext
  simp [← (κ l hl X Q).injective ((H.post_apply hl X g i.hom).symm.trans hi)]

end IsOfSymmetricMonoidal

end ColoredOperad

end HigherAlgebra
