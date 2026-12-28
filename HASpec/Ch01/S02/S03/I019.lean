module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace HASpec

/-- Higher Algebra, Definition 1.2.3.19. Let `F` be a functor of `n` variables from additive
categories `A i` to an additive category `B`. Fix all variables except the `i`th at the objects
`X j`. This gives a functor `G i X` of one variable, which sends `a` to the value of `F` on the
family `X` with `X i` replaced by `a`. The following are equivalent.
* `F` is multi-additive in the printed sense: every `G i X` preserves direct sums. That is, if the
  maps `ι k` exhibit `s` as the direct sum of a finite family `a k`, then their images exhibit
  `G i X s` as the direct sum of the images. The empty family is included.
* Every `G i X` satisfies Mathlib's `PreservesFiniteCoproducts`. The later items use this form.
* Every `G i X` is additive on morphisms, which is Mathlib's `Functor.Additive`.
* The action of `F` on families of morphisms is additive in each variable. The variable `i` is
  changed with `Function.update`.

Direct sums are read as finite direct sums, as usual for additive categories, and are described
as coproducts. For `n = 0` all conditions are empty. For `n = 1` the functor `G 0 X` is `F`.
Additivity of a category is read as a `Preadditive` structure and finite biproducts. The
categories `A i` share their universe levels. -/
def multiAdditive : Prop :=
  ∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
    [∀ i, HasFiniteBiproducts (A i)] (B : Type u') [Category.{v'} B] [Preadditive B]
    [HasFiniteBiproducts B] (F : (∀ i, A i) ⥤ B),
    let G (i : Fin n) (X : ∀ j, A j) : A i ⥤ B :=
      Functor.pi' (fun j => if h : i = j then h ▸ 𝟭 (A i) else (Functor.const (A i)).obj (X j)) ⋙ F
    (∀ (i : Fin n) (X : ∀ j, A j) (a : A i), (G i X).obj a = F.obj (Function.update X i a)) ∧
    List.TFAE [
      ∀ (i : Fin n) (X : ∀ j, A j) (m : ℕ) (a : Fin m → A i) (s : A i) (ι : ∀ k, a k ⟶ s),
        Nonempty (IsColimit (Cofan.mk s ι)) →
          Nonempty (IsColimit (Cofan.mk ((G i X).obj s) fun k => (G i X).map (ι k))),
      ∀ (i : Fin n) (X : ∀ j, A j), PreservesFiniteCoproducts (G i X),
      ∀ (i : Fin n) (X : ∀ j, A j), (G i X).Additive,
      ∀ (X Y : ∀ j, A j) (f : X ⟶ Y) (i : Fin n) (g g' : X i ⟶ Y i),
        F.map (Function.update f i (g + g')) =
          F.map (Function.update f i g) + F.map (Function.update f i g')]

end HASpec
