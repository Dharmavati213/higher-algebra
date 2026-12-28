module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v v' u u'

namespace HASpec

/-- Higher Algebra, Remark 1.2.3.20. Let `F` be a multi-additive functor of `n` variables, that
is, the functor of the `i`th variable with the other variables fixed preserves finite direct sums.
Let `X` and `X'` be two families of objects.
* The map which sends a family of morphisms `X i ⟶ X' i` to its image under `F` is additive in
  each variable.
* This map factors uniquely through a homomorphism `φ` of abelian groups from the tensor product
  over `ℤ` of the groups `X i ⟶ X' i`. So `φ` sends the pure tensor of `f` to `F.map f`.

The tensor product is described by its universal property. It is an abelian group `T` with a
multilinear map `t` such that every multilinear map to an abelian group factors uniquely through
`t`. The value `t f` is the pure tensor of `f`. Mathlib's `PiTensorProduct` over `ℤ` with its map
`tprod` is an example. Universality is only required for abelian groups in the universe of the
morphisms of `B`. For `n = 0` the tensor product is `ℤ`. Additivity of a category is read as a
`Preadditive` structure and finite biproducts. -/
def multiAdditiveHom : Prop :=
  ∀ (n : ℕ) (A : Fin n → Type u) [∀ i, Category.{v} (A i)] [∀ i, Preadditive (A i)]
    [∀ i, HasFiniteBiproducts (A i)] (B : Type u') [Category.{v'} B] [Preadditive B]
    [HasFiniteBiproducts B] (F : (∀ i, A i) ⥤ B),
    (∀ (i : Fin n) (X : ∀ j, A j), PreservesFiniteCoproducts
      (Functor.pi' (fun j => if h : i = j then h ▸ 𝟭 (A i) else (Functor.const (A i)).obj (X j)) ⋙
        F)) →
    ∀ X X' : ∀ i, A i,
      (∀ (f : ∀ i, X i ⟶ X' i) (i : Fin n) (g g' : X i ⟶ X' i),
        F.map (X := X) (Y := X') (Function.update f i (g + g')) =
          F.map (X := X) (Y := X') (Function.update f i g) +
            F.map (X := X) (Y := X') (Function.update f i g')) ∧
      ∀ (T : Type w) [AddCommGroup T] (t : (∀ i, X i ⟶ X' i) →ₘₗ[ℤ] T),
        (∀ (M : Type v') [AddCommGroup M] (μ : (∀ i, X i ⟶ X' i) →ₘₗ[ℤ] M),
          ∃! φ : T →+ M, ∀ f, φ (t f) = μ f) →
        ∃! φ : T →+ (F.obj X ⟶ F.obj X'), ∀ f : ∀ i, X i ⟶ X' i, φ (t f) = F.map f

end HASpec
