module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Construction 1.2.3.5. Let `A` be an additive category. A functor `DK` from
nonnegatively graded chain complexes to simplicial objects of `A` satisfies the printed
description exactly when it is isomorphic to Mathlib's `AlgebraicTopology.DoldKan.Γ₀`. In
particular `Γ₀` satisfies it, so the printed matrices do define a functor, and they determine it
up to isomorphism.

The printed description consists of inclusions `ι` and projections `π` for each complex `K` and
each surjection `α : [n] → [k]`, with the following properties.
* The inclusions make the `n`th object of `DK K` the direct sum of the `K.X k` over all
  surjections `α : [n] → [k]`, and the `π` are the projections of this direct sum.
* For `β : [n'] → [n]` the entry of `β^*` from the summand of `α : [n] → [k]` to the summand of
  `α' : [n'] → [k']` is the identity if `k = k'` and `α ∘ β = α'`. It is the differential if
  `k = k' + 1` and `α ∘ β` is `α'` followed by the bijection `j ↦ j + 1` from `[k']` to
  `{1, …, k}`. It is zero in all other cases. The first two cases exclude each other.
* A chain map acts summand by summand. The source leaves this action implicit.

Complexes over the integers that vanish in negative degrees are replaced by `ChainComplex A ℕ`.
Additivity of `A` is read as a `Preadditive` structure and finite biproducts. -/
def doldKanConstruction : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
    (DK : ChainComplex A ℕ ⥤ SimplicialObject A),
    (∃ (ι : ∀ (K : ChainComplex A ℕ) {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌),
          Function.Surjective α.toOrderHom → (K.X k ⟶ (DK.obj K) _⦋n⦌))
        (π : ∀ (K : ChainComplex A ℕ) {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌),
          Function.Surjective α.toOrderHom → ((DK.obj K) _⦋n⦌ ⟶ K.X k)),
      (∀ (K : ChainComplex A ℕ) (n : ℕ),
        Nonempty (IsColimit (Cofan.mk ((DK.obj K) _⦋n⦌)
          fun a : Σ k : ℕ, {α : ⦋n⦌ ⟶ ⦋k⦌ // Function.Surjective α.toOrderHom} =>
            ι K a.2.1 a.2.2))) ∧
      (∀ (K : ChainComplex A ℕ) {n k k' : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (α' : ⦋n⦌ ⟶ ⦋k'⦌)
          (hα : Function.Surjective α.toOrderHom) (hα' : Function.Surjective α'.toOrderHom),
        ι K α hα ≫ π K α' hα' =
          if h : k = k' ∧ ∀ i, (α.toOrderHom i : ℕ) = α'.toOrderHom i then
            (K.XIsoOfEq h.1).hom
          else 0) ∧
      (∀ (K : ChainComplex A ℕ) {n n' k k' : ℕ} (β : ⦋n'⦌ ⟶ ⦋n⦌)
          (α : ⦋n⦌ ⟶ ⦋k⦌) (α' : ⦋n'⦌ ⟶ ⦋k'⦌)
          (hα : Function.Surjective α.toOrderHom) (hα' : Function.Surjective α'.toOrderHom),
        ι K α hα ≫ (DK.obj K).map β.op ≫ π K α' hα' =
          if h : k = k' ∧
              ∀ i, (α.toOrderHom (β.toOrderHom i) : ℕ) = α'.toOrderHom i then
            (K.XIsoOfEq h.1).hom
          else if k = k' + 1 ∧
              ∀ i, (α.toOrderHom (β.toOrderHom i) : ℕ) = α'.toOrderHom i + 1 then
            K.d k k'
          else 0) ∧
      ∀ {K K' : ChainComplex A ℕ} (f : K ⟶ K') {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌)
          (hα : Function.Surjective α.toOrderHom),
        ι K α hα ≫ (DK.map f).app (op ⦋n⦌) = f.f k ≫ ι K' α hα) ↔
      Nonempty (DK ≅ AlgebraicTopology.DoldKan.Γ₀)

end HASpec
