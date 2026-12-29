module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.AlgebraicTopology.DoldKan.EquivalencePseudoabelian

/-!
# The Dold–Kan functor is full and faithful

Let `C` be a preadditive category with finite coproducts. Mathlib proves that the functor `Γ₀`
from chain complexes to simplicial objects of `C` induces an equivalence `Γ₂` between the
idempotent completions, and that `Γ₀` itself is an equivalence if `C` is idempotent complete.

This file deduces that `Γ₀` is always full and faithful. The functors from the two categories to
their idempotent completions are full and faithful, and they are compatible with `Γ₀` and `Γ₂`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents AlgebraicTopology.DoldKan

namespace HigherAlgebra.DoldKan

variable (C : Type*) [Category* C] [Preadditive C] [HasFiniteCoproducts C]

/-- The functor `Γ₀` from chain complexes to simplicial objects is full and faithful. The category
`C` need not be idempotent complete. -/
theorem full_and_faithful_gamma : (Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C).Full ∧
    (Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C).Faithful := by
  let e : toKaroubi (ChainComplex C ℕ) ⋙ Γ₂ ≅ Γ₀ ⋙ toKaroubi (SimplicialObject C) :=
    (functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app Γ₀
  have : (Γ₂ : Karoubi (ChainComplex C ℕ) ⥤ _).IsEquivalence :=
    inferInstanceAs (Preadditive.DoldKan.equivalence (C := C)).inverse.IsEquivalence
  have := Functor.Faithful.of_comp_iso e.symm
  exact ⟨Functor.Full.of_comp_faithful_iso e.symm, this⟩

/-- If `C` is idempotent complete, then `Γ₀` is an equivalence. This is Mathlib's Dold–Kan
equivalence. -/
theorem isEquivalence_gamma [IsIdempotentComplete C] :
    (Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C).IsEquivalence :=
  inferInstanceAs (DoldKan.equivalence (C := C)).inverse.IsEquivalence

end HigherAlgebra.DoldKan
