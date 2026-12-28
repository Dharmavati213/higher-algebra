module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma

@[expose] public section

open CategoryTheory

universe u

namespace HASpec

/-- Higher Algebra, Lemma 1.2.3.13. The Dold–Kan construction for abelian groups, from nonnegatively
graded chain complexes to simplicial abelian groups, is an equivalence of categories.

The groups lie in an arbitrary universe. The functor is Mathlib's `AlgebraicTopology.DoldKan.Γ₀`.
Construction 1.2.3.5 compares it with the printed definition. Complexes over the integers that
vanish in negative degrees are replaced by `ChainComplex AddCommGrpCat ℕ`. -/
def doldKanAbelianGroups : Prop :=
  (AlgebraicTopology.DoldKan.Γ₀ :
    ChainComplex AddCommGrpCat.{u} ℕ ⥤ SimplicialObject AddCommGrpCat.{u}).IsEquivalence

end HASpec
