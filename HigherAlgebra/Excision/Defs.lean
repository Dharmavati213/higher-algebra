module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.PushoutPasting
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Excisive and reduced functors

Higher Algebra, Definition 1.4.2.1 (p. 141). The printed definition assumes that
`C` and `D` are ∞-categories (`Quasicategory`), with `C` admitting pushouts
for excisive functors and having a final object for reduced functors; those
hypotheses are kept in the eventual numbered statements rather than carried as
unused arguments on the underlying definitions. Both conditions are tested
directly on the functor, without choosing pushouts or a distinguished final
vertex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}}

/-- An excisive functor carries each pushout square to a pullback square. -/
def IsExcisive (F : C ⟶ D) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPullbackSquare (σ ≫ F)

/-- A reduced functor carries every final object to a final object. -/
def IsReduced (F : C ⟶ D) : Prop :=
  ∀ x, IsFinal C x → IsFinal D (F.app (op ⦋0⦌) x)

variable (C D)

noncomputable section

/-- The full subcategory `Exc(C, D)` of excisive functors. -/
def excisiveFunctors : ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun X ↦ IsExcisive ((functionSpaceVertexEquiv C D).symm
    (HomotopyCategory.objEquiv X))

/-- The full subcategory `Fun∗(C, D)` of reduced functors. -/
def reducedFunctors : ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun X ↦ IsReduced ((functionSpaceVertexEquiv C D).symm
    (HomotopyCategory.objEquiv X))

/-- The intersection of the excisive and reduced full subcategories in `Fun(C, D)`. -/
def reducedExcisiveFunctors : ((ihom C).obj D).Subcomplex :=
  excisiveFunctors C D ⊓ reducedFunctors C D

end

end HigherAlgebra.Excision
