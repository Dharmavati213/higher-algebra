module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.PushoutPasting
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Excisive and reduced functors

Higher Algebra, Definition 1.4.2.1 (p. 141). Each condition requires only its
own existence hypothesis on the source. Both are tested on the given functor,
without choosing pushouts or a distinguished final vertex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Excision

variable {C D : SSet.{u}}

/-- An excisive functor carries each pushout square to a pullback square. -/
def IsExcisive [C.Quasicategory] [D.Quasicategory] (_h : AdmitsPushouts C) (F : C ⟶ D) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPullbackSquare (σ ≫ F)

/-- A reduced functor carries every final object to a final object. -/
def IsReduced [C.Quasicategory] [D.Quasicategory] (_h : ∃ x, IsFinal C x) (F : C ⟶ D) : Prop :=
  ∀ x, IsFinal C x → IsFinal D (F.app (op ⦋0⦌) x)

variable (C D)

noncomputable section

/-- The full subcategory `Exc(C, D)` of excisive functors. -/
def excisiveFunctors [C.Quasicategory] [D.Quasicategory] (h : AdmitsPushouts C) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun X ↦ IsExcisive h ((functionSpaceVertexEquiv C D).symm
    (HomotopyCategory.objEquiv X))

/-- The full subcategory `Fun∗(C, D)` of reduced functors. -/
def reducedFunctors [C.Quasicategory] [D.Quasicategory] (h : ∃ x, IsFinal C x) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun X ↦ IsReduced h ((functionSpaceVertexEquiv C D).symm
    (HomotopyCategory.objEquiv X))

/-- The intersection of the excisive and reduced full subcategories in `Fun(C, D)`. -/
def reducedExcisiveFunctors [C.Quasicategory] [D.Quasicategory] (hp : AdmitsPushouts C) (hf : ∃ x, IsFinal C x) :
    ((ihom C).obj D).Subcomplex :=
  excisiveFunctors C D hp ⊓ reducedFunctors C D hf

end

end HigherAlgebra.Excision
