module

public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

/-!
# Derivatives of functors

[Higher Algebra, Definition 6.2.1.1 and Notation 6.2.1.2](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=1072).

The source applications take a finite family of quasicategories and a quasicategory
`D`, all admitting finite limits. Their categories of spectrum objects are stable,
so exactness can be tested by preservation of finite limits (HA 1.1.4.1). We need
only the quasicategory structure on `D` to form the comparison maps.

We use one representative `s` of the pointed zero-sphere throughout. For a candidate
`f` and a test functor `g`, the comparison first applies evaluation to a transformation
from `f` to `g` and then precomposes with `α`. The mapping spaces are those of the
ambient functor categories. Only the choice of test functors is restricted.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet HigherToposTheory
open HigherAlgebra.FiniteSpaces HigherAlgebra.Spectra
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherAlgebra.Differentiation

variable {D : SSet.{u + 1}} [D.Quasicategory]

/-- The transformation `α` exhibits `f` as a derivative of `F` with respect to the given
product decomposition. Fixing the other inputs means taking constant projections.
For the empty family the exactness condition is vacuous and every functor is tested. -/
def ExhibitsDerivative {J : Type (u + 1)} {C : J → SSet.{u + 1}}
    (s : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (F : ∏ᶜ C ⟶ D)
    (f : (∏ᶜ fun i ↦ (spectrumObjects (C i) : SSet.{u + 1})) ⟶ (spectrumObjects D : SSet.{u + 1}))
    (α : Edge (functionSpaceVertexEquiv _ _ (Limits.Pi.map (fun i ↦ omegaInfinity (C i) s) ≫ F))
      (((ihom _).map (omegaInfinity D s)).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f))) : Prop :=
  let B := fun i ↦ (spectrumObjects (C i) : SSet.{u + 1})
  let multilinear (g : ∏ᶜ B ⟶ (spectrumObjects D : SSet.{u + 1})) : Prop :=
    ∀ (i : J) (k : B i ⟶ ∏ᶜ B), k ≫ Pi.π B i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ x, k ≫ Pi.π B j = SSet.const x) → PreservesFiniteLimits (k ≫ g)
  letI : ((ihom (∏ᶜ B)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  multilinear f ∧ ∀ g, multilinear g →
    HasSimplicialHomotopyInverse (UniversalMappingMap ((ihom (∏ᶜ B)).map (omegaInfinity D s))
      (functionSpaceVertexEquiv _ _ (Limits.Pi.map (fun i ↦ omegaInfinity (C i) s) ≫ F))
      (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g) α)

/-- The one-variable convention, with domain `Sp(C)` itself. This allows derivatives to
be composed without inserting equivalences with products indexed by a singleton. -/
def ExhibitsUnaryDerivative {C : SSet.{u + 1}}
    (s : {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ // IsZeroSphere x})
    (F : C ⟶ D) (f : (spectrumObjects C : SSet.{u + 1}) ⟶ (spectrumObjects D : SSet.{u + 1}))
    (α : Edge (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F))
      (((ihom _).map (omegaInfinity D s)).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ f))) : Prop :=
  let B : SSet.{u + 1} := spectrumObjects C
  letI : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  PreservesFiniteLimits f ∧ ∀ g : B ⟶ (spectrumObjects D : SSet.{u + 1}), PreservesFiniteLimits g →
    HasSimplicialHomotopyInverse (UniversalMappingMap ((ihom B).map (omegaInfinity D s))
      (functionSpaceVertexEquiv _ _ (omegaInfinity C s ≫ F))
      (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g) α)

end HigherAlgebra.Differentiation
