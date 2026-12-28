module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (ClassifiesCocartesianFibration IsCocartesianEdge IsCocartesianFibration
  catInfinity)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.2.17. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` be a
coCartesian fibration of ∞-operads. Let `O₁` be the underlying ∞-category of `O`, the fiber of `r`
over `⟨1⟩`. Let `X₁` be the underlying ∞-category of `X`, the fiber product of `X` and `O₁` over `O`
as in Remark 2.1.2.15. There are three claims.
* The projection `p₁ : X₁ ⟶ O₁` is a coCartesian fibration.
* It is classified by a functor `χ : O₁ ⟶ Cat_∞`.
* For every color `T` in `O₁` the ∞-category `χ(T)` is equivalent to the fiber of `p` over `T`. The
  objects of this fiber are the `T`-colored objects.

The library notion `ClassifiesCocartesianFibration` is HTT Definition 3.3.2.2. For coCartesian
fibrations the printed definition gives the opposites of the fibers, and the library corrects this.
The third claim shows that the values of `χ` are the fibers of `p` and not their opposites. It
concerns objects only. The library proves that `χ` sends an edge to a functor that is equivalent to
the one attached to it.
`Cat_∞` is the library object `catInfinity`, whose objects are the quasicategories in the universe
of `O`. It lives one universe higher, so `O₁` is lifted by `SSet.uliftFunctor`.

The source also announces that `χ` extends to a map of ∞-operads which determines `X`. This refers
to 2.4.2.4 and 2.4.2.5 and is not part of the statement.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. The assumption that `X` is a
quasicategory is automatic for a coCartesian fibration. -/
def monoidalUnderlyingFibration : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  ∀ (O : SSet.{u}) [O.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O r →
    ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ O), isOperadCocartesianFibration r p →
      let one : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve :=
        SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))
      let O₁ : SSet.{u} := pullback r one
      let X₁ : SSet.{u} := pullback p (pullback.fst r one)
      let p₁ : X₁ ⟶ O₁ := pullback.snd p (pullback.fst r one)
      IsCocartesianFibration p₁ ∧
        (∃ χ : SSet.uliftFunctor.{u + 1, u}.obj O₁ ⟶ catInfinity.{u},
          ClassifiesCocartesianFibration p₁ χ) ∧
        ∀ χ : SSet.uliftFunctor.{u + 1, u}.obj O₁ ⟶ catInfinity.{u},
          ClassifiesCocartesianFibration p₁ χ → ∀ T : O₁ _⦋0⦌,
            ∃ F : (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up T))).1 ⟶
                pullback p (SSet.const ((pullback.fst r one).app (op ⦋0⦌) T) : Δ[0] ⟶ O),
              categoricalEquivalences F

end HASpec
