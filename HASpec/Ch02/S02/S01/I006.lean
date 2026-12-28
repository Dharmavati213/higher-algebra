module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocalizationEndofunctor IsLocalizationMorphism arrowsInvertedBy essentialImageProperty)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.2.1.6. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` be
a coCartesian fibration of ∞-operads. For every object `T` of `O` over `⟨1⟩` let `L T` be a
localization functor from the fiber `X_T` to itself. A map `g` in `X_T` is an `L T`-equivalence if
`L T` sends it to an equivalence. This is `isLocalEquivalence`. The family is compatible with the
`O`-monoidal structure if for every multimorphism `f` from `T₁, …, Tₙ` to `U` the functor `⊗_f`
sends each family of `L Tᵢ`-equivalences `gᵢ` to an `L U`-equivalence. This is `compatible`.

A localization functor `C ⟶ C` is meant in the sense of HTT 5.2.7. It is equivalent to a left
adjoint followed by its fully faithful right adjoint. This is `IsLocalizationEndofunctor`, and by
HTT 5.2.7.4 it includes the condition that `L T` is left adjoint to the inclusion of its essential
image. `L T` is given for all objects `T` of `O`, and only those over `⟨1⟩` are used.

The definition prints no claim. The claims below are added checks.
* The `L T`-equivalences are the maps `g` such that composition with `g` is an equivalence on
  mapping spaces into every object of the essential image of `L T`. So the condition depends only on
  the full subcategories of local objects, and not on the choice of the functors `L T`.
* The functor `⊗_f` of Remark 2.1.2.16 is defined only up to equivalence. `compatible` asks for one
  choice of it for every `f`. This is the same as asking for every choice.
* It is enough to change one variable, that is, to test families in which all `gᵢ` but one are
  identities.
* It is enough to test families in which every `gᵢ` is a localization `C ⟶ L C` of an object `C`.

`isSum` says that `T` is the sum of the `Tᵢ`, by means of inert edges `gᵢ : T ⟶ Tᵢ`. A multimorphism
is an edge `f : T ⟶ U` over the map `β : ⟨n⟩ ⟶ ⟨1⟩` that sends every ordinary element to the
ordinary element. `isTensor g f G` says that `G` is `⊗_f`, as in Remark 2.1.2.16. For `n = 0` the
condition holds automatically. Fibers are strict pullbacks.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. The assumption that `X` is a
quasicategory is automatic for a coCartesian fibration. -/
def compatibleLocalizations : Prop :=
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
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let forTensor {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (Q : ∀ {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌},
        ((∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) → Prop) : Prop :=
    ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
      (g : ∀ i, Edge T (T' i)) (f : Edge T U), isSum r T' T g →
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) → ∃ G, isTensor p g f G ∧ Q G
  let isLocalEquivalence {C : SSet.{u}} (L : C ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
    IsEquivalenceEdge (g ≫ L)
  let respects {X O : SSet.{u}} {p : X ⟶ O} (L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T)
      {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌}
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∀ g : ∀ i, (Δ[1] : SSet.{u}) ⟶ fiber p (T' i),
      (∀ i, isLocalEquivalence (L (T' i)) (g i)) → isLocalEquivalence (L U) (Pi.lift g ≫ G)
  let compatible {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T) : Prop :=
    forTensor r p fun G ↦ respects L G
  let localizations {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) {p : X ⟶ O}
      (L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T) : Prop :=
    ∀ T, r.app (op ⦋0⦌) T = one → IsLocalizationEndofunctor (L T)
  ∀ (O X : SSet.{u}) [O.Quasicategory] [X.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (p : X ⟶ O), isInfinityOperad O r → isOperadCocartesianFibration r p →
    ∀ L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T, localizations r L →
      let everyTensor : Prop := ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
        (T U : O _⦋0⦌) (g : ∀ i, Edge T (T' i)) (f : Edge T U), isSum r T' T g →
          r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) → ∀ G, isTensor p g f G → respects L G
      let inOneVariable : Prop := forTensor r p fun {_ T' U} G ↦
        ∀ (j) (g : ∀ i, (Δ[1] : SSet.{u}) ⟶ fiber p (T' i)),
          (∀ i, i ≠ j → ∃ c, g i = SSet.const c) →
          isLocalEquivalence (L (T' j)) (g j) → isLocalEquivalence (L U) (Pi.lift g ≫ G)
      let onUnits : Prop := forTensor r p fun {_ T' U} G ↦
        ∀ g : ∀ i, (Δ[1] : SSet.{u}) ⟶ fiber p (T' i),
          (∀ i, IsLocalizationMorphism (essentialImageProperty (L (T' i))) (g i)) →
            isLocalEquivalence (L U) (Pi.lift g ≫ G)
      (∀ T, r.app (op ⦋0⦌) T = one → ∀ g : (Δ[1] : SSet.{u}) ⟶ fiber p T,
        isLocalEquivalence (L T) g ↔ g ∈ arrowsInvertedBy (essentialImageProperty (L T))) ∧
      (compatible r p L ↔ everyTensor) ∧ (compatible r p L ↔ inOneVariable) ∧
        (compatible r p L ↔ onUnits)

end HASpec
