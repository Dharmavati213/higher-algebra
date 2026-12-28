module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AdjunctionUnitTransformation AreHomotopic IsCocartesianEdge
  IsCocartesianFibration IsEquivalenceEdge IsLocalizationEndofunctor essentialImageProperty
  fullSubcategory nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.2.1.9. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` be
a coCartesian fibration of ∞-operads. For every object `T` of `O` over `⟨1⟩` let `L T` be a
localization functor from `X_T` to itself, and let this family be compatible with the `O`-monoidal
structure as in Definition 2.2.1.6. `images` are the objects of the form `L T c`, and `D` is the full
subcategory of `X` on the finite sums of such objects.

1. There are a functor `F : X ⟶ D` over `O` and a transformation `α` from the identity of `X` to `F`
   that is the unit of an adjunction between `F` and the inclusion of `D`, and the image of `α` in `O`
   is the identity transformation of `p`. This is `reflection`.
2. The restriction of `p` to `D` is a coCartesian fibration of ∞-operads `D ⟶ O`.
3. The inclusion of `D` in `X` is a map of ∞-operads. Every functor `F` as in 1 is `O`-monoidal.

The source prints `N(Fin∗)` as the target in 2. This is a misprint for `O`. For example, let `X = O`
be the trivial ∞-operad with identity functors. Then `D = O`, and `O ⟶ N(Fin∗)` is not a coCartesian
fibration. The proof in the source treats the map to `O`.

Two claims are added. The functor `F` extends the functors `L T`, that is, its restriction to `X_T`
is equivalent to `L T`. The objects of `D` over `T` are those in the essential image of `L T`. The
source takes objects in the image. The sums are defined up to equivalence, so `D` contains every
object of `X` that is equivalent to an object of `images`.

`α.h` is `α` as a map from the product of `X` and `Δ[1]`. `α.IsUnit` says that composition with `α`
is an equivalence from the maps `F x ⟶ d` in `D` to the maps `x ⟶ d` in `X`. `isOperadMap` asks for a
map over `N(Fin∗)` that preserves inert edges, and `isMonoidal` for a map over `O` that preserves
coCartesian edges as well, as in Definition 2.1.3.7. `sums` is the construction `D ↦ D⊗` of Section
2.2.1.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. The assumption that `X` is a
quasicategory is automatic for a coCartesian fibration. -/
def monoidalLocalization : Prop :=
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
  let inertEdge {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let isMonoidal {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O)
      (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ isOperadMap (p ≫ r) (q ≫ r) F ∧ preserves p q F
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let sums {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) (D : X _⦋0⦌ → Prop) : X.Subcomplex :=
    fullSubcategory X fun x ↦ ∃ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
      (e : ∀ i, Edge (HomotopyCategory.objEquiv x) (z i)), isSum q z _ e ∧ ∀ i, D (z i)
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
  let onFiber {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : Y ⟶ X) (h : F ≫ p = q) (T : S _⦋0⦌) :
      fiber q T ⟶ fiber p T :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, h, pullback.condition])
  let images {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) {p : X ⟶ O}
      (L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T) (x : X _⦋0⦌) : Prop :=
    ∃ (T : O _⦋0⦌) (c : (fiber p T) _⦋0⦌), r.app (op ⦋0⦌) T = one ∧
      (L T ≫ inc p T).app (op ⦋0⦌) c = x
  let reflection {X O : SSet.{u}} [X.Quasicategory] (p : X ⟶ O) (D : X.Subcomplex) (L : X ⟶ D)
      (α : AdjunctionUnitTransformation L D.ι) : Prop :=
    L ≫ D.ι ≫ p = p ∧ α.h ≫ p = fst _ _ ≫ p ∧ α.IsUnit
  ∀ (O X : SSet.{u}) [O.Quasicategory] [X.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (p : X ⟶ O), isInfinityOperad O r → isOperadCocartesianFibration r p →
    ∀ L : ∀ T : O _⦋0⦌, fiber p T ⟶ fiber p T, localizations r L → compatible r p L →
      let D : X.Subcomplex := sums (p ≫ r) (images r L)
      (∃ (F : X ⟶ D) (α : AdjunctionUnitTransformation F D.ι), reflection p D F α) ∧
      (∃ _ : (D : SSet.{u}).Quasicategory, isOperadCocartesianFibration r (D.ι ≫ p)) ∧
      isOperadMap (D.ι ≫ p ≫ r) (p ≫ r) D.ι ∧
      (∀ (F : X ⟶ D) (α : AdjunctionUnitTransformation F D.ι), reflection p D F α →
        isMonoidal r p (D.ι ≫ p) F ∧ ∀ (T : O _⦋0⦌) (h : (F ≫ D.ι) ≫ p = p),
          r.app (op ⦋0⦌) T = one → AreHomotopic (onFiber (F ≫ D.ι) h T) (L T)) ∧
      ∀ T, r.app (op ⦋0⦌) T = one → ∀ c : (fiber p T) _⦋0⦌,
        (inc p T).app (op ⦋0⦌) c ∈ D.obj (op ⦋0⦌) ↔
          essentialImageProperty (L T) (HomotopyCategory.mk c)

end HASpec
