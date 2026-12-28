module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.3.8. Let `r : O ⟶ N(Fin∗)` be an ∞-operad, let `p : X ⟶ O` and
`q : Y ⟶ O` be `O`-monoidal ∞-categories, that is, coCartesian fibrations of ∞-operads, and let
`F : X ⟶ Y` be an `O`-monoidal functor in the sense of Definition 2.1.3.7. The first claim is that
three conditions are equivalent.
1. `F` is an equivalence of ∞-categories.
2. The underlying map of ∞-categories is an equivalence. The underlying ∞-category of `X` is the
   fiber of `p ≫ r` over `⟨1⟩`, and the underlying map is the map of fibers induced by `F`.
3. For every object `T` of the underlying ∞-category of `O`, the map from the fiber of `p` over `T`
   to the fiber of `q` over `T` is an equivalence. Such an object is a vertex of `O` over `⟨1⟩`.

The second claim is that this fails when `F` is only a map of ∞-operads over `O`. The source gives
no example. The statement asks for one choice of `O`, `X`, `Y` and `F` such that (2) and (3) hold
and (1) does not. So neither (2) nor (3) implies (1) for a general map of ∞-operads over `O`.

An example has as `O` the ∞-operad `E₀` of Example 2.1.1.19, where an `O`-monoidal ∞-category
amounts to an ∞-category with a chosen object. Take the ordered set `0 < 1`, with chosen object `1`
for `X` and `0` for `Y`. Since `0 ≤ 1`, the identity of the ordered set gives a map of ∞-operads
from `X` to `Y` over `O`. It is the identity on the fibers over `⟨1⟩`. It is not an equivalence,
because the empty family has a map to `0` in `Y` and none in `X`.

Fibers are strict pullbacks. `onFiber F h T` is the map induced by `F` on the fibers over `T`, where
`h` says that `F` is a map over the base.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. The assumption that `X` and `Y` are quasicategories is automatic for coCartesian fibrations. -/
def monoidalFunctorEquivalence : Prop :=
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
  let preserves {X Y S : SSet.{u}} (p : X ⟶ S) (q : Y ⟶ S) (F : X ⟶ Y) : Prop :=
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ F)
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let onFiber {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : X ⟶ Y) (h : F ≫ q = p) (T : S _⦋0⦌) :
      fiber p T ⟶ fiber q T :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, h, pullback.condition])
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let underlying {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) {p : X ⟶ O} {q : Y ⟶ O}
      (F : X ⟶ Y) (h : F ≫ q = p) : fiber (p ≫ r) one ⟶ fiber (q ≫ r) one :=
    onFiber F (by rw [← Category.assoc, h]) one
  (∀ (O X Y : SSet.{u}) [O.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O), isInfinityOperad O r →
      isOperadCocartesianFibration r p → isOperadCocartesianFibration r q →
      ∀ (F : X ⟶ Y) (h : F ≫ q = p), isOperadMap (p ≫ r) (q ≫ r) F → preserves p q F →
        [categoricalEquivalences F, categoricalEquivalences (underlying r F h),
          ∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = one →
            categoricalEquivalences (onFiber F h T)].TFAE) ∧
  ∃ (O X Y : SSet.{u}) (_ : O.Quasicategory) (_ : X.Quasicategory) (_ : Y.Quasicategory)
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O), isInfinityOperad O r ∧
      isOperadCocartesianFibration r p ∧ isOperadCocartesianFibration r q ∧
      ∃ (F : X ⟶ Y) (h : F ≫ q = p), isOperadMap (p ≫ r) (q ≫ r) F ∧
        ¬categoricalEquivalences F ∧ categoricalEquivalences (underlying r F h) ∧
        ∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = one → categoricalEquivalences (onFiber F h T)

end HASpec
