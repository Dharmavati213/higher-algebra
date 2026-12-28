module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration
  IsQuasicategoryLeftAdjoint fullSubcategory nerveEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.2.1.1, with the unnumbered text before it.

Let `q : X ⟶ N(Fin∗)` be an ∞-operad. Its underlying ∞-category is the fiber over `⟨1⟩`. A full
subcategory of it that is stable under equivalence is given by a property `P` of its objects that is
closed under isomorphisms in the homotopy category. `sums q (objects P)` is the full subcategory
`D⊗` of `X` on the sums `D₁ ⊕ ⋯ ⊕ Dₙ` of objects with `P`. A sum of `z₁, …, zₙ` is an object over
`⟨n⟩` with coCartesian edges to the `zᵢ` over the maps `ρⁱ`, as in Remark 2.1.1.15. The first clause
says that `D⊗` is an ∞-operad and that its inclusion is a map of ∞-operads. It also says that the
objects of `D⊗` over `⟨1⟩` are the ones with `P`. This is an added check.

For the proposition let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a coCartesian fibration of
∞-operads. For an object `T` of `O` over `⟨1⟩`, `part p (objects P) T` is the full subcategory `D_T`
of the fiber `X_T`. The hypothesis is `stable r p (objects P)`. For every multimorphism `f` in `O`
from `T₁, …, Tₙ` to `U`, the functor `⊗_f` from the product of the `X_{Tᵢ}` to `X_U` carries the
product of the `D_{Tᵢ}` into `D_U`. The functor `⊗_f` is the one of Remark 2.1.2.16, and `isTensor`
is the condition that fixes it up to equivalence. The hypothesis is asked for one choice of `⊗_f`.
The second clause says that this is the same as asking it for all choices. This is an added check.

The conclusions are as follows.
1. The restriction of `p` to `D⊗` is a coCartesian fibration of ∞-operads.
2. The inclusion of `D⊗` in `X` is an `O`-monoidal functor.
3. Suppose that each inclusion of `D_T` in `X_T`, for `T` over `⟨1⟩`, has a right adjoint. Then
   there are a functor `L : X ⟶ D⊗` over `O` and a natural transformation `α` from `L` to the
   identity that exhibits `L` as a colocalization functor, and `p` sends each `α(x)` to a degenerate
   edge.
4. Under the hypothesis of (3), such an `L` is a map of ∞-operads. This is stated for every `L` and
   `α` as in (3).

The source refers to HTT 5.2.7.4 for the words "exhibits `L` as a colocalization functor". That
proposition is about localizations, and the dual is meant. `colocalization` contains the dual
condition, which says that `L(α(x))` and `α(L(x))` are equivalences for all `x`. It also says that
`L` is right adjoint to the inclusion, and that each `α(x)` has the universal property. That is,
composition with `α(x)` is a homotopy equivalence `Map(d, L x) ⟶ Map(d, x)` for all `d` in `D⊗`. So
`α` is the counit.

The clause for (3) also says that `α` is a natural transformation over `O`. This is stronger than
the printed claim on the edges `α(x)`. The proof in the source gives it, and Remark 2.2.1.5 needs
it.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. The assumption that `X` is a quasicategory is automatic for a coCartesian fibration. -/
def operadFullSubcategory : Prop :=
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
  let objects {X S : SSet.{u}} {p : X ⟶ S} {T : S _⦋0⦌}
      (P : ObjectProperty (fiber p T).HomotopyCategory) (x : X _⦋0⦌) : Prop :=
    ∃ c : (fiber p T) _⦋0⦌, (inc p T).app (op ⦋0⦌) c = x ∧ P (HomotopyCategory.mk c)
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let sums {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) (D : X _⦋0⦌ → Prop) : X.Subcomplex :=
    fullSubcategory X fun x ↦ ∃ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌)
      (e : ∀ i, Edge (HomotopyCategory.objEquiv x) (z i)), isSum q z _ e ∧ ∀ i, D (z i)
  let part {X O : SSet.{u}} (p : X ⟶ O) (D : X _⦋0⦌ → Prop) (T : O _⦋0⦌) :
      ObjectProperty (fiber p T).HomotopyCategory :=
    fun c ↦ D ((inc p T).app (op ⦋0⦌) (HomotopyCategory.objEquiv c))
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
  let carries {X O : SSet.{u}} {p : X ⟶ O} (A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory)
      {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌}
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∀ c : (∏ᶜ fun i ↦ fiber p (T' i)) _⦋0⦌,
      (∀ i, A (T' i) (HomotopyCategory.mk ((Pi.π (fun i ↦ fiber p (T' i)) i).app (op ⦋0⦌) c))) →
        A U (HomotopyCategory.mk (G.app (op ⦋0⦌) c))
  let stable {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (D : X _⦋0⦌ → Prop) : Prop :=
    forTensor r p fun G ↦ carries (part p D) G
  let component {X Y : SSet.{u}} {F G : X ⟶ Y} (α : SSet.Homotopy F G) (x : X _⦋0⦌) :
      Edge (F.app (op ⦋0⦌) x) (G.app (op ⦋0⦌) x) :=
    Edge.ofSimplicialObjectHomotopy α.toSimplicialObjectHomotopy x
  let colocalizing {X : SSet.{u}} [X.Quasicategory] (D : X.Subcomplex) {d x : X _⦋0⦌}
      (e : Edge d x) : Prop :=
    d ∈ D.obj (op ⦋0⦌) ∧ ∀ d' ∈ D.obj (op ⦋0⦌),
      HasSimplicialHomotopyInverse (rightMappingSpacePostcompose d' e)
  (∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}), isInfinityOperad X q →
    ∀ P : ObjectProperty (fiber q one).HomotopyCategory, P.IsClosedUnderIsomorphisms →
      let D : X.Subcomplex := sums q (objects P)
      (∃ _ : (D : SSet.{u}).Quasicategory, isInfinityOperad D (D.ι ≫ q)) ∧
        isOperadMap (D.ι ≫ q) q D.ι ∧
        ∀ c : (fiber q one) _⦋0⦌,
          (inc q one).app (op ⦋0⦌) c ∈ D.obj (op ⦋0⦌) ↔ P (HomotopyCategory.mk c)) ∧
  ∀ (O X : SSet.{u}) [O.Quasicategory] [X.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (p : X ⟶ O), isInfinityOperad O r → isOperadCocartesianFibration r p →
    ∀ P : ObjectProperty (fiber (p ≫ r) one).HomotopyCategory, P.IsClosedUnderIsomorphisms →
      let D : X.Subcomplex := sums (p ≫ r) (objects P)
      (stable r p (objects P) ↔ ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌)
        (T U : O _⦋0⦌) (g : ∀ i, Edge T (T' i)) (f : Edge T U), isSum r T' T g →
          r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) →
            ∀ G, isTensor p g f G → carries (part p (objects P)) G) ∧
      (stable r p (objects P) →
        (∃ _ : (D : SSet.{u}).Quasicategory, isOperadCocartesianFibration r (D.ι ≫ p)) ∧
        isMonoidal r (D.ι ≫ p) p D.ι ∧
        ((∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = one →
            ∃ R, IsQuasicategoryLeftAdjoint (fullSubcategory _ (part p (objects P) T)).ι R) →
          let colocalization (L : X ⟶ D) (α : SSet.Homotopy (L ≫ D.ι) (𝟙 X)) : Prop :=
            L ≫ D.ι ≫ p = p ∧
            (∀ x : X _⦋0⦌, p.app (op ⦋1⦌) (component α x).edge =
              (Edge.id (p.app (op ⦋0⦌) x)).edge) ∧
            IsQuasicategoryLeftAdjoint D.ι L ∧ (∀ x : X _⦋0⦌, colocalizing D (component α x)) ∧
            ∀ x : X _⦋0⦌, IsIso (HomotopyCategory.homMk ((component α x).map (L ≫ D.ι))) ∧
              IsIso (HomotopyCategory.homMk (component α ((L ≫ D.ι).app (op ⦋0⦌) x)))
          (∃ (L : X ⟶ D) (α : SSet.Homotopy (L ≫ D.ι) (𝟙 X)), colocalization L α ∧
            α.h ≫ p = fst _ _ ≫ p) ∧
          ∀ (L : X ⟶ D) (α : SSet.Homotopy (L ≫ D.ι) (𝟙 X)), colocalization L α →
            isOperadMap (p ≫ r) (D.ι ≫ p ≫ r) L))

end HASpec
