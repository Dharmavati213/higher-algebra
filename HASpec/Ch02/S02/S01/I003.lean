module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsPullbackSquare
  IsPushoutSquare fullSubcategory nerveEdge squareShapeVertex)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed IsZero
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Example 2.2.1.3. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and `p : X ⟶ O` a
coCartesian fibration of ∞-operads. Let `A T` and `B T` be classes of objects of the fiber `X_T`.
They are read as `(X_T)≥0` and `(X_T)≤0`, and only the objects `T` over `⟨1⟩` matter.
`compatible r p A B` lists the assumptions of the example.
* For every `T` over `⟨1⟩` the ∞-category `X_T` is stable, and `A T` and `B T` form a t-structure.
* For every multimorphism `f` of `O` the functor `⊗_f` of Remark 2.1.2.16 is exact in each variable.
* The t-structures are compatible with `p`. That is, `⊗_f` carries families of objects of the
  `(X_{Tᵢ})≥0` to objects of `(X_U)≥0`.
As in 2.2.1.1 each of the last two is asked for one choice of `⊗_f`, which is determined up to
equivalence.

`connective` is the full subcategory `X≥0` of the source. An object `x` belongs to it if for every
inert edge `x ⟶ y` with `y` in a fiber `X_T`, for `T` over `⟨1⟩`, the object `y` is in `(X_T)≥0`.
The conclusion is the first clause. The map `X≥0 ⟶ O` is a coCartesian fibration of ∞-operads.

The source says that this follows from Proposition 2.2.1.1. The other clauses state why the
proposition applies. Let `P` be the class of objects of the underlying ∞-category that lie in
`(X_T)≥0` for some `T`. Then `P` is closed under equivalence, it satisfies the hypothesis of
2.2.1.1, `X≥0` is the full subcategory of sums of objects of `P`, and the part of `P` in `X_T` is
`(X_T)≥0`. So the description of `X≥0` by inert edges agrees with the one in 2.2.1.1.

`Stable` lists the conditions of 1.1.1.9 and `IsTStructure` those of 1.2.1.4. `Exact` is the
definition before 1.1.4.1. `exactInEach G` says that `s ≫ G` is exact for every map `s` from one
factor to the product that is the identity in this factor and constant in the others.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. The assumption that `X` is a quasicategory is automatic for a coCartesian fibration. -/
def connectiveSubcategoryOperad : Prop :=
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
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (HomotopyCategory.mk (s 0)) ∧ HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (HomotopyCategory.mk (vertex σ 0 0)) ∧ shift Q (-1) (HomotopyCategory.mk (vertex σ 1 1))
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  let exactInEach {J : Type u} {C : J → SSet.{u}} {E : SSet.{u}} (G : ∏ᶜ C ⟶ E) : Prop :=
    ∀ (i : J) (s : C i ⟶ ∏ᶜ C), s ≫ Pi.π C i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ c, s ≫ Pi.π C j = SSet.const c) → Exact (s ≫ G)
  let compatible {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (A B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) : Prop :=
    (∀ T, r.app (op ⦋0⦌) T = one → Stable (fiber p T) ∧ IsTStructure (A T) (B T)) ∧
      (forTensor r p fun G ↦ exactInEach G) ∧ forTensor r p fun G ↦ carries A G
  ∀ (O X : SSet.{u}) [O.Quasicategory] [X.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (p : X ⟶ O), isInfinityOperad O r → isOperadCocartesianFibration r p →
    ∀ A B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory, compatible r p A B →
      let connective : X.Subcomplex := fullSubcategory X fun x ↦
        ∀ (y : X _⦋0⦌) (e : Edge (HomotopyCategory.objEquiv x) y),
          inertEdge (p ≫ r) (SSet.yonedaEquiv.symm e.edge) →
            ∀ (T : O _⦋0⦌) (c : (fiber p T) _⦋0⦌), r.app (op ⦋0⦌) T = one →
              (inc p T).app (op ⦋0⦌) c = y → A T (HomotopyCategory.mk c)
      let P : ObjectProperty (fiber (p ≫ r) one).HomotopyCategory := fun c ↦
        ∃ T, r.app (op ⦋0⦌) T = one ∧
          objects (A T) ((inc (p ≫ r) one).app (op ⦋0⦌) (HomotopyCategory.objEquiv c))
      (∃ _ : (connective : SSet.{u}).Quasicategory,
        isOperadCocartesianFibration r (connective.ι ≫ p)) ∧
      P.IsClosedUnderIsomorphisms ∧ stable r p (objects P) ∧
      connective = sums (p ≫ r) (objects P) ∧
      ∀ T, r.app (op ⦋0⦌) T = one → part p (objects P) T = A T

end HASpec
