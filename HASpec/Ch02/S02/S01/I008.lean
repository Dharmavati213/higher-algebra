module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge
  IsLocalizationEndofunctor IsPullbackSquare IsPushoutSquare IsQuasicategoryLeftAdjoint
  essentialImageProperty fullSubcategory nerveEdge squareShapeVertex)
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge squareTopEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed IsZero
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.2.1.8. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` be
a coCartesian fibration of ∞-operads. For every object `T` of `O` over `⟨1⟩` the fiber `X_T` is
stable with a t-structure whose classes are `A T` and `B T`. Every functor `⊗_f` is exact in each
variable and sends families of objects of the classes `A Tᵢ` to objects of `A U`. This is
`compatibleT`, the hypothesis of Example 2.2.1.3. `connective` is the full subcategory of that
example, on the objects `x` such that every inert edge from `x` to an object over `⟨1⟩` ends in one
of the classes `A T`.

* `connective ⟶ O` is a coCartesian fibration of ∞-operads. This is recalled in the source.
* Let `n` be an integer. For every `T` over `⟨1⟩` there is a truncation functor `τ≤n` of `X_T` that
  restricts to a functor from `(X_T)≥0` to itself. Here `(X_T)≥0` is the fiber of `connective` over
  `T`. `truncation` says that a functor is such a restriction.
* A restricted functor is a localization functor. Its essential image consists of the objects of
  `(X_T)≥0` that lie in `(X_T)≤n`.
* A family of such functors is compatible with the `O`-monoidal structure of `connective`, in the
  sense of Definition 2.2.1.6.

The source does not say which `n` are meant. The statement is for every integer. For `n < 0` the
functor `τ≤n` is zero on `(X_T)≥0`, so every map is a local equivalence and there is no condition.

`τ≤n` is any left adjoint of the inclusion of `(X_T)≤n` in `X_T`, as in 1.2.1.7. `IsTStructure P Q`
says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`, written directly on
`C` as in 1.2.1.9, and `shift Q n` is `C≤n`. `Stable` lists the conditions of 1.1.1.9. `exactInEach`
says that the functor is exact when all variables but one are fixed.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. The assumption that `X` is a
quasicategory is automatic for a coCartesian fibration. -/
def truncationsCompatible : Prop :=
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
  let carries {X O : SSet.{u}} {p : X ⟶ O} (A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory)
      {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌}
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∀ c : (∏ᶜ fun i ↦ fiber p (T' i)) _⦋0⦌,
      (∀ i, A (T' i) (HomotopyCategory.mk ((Pi.π (fun i ↦ fiber p (T' i)) i).app (op ⦋0⦌) c))) →
        A U (HomotopyCategory.mk (G.app (op ⦋0⦌) c))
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
  let compatibleT {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (A B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) : Prop :=
    (∀ T, r.app (op ⦋0⦌) T = one → Stable (fiber p T) ∧ IsTStructure (A T) (B T)) ∧
      (forTensor r p fun G ↦ exactInEach G) ∧ forTensor r p fun G ↦ carries A G
  let onFiber {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : Y ⟶ X) (h : F ≫ p = q) (T : S _⦋0⦌) :
      fiber q T ⟶ fiber p T :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, h, pullback.condition])
  let connective {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) : X.Subcomplex :=
    fullSubcategory X fun x ↦ ∀ (y : X _⦋0⦌) (e : Edge (HomotopyCategory.objEquiv x) y),
      inertEdge (p ≫ r) (SSet.yonedaEquiv.symm e.edge) →
        ∀ (T : O _⦋0⦌) (c : (fiber p T) _⦋0⦌), r.app (op ⦋0⦌) T = one →
          (inc p T).app (op ⦋0⦌) c = y → A T (HomotopyCategory.mk c)
  let truncation {X O : SSet.{u}} {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
      {A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory}
      (B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) (n : ℤ) (T : O _⦋0⦌)
      (τ : fiber ((connective r p A).ι ≫ p) T ⟶ fiber ((connective r p A).ι ≫ p) T) : Prop :=
    let below : (fiber p T).Subcomplex := fullSubcategory (fiber p T) (shift (B T) n)
    ∃ t : fiber p T ⟶ below, IsQuasicategoryLeftAdjoint t below.ι ∧
      τ ≫ onFiber (connective r p A).ι rfl T = onFiber (connective r p A).ι rfl T ≫ t ≫ below.ι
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
  ∀ (O X : SSet.{u}) [O.Quasicategory] [X.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (p : X ⟶ O), isInfinityOperad O r → isOperadCocartesianFibration r p →
    ∀ A B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory, compatibleT r p A B →
      let i : (connective r p A : SSet.{u}) ⟶ X := (connective r p A).ι
      (∃ _ : (connective r p A : SSet.{u}).Quasicategory, isOperadCocartesianFibration r (i ≫ p)) ∧
      ∀ n : ℤ,
        (∀ T, r.app (op ⦋0⦌) T = one → ∃ τ, truncation (r := r) (A := A) B n T τ) ∧
        ∀ τ : ∀ T, fiber (i ≫ p) T ⟶ fiber (i ≫ p) T,
          (∀ T, r.app (op ⦋0⦌) T = one → truncation (r := r) (A := A) B n T (τ T)) →
            (∀ T, r.app (op ⦋0⦌) T = one → IsLocalizationEndofunctor (τ T) ∧
              ∀ c, essentialImageProperty (τ T) (HomotopyCategory.mk c) ↔ shift (B T) n
                (HomotopyCategory.mk ((onFiber (p := p) i rfl T).app (op ⦋0⦌) c))) ∧
            compatible r (i ≫ p) τ

end HASpec
