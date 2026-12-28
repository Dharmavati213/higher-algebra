module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter1.MappingSpaces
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
  IsQuasicategoryLeftAdjoint SimplicialMap.IsFullyFaithful fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.2.1.5, with the unnumbered text after it on the converse of Proposition
2.2.1.1.

Let `p : X ⟶ O`, `P` and `D⊗ = sums (p ≫ r) (objects P)` be as in Proposition 2.2.1.1, and suppose
that each inclusion of `D_T` in `X_T` has a right adjoint. Let `L` and `α` be as in part (3) of the
proposition. So `L : X ⟶ D⊗` is a functor over `O`, and `α` is a transformation over `O` from `L` to
the identity with the universal property of a colocalization. `Alg r p` is the ∞-category
`Alg_{/O}(X)` of Definition 2.1.3.1, whose objects are the sections of `p` that are maps of
∞-operads. `toFun` is its inclusion in `Fun(O, X)`. The first clause makes these claims.
* Composition with the inclusion of `D⊗` in `X` gives a map `i : Alg_{/O}(D) ⟶ Alg_{/O}(X)`. It is a
  monomorphism and fully faithful.
* Composition with `L` gives a map `f` in the other direction, and `f` is right adjoint to `i`.
* Composition with `α` gives a transformation `ε` from `f ≫ i` to the identity. Its components are
  the maps `f(A) ⟶ A` of the source. They have the universal property of the counit.
* Let `T` be an object of `O` over `⟨1⟩`. Let `θ` be evaluation at `T`, and let `θ'` be its
  restriction to `Alg_{/O}(D)`, with values in `D_T`. Let `R : X_T ⟶ D_T` be any right adjoint of
  the inclusion, with counit `δ`. For every algebra `A` there is an equivalence `k` from `θ(f(A))`
  to `R(θ(A))` such that `k` followed by `δ` is `θ(ε_A)`. Every edge `k'` with this property is
  homotopic to `k`. So the map `θ(f(A)) ⟶ θ(A)` determines the equivalence.

The 2-simplex `σ` expresses that `k` followed by `δ` is `θ(ε_A)`. A transformation `δ` is the counit
of `R` when all its components have the universal property. The statement says that such a `δ`
exists for every right adjoint `R`.

The second clause is the converse of Proposition 2.2.1.1. Let `F : Y ⟶ X` be a fully faithful
`O`-monoidal functor between `O`-monoidal ∞-categories. Then its essential image in the underlying
∞-category of `X` is stable under the operations of Remark 2.1.2.16. The third clause says that this
can fail if `F` is still fully faithful but only a map of ∞-operads over `O`. It asks for one
example. The source then turns to a general class of such examples, the compatible localizations of
Definition 2.2.1.6 and Proposition 2.2.1.9. One example has as `O` the ∞-operad `E₀` of Example
2.1.1.19, where an `O`-monoidal ∞-category amounts to an ∞-category with a chosen object. Take for
`X` the ordered set `0 < 1` with chosen object `0`, and for `Y` the part `1` with chosen object `1`.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by
`f`. The assumption that `X` is a quasicategory is automatic for a coCartesian fibration. -/
def colocalizationAlgebras : Prop :=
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
  let Alg {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) :
      (overMappingSpace (Over.mk (𝟙 O)) (Over.mk p)).Subcomplex :=
    fullSubcategory _ fun F ↦ isOperadMap r (p ≫ r)
      (overMappingSpaceVertexEquiv (Over.mk (𝟙 O)) (Over.mk p) (HomotopyCategory.objEquiv F)).left
  let toFun {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) :
      (Alg r p : SSet.{u}) ⟶ (ihom O).obj X :=
    (Alg r p).ι ≫ pullback.fst _ _
  let eval {O : SSet.{u}} (T : O _⦋0⦌) (X : SSet.{u}) : (ihom O).obj X ⟶ X :=
    lift (SSet.const T) (𝟙 _) ≫ (ihom.ev O).app X
  let onFiber {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (F : Y ⟶ X) (h : F ≫ p = q) (T : S _⦋0⦌) :
      fiber q T ⟶ fiber p T :=
    pullback.lift (pullback.fst _ _ ≫ F) (pullback.snd _ _)
      (by rw [Category.assoc, h, pullback.condition])
  let image {X Y O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) {p : X ⟶ O} {q : Y ⟶ O}
      (F : Y ⟶ X) (h : F ≫ p = q) : ObjectProperty (fiber (p ≫ r) one).HomotopyCategory :=
    (mapHomotopyCategory (onFiber F (by rw [← Category.assoc, h] : F ≫ p ≫ r = q ≫ r) one)).essImage
  (∀ (O X : SSet.{u}) [O.Quasicategory] [X.Quasicategory] (r : O ⟶ FinitePointed.nerve.{u})
    (p : X ⟶ O), isInfinityOperad O r → isOperadCocartesianFibration r p →
    ∀ P : ObjectProperty (fiber (p ≫ r) one).HomotopyCategory, P.IsClosedUnderIsomorphisms →
      stable r p (objects P) →
      let D : X.Subcomplex := sums (p ≫ r) (objects P)
      let fiberD (T : O _⦋0⦌) : (fiber p T).Subcomplex :=
        fullSubcategory (fiber p T) (part p (objects P) T)
      (∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = one → ∃ R, IsQuasicategoryLeftAdjoint (fiberD T).ι R) →
      ∀ (L : X ⟶ D) (α : SSet.Homotopy (L ≫ D.ι) (𝟙 X)), L ≫ D.ι ≫ p = p →
        α.h ≫ p = fst _ _ ≫ p → (∀ x : X _⦋0⦌, colocalizing D (component α x)) →
        ∃ _ : (Alg r p : SSet.{u}).Quasicategory,
        ∃ (i : (Alg r (D.ι ≫ p) : SSet.{u}) ⟶ Alg r p) (f : (Alg r p : SSet.{u}) ⟶ Alg r (D.ι ≫ p))
          (ε : SSet.Homotopy (f ≫ i) (𝟙 (Alg r p : SSet.{u}))),
          i ≫ toFun r p = toFun r (D.ι ≫ p) ≫ (ihom O).map D.ι ∧
          Mono i ∧ SimplicialMap.IsFullyFaithful i ∧
          f ≫ toFun r (D.ι ≫ p) = toFun r p ≫ (ihom O).map L ∧
          MonoidalClosed.uncurry (ε.h ≫ toFun r p) =
            (α_ O _ Δ[1]).inv ≫ MonoidalClosed.uncurry (toFun r p) ▷ Δ[1] ≫ α.h ∧
          IsQuasicategoryLeftAdjoint i f ∧
          (∀ (B : (Alg r (D.ι ≫ p) : SSet.{u}) _⦋0⦌) (A : (Alg r p : SSet.{u}) _⦋0⦌),
            HasSimplicialHomotopyInverse
              (rightMappingSpacePostcompose (i.app (op ⦋0⦌) B) (component ε A))) ∧
          ∀ T : O _⦋0⦌, r.app (op ⦋0⦌) T = one → ∃ _ : (fiber p T).Quasicategory,
            ∃ (θ : (Alg r p : SSet.{u}) ⟶ fiber p T)
              (θ' : (Alg r (D.ι ≫ p) : SSet.{u}) ⟶ fiberD T),
              θ ≫ inc p T = toFun r p ≫ eval T X ∧ θ' ≫ (fiberD T).ι = i ≫ θ ∧
              ∀ R : fiber p T ⟶ fiberD T, IsQuasicategoryLeftAdjoint (fiberD T).ι R →
                let counit (δ : SSet.Homotopy (R ≫ (fiberD T).ι) (𝟙 _)) : Prop :=
                  ∀ c, colocalizing (fiberD T) (component δ c)
                (∃ δ, counit δ) ∧ ∀ δ, counit δ → ∀ A : (Alg r p : SSet.{u}) _⦋0⦌,
                  let liftsCounit (k : Edge (θ'.app (op ⦋0⦌) (f.app (op ⦋0⦌) A))
                      (R.app (op ⦋0⦌) (θ.app (op ⦋0⦌) A))) : Prop :=
                    ∃ σ : (Δ[2] : SSet.{u}) ⟶ fiber p T,
                      stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm k.edge ≫ (fiberD T).ι ∧
                      stdSimplex.δ 0 ≫ σ =
                        SSet.yonedaEquiv.symm (component δ (θ.app (op ⦋0⦌) A)).edge ∧
                      stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm (component ε A).edge ≫ θ
                  ∃ k, liftsCounit k ∧ IsIso (HomotopyCategory.homMk k) ∧
                    ∀ k', liftsCounit k' → HomotopyCategory.homMk k' = HomotopyCategory.homMk k) ∧
  (∀ (O X Y : SSet.{u}) [O.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O), isInfinityOperad O r →
      isOperadCocartesianFibration r p → isOperadCocartesianFibration r q →
      ∀ (F : Y ⟶ X) (h : F ≫ p = q), isMonoidal r q p F → SimplicialMap.IsFullyFaithful F →
        stable r p (objects (image r F h))) ∧
  ∃ (O X Y : SSet.{u}) (_ : O.Quasicategory) (_ : X.Quasicategory) (_ : Y.Quasicategory)
    (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) (q : Y ⟶ O), isInfinityOperad O r ∧
      isOperadCocartesianFibration r p ∧ isOperadCocartesianFibration r q ∧
      ∃ (F : Y ⟶ X) (h : F ≫ p = q), isOperadMap (q ≫ r) (p ≫ r) F ∧
        SimplicialMap.IsFullyFaithful F ∧ ¬stable r p (objects (image r F h))

end HASpec
