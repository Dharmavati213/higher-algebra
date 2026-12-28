module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.2.1.2. Let `q : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category, that
is, a coCartesian fibration of ∞-operads over the commutative ∞-operad. Its underlying ∞-category
`C` is the fiber over `⟨1⟩`. Let `P` be a full subcategory of `C` that is stable under equivalence.
Then `P` satisfies the hypothesis of Proposition 2.2.1.1 if and only if it contains the unit object
and is closed under the tensor product.

The hypothesis is `stable (𝟙 _) q (objects P)`, written as in 2.2.1.1. For every multimorphism `f`
of `N(Fin∗)` the functor `⊗_f` of Remark 2.1.2.16 carries families of objects of `P` to objects of
`P`. The multimorphisms are the maps `⟨n⟩ ⟶ ⟨1⟩` for all `n` that send only the basepoint to the
basepoint.

* A unit object `u` is the target of a `q`-coCartesian edge over the map `⟨0⟩ ⟶ ⟨1⟩`.
* A tensor product `G : C ⊗ C ⟶ C` is the functor of Remark 2.1.2.16 for the active map `⟨2⟩ ⟶ ⟨1⟩`.
  Here `C ⊗ C` is the product of simplicial sets.
* Both are determined up to equivalence. The equivalence is stated for every choice of `u` and `G`.
  The statement also says that such `u` and `G` exist.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Edges are maps `Δ[1] ⟶ X`, and
`nerveEdge f` is the edge of `N(Fin∗)` given by `f`. The assumption that `X` is a quasicategory is
automatic for a coCartesian fibration. -/
def symmetricMonoidalSubcategory : Prop :=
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
  let objects {X S : SSet.{u}} {p : X ⟶ S} {T : S _⦋0⦌}
      (P : ObjectProperty (fiber p T).HomotopyCategory) (x : X _⦋0⦌) : Prop :=
    ∃ c : (fiber p T) _⦋0⦌, (inc p T).app (op ⦋0⦌) c = x ∧ P (HomotopyCategory.mk c)
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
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
  ∀ (X : SSet.{u}) [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}),
    isOperadCocartesianFibration (𝟙 _) q →
      let C : SSet.{u} := fiber q one
      let isUnit (u : C _⦋0⦌) : Prop :=
        ∃ (v : X _⦋0⦌) (e : Edge v ((inc q one).app (op ⦋0⦌) u)),
          q.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (β (FinitePointed.obj 0)) ∧
            IsCocartesianEdge q (SSet.yonedaEquiv.symm e.edge)
      let isProduct (G : C ⊗ C ⟶ C) : Prop :=
        let two : FinitePointed.{u} := FinitePointed.obj 2
        isTensor q (T' := fun _ ↦ one) (fun i ↦ nerve.edgeMk (ρ two i)) (nerve.edgeMk (β two))
          (lift (Pi.π (fun _ ↦ C) ⟨0⟩) (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ G)
      (∃ u, isUnit u) ∧ (∃ G, isProduct G) ∧ ∀ u G, isUnit u → isProduct G →
        ∀ P : ObjectProperty C.HomotopyCategory, P.IsClosedUnderIsomorphisms →
          (stable (𝟙 _) q (objects P) ↔ P (HomotopyCategory.mk u) ∧
            ∀ x y : C _⦋0⦌, P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y) →
              P (HomotopyCategory.mk (G.app (op ⦋0⦌) (x, y))))

end HASpec
