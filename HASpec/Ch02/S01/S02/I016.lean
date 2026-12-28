module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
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

/-- Higher Algebra, Remark 2.1.2.16. Let `r : O ⟶ N(Fin∗)` be an ∞-operad and let `p : X ⟶ O` be a
coCartesian fibration of ∞-operads. Let `T` be the sum of a sequence `T₁, …, Tₙ` of objects of `O`
over `⟨1⟩`. A multimorphism from the sequence to `U` is an edge `f : T ⟶ U` over the map
`β : ⟨n⟩ ⟶ ⟨1⟩` that sends every ordinary element to the ordinary element. There are three claims.
* The functors attached to the inert edges `gᵢ : T ⟶ Tᵢ` form an equivalence from the fiber `X_T`
  to the product of the fibers `X_{Tᵢ}`.
* Every `f` has a tensor functor `G`, from the product of the `X_{Tᵢ}` to `X_U`. This is `⊗_f` in
  the source. It is determined by the condition that the composite of `G` with the equivalence of
  the first claim is the functor `X_T ⟶ X_U` attached to `f`, up to equivalence. This is
  `isTensor g f G`.
* `G` is well defined up to equivalence. It does not depend on the choice of the functors of fibers,
  of `f` within its homotopy class, or of the sum `T`. The data for two sums `S` and `T` are
  compared by an edge `k : S ⟶ T` that is compatible with the edges to the `Tᵢ` and to `U`. For
  `S = T` and `k` the identity this is the comparison of two choices for homotopic edges. An
  edge `k` that is compatible with the edges to the `Tᵢ` exists and is an equivalence by Remark
  2.1.1.15. Compatibility with the edges to `U` is an assumption. It says that the two multimorphisms
  correspond under `k`. Replacing the `Tᵢ` or `U` by equivalent objects is not compared.

The first claim is condition (b) of Proposition 2.1.2.12. It is repeated because the source prints
it and because it makes `⊗_f` meaningful. The other two claims are what the remark adds. The source
does not say on which choices the functor may depend, and the third claim is our reading.

`isSum` is as in Remark 2.1.1.15. Fibers are strict pullbacks. `induced g F` says that `F` is the
end of a natural family of `p`-coCartesian edges over `g`, as in 2.1.2.12. Two functors are
equivalent when they are equivalent objects of the functor ∞-category (`AreHomotopic`). The source
has a second name for the fiber when `T` lies over `⟨1⟩`. This is only notation.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. The assumption that `X` is a
quasicategory is automatic for a coCartesian fibration. -/
def monoidalOperations : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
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
      let isSum {N : FinitePointed.{u}} (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T : O _⦋0⦌)
          (g : ∀ i, Edge T (T' i)) : Prop :=
        r.app (op ⦋0⦌) T = ComposableArrows.mk₀ N ∧
          ∀ i, r.app (op ⦋1⦌) (g i).edge = ComposableArrows.mk₁ (ρ N i) ∧
            IsCocartesianEdge r (SSet.yonedaEquiv.symm (g i).edge)
      let multimorphism (N : FinitePointed.{u}) {T U : O _⦋0⦌} (f : Edge T U) : Prop :=
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N)
      let fiber (T : O _⦋0⦌) : SSet.{u} := pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ O)
      let induced {T T' : O _⦋0⦌} (g : Edge T T') (F : fiber T ⟶ fiber T') : Prop :=
        ∃ H : fiber T ⊗ Δ[1] ⟶ X,
          ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
          H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
          ∀ c : (fiber T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
      let isTensor {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌}
          (g : ∀ i, Edge T (T' i)) (f : Edge T U) (G : (∏ᶜ fun i ↦ fiber (T' i)) ⟶ fiber U) :
          Prop :=
        ∃ (F : ∀ i, fiber T ⟶ fiber (T' i)) (L : fiber T ⟶ fiber U),
          (∀ i, induced (g i) (F i)) ∧ induced f L ∧ AreHomotopic (Pi.lift F ≫ G) L
      (∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T : O _⦋0⦌)
        (g : ∀ i, Edge T (T' i)), isSum T' T g →
          (∀ F : ∀ i, fiber T ⟶ fiber (T' i), (∀ i, induced (g i) (F i)) →
            categoricalEquivalences (Pi.lift F)) ∧
          ∀ (U : O _⦋0⦌) (f : Edge T U), multimorphism N f → ∃ G, isTensor g f G) ∧
      ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (S T U : O _⦋0⦌)
        (g : ∀ i, Edge S (T' i)) (h : ∀ i, Edge T (T' i)) (f : Edge S U) (f' : Edge T U)
        (k : Edge S T), isSum T' S g → isSum T' T h → multimorphism N f → multimorphism N f' →
          (∀ i, Nonempty (Edge.CompStruct k (h i) (g i))) → Nonempty (Edge.CompStruct k f' f) →
            ∀ G G', isTensor g f G → isTensor h f' G' → AreHomotopic G G'

end HASpec
