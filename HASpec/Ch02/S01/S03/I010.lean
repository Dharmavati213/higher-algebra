module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.SimplicialJoin
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration fullSubcategory nerveEdge
  overMappingSpace overMappingSpaceVertexEquiv simplicialJoinStdIso simplicialUndercategory
  simplicialUndercategoryHomEquiv simplicialUndercategoryProjection trivialKanFibrations)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.3.10. Let `q : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category, that
is, a coCartesian fibration of ∞-operads. Its underlying ∞-category `C` is the fiber over `⟨1⟩`.
`E₀` is the ∞-operad of Example 2.1.1.19 and `incl` is its inclusion into `N(Fin∗)`. `α` is the map
`⟨0⟩ ⟶ ⟨1⟩`.

The ∞-category of `E₀`-algebras of `C` is `Alg incl q`, the ∞-category of maps of ∞-operads `E₀ ⟶ X`
of Definition 2.1.2.7. By Remark 2.1.3.2 this is also Definition 2.1.3.1 for `E₀ ⟶ N(Fin∗)`. The
first claim says that it agrees with the reading in which `X` is first pulled back to `E₀`.
* The fiber product `T` of `X` and `E₀` is an ∞-operad, `T ⟶ E₀` is a fibration of ∞-operads, and
  `Alg incl q` is isomorphic to `Alg_{/E₀}(T)`, compatibly with the projection `T ⟶ X`.
* Restriction along `α` is a trivial Kan fibration `θ` from `Alg incl q` to
  `Fun_{N(Fin∗)}(Δ[1], X)`. This is Proposition 2.1.3.9 for `T`. The target is the simplicial set of
  edges of `X` over `α`.
* Let `one` be a unit object. This is the target of a `q`-coCartesian edge `e : v ⟶ one` over `α`,
  as in Remark 2.1.2.20. Then there is an equivalence `G` from the edges over `α` to the
  undercategory `C_{one/}`, and `θ ≫ G` is an equivalence from the `E₀`-algebras to `C_{one/}`.
* `θ ≫ G` sends an algebra `A` to an object under `one` whose target is the value `A(⟨1⟩)`. This
  holds as an equality of functors to `C`, written after the inclusion of `C` in `X`.
* The arrow `one ⟶ A(⟨1⟩)` in `C` that `G` attaches to an edge `f : x ⟶ y` over `α` is the unit map.
  Its composite with `e` agrees with the composite of `f` and an arrow `v ⟶ x` over the identity of
  `⟨0⟩`. The 2-simplices `σ` and `τ` with a common long edge say this. The arrow `v ⟶ x` exists and
  is unique up to homotopy, and it is an equivalence, because the fiber over `⟨0⟩` is contractible.

The source says that the two ∞-categories can be identified. The last three claims make precise
which equivalence is meant, and that an `E₀`-algebra is an object with a map from the unit and no
more.

`simplicialUndercategory` is the undercategory of HTT 1.2.9.5. An object of it is a map from the
join of two points, and `arrow` reads this map as an edge. `ev a Y` evaluates at the vertex `a`, and
the target of an edge is its value at the vertex `1` of `Δ[1]`.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of a nerve given by
`f`. The assumption that `X` is a quasicategory is automatic for a coCartesian fibration. -/
def unitalAlgebrasUnder : Prop :=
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
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let AlgOver {P X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (α : P ⟶ O) (p : X ⟶ O) :
      (Fun α p).Subcomplex :=
    fullSubcategory (Fun α p) fun F ↦
      isOperadMap (α ≫ r) (p ≫ r) (map (HomotopyCategory.objEquiv F))
  let ev {A : SSet.{u}} (a : A _⦋0⦌) (Y : SSet.{u}) : (ihom A).obj Y ⟶ Y :=
    lift (SSet.const a) (𝟙 _) ≫ (ihom.ev A).app Y
  let arrow {C : SSet.{u}} {c : C _⦋0⦌}
      (s : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      (Δ[1] : SSet.{u}) ⟶ C :=
    (simplicialJoinStdIso 0 0).inv ≫
      (simplicialUndercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm s)).val
  let W : MorphismProperty FinitePointed.{u} := fun M N f ↦
    ∀ (i : ULift.{u} (Fin N.arity)) (x y : Option (ULift.{u} (Fin M.arity))),
      f.toFun x = some i → f.toFun y = some i → x = y
  ∃ _ : W.IsMultiplicative,
    let E₀ : SSet.{u} := nerve (WideSubcategory W)
    let incl : E₀ ⟶ FinitePointed.nerve.{u} := nerveMap (wideSubcategoryInclusion W)
    ∀ (α : (⟨FinitePointed.obj 0⟩ : WideSubcategory W) ⟶ ⟨FinitePointed.obj 1⟩) (X : SSet.{u})
      [X.Quasicategory] (q : X ⟶ FinitePointed.nerve.{u}),
      isOperadCocartesianFibration (𝟙 _) q →
      let C : SSet.{u} := pullback q
        (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) : (Δ[0] : SSet.{u}) ⟶ _)
      let T : SSet.{u} := pullback q incl
      let t : T ⟶ E₀ := pullback.snd q incl
      let a : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u} := nerveEdge α ≫ incl
      ((∃ _ : T.Quasicategory, isInfinityOperad T (t ≫ incl)) ∧
        isOperadFibration (t ≫ incl) incl t ∧
        ∃ i : (Alg incl q : SSet.{u}) ≅ (AlgOver incl (𝟙 E₀) t : SSet.{u}),
          i.hom ≫ (AlgOver incl (𝟙 E₀) t).ι ≫ pullback.fst _ _ ≫
              (ihom E₀).map (pullback.fst q incl) = (Alg incl q).ι ≫ pullback.fst _ _) ∧
      ∃ θ : (Alg incl q : SSet.{u}) ⟶ Fun a q,
        θ ≫ pullback.fst _ _ = (Alg incl q).ι ≫ pullback.fst _ _ ≫ (pre (nerveEdge α)).app X ∧
        trivialKanFibrations θ ∧
        ∀ (one : C _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ X), e ≫ q = a → IsCocartesianEdge q e →
          stdSimplex.δ 0 ≫ e = SSet.const one ≫ pullback.fst _ _ →
          let under : SSet.{u} := simplicialUndercategory (SSet.const one : (Δ[0] : SSet.{u}) ⟶ C)
          let π : under ⟶ X := simplicialUndercategoryProjection _ ≫ pullback.fst _ _
          ∃ G : Fun a q ⟶ under, categoricalEquivalences G ∧ categoricalEquivalences (θ ≫ G) ∧
            G ≫ π = pullback.fst _ _ ≫ ev (stdSimplex.obj₀Equiv.symm 1) X ∧
            θ ≫ G ≫ π = (Alg incl q).ι ≫ pullback.fst _ _ ≫
              ev (ComposableArrows.mk₀ ⟨FinitePointed.obj 1⟩) X ∧
            ∀ f : (Fun a q) _⦋0⦌, ∃ σ τ : (Δ[2] : SSet.{u}) ⟶ X,
              stdSimplex.δ 0 ≫ σ = map f ∧ stdSimplex.δ 2 ≫ τ = e ∧
              stdSimplex.δ 0 ≫ τ = arrow (G.app (op ⦋0⦌) f) ≫ pullback.fst _ _ ∧
              stdSimplex.δ 1 ≫ σ = stdSimplex.δ 1 ≫ τ ∧
              stdSimplex.δ 2 ≫ σ ≫ q =
                SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 0))

end HASpec
