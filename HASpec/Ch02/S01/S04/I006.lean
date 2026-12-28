module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.ProperModelCategories
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge IsCombinatorialModelCategory IsLeftProper
  IsSimplicialModelCategory MarkedSSet MarkedSSetOver nerveEdge simplicialGeometricWeakEquivalences)
open HigherToposTheory.MarkedSSet (sharpMapOver sharpMapOverComp sharpMapOverId
  sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 2.1.4.6. The category `POp` of ∞-preoperads has a model structure
`M` with the following properties.
* (C) A morphism is a cofibration if and only if the map of underlying simplicial sets is a
  monomorphism. This is `isC`.
* (W) A morphism `f : X ⟶ Y` is a weak equivalence if and only if for every ∞-operad `O` the map
  `Map(Y, O♮) ⟶ Map(X, O♮)` induced by `f` is a weak homotopy equivalence. This is `isW`.
* `M` is left proper and combinatorial. It is a simplicial model structure for the simplicial
  category of Remark 2.1.4.4, which is the instance of `EnrichedOrdinaryCategory SSet` below.
* Let `O` be an ∞-operad. A morphism `α : X ⟶ O♮` is a fibration if and only if there are an
  ∞-operad `C`, a fibration of ∞-operads `F : C ⟶ O` and an isomorphism `X ≅ C♮` such that `α` is
  the isomorphism followed by `F`.
* An object `X` is fibrant if and only if it is isomorphic to `C♮` for some ∞-operad `C`.

The last clause is printed as the case `O = N(Fin∗)` of the clause before. The statement also says
that `N(Fin∗)` with the identity is an ∞-operad and that `N(Fin∗)♮` is a terminal object. The source
says that (C) and (W) characterize the model structure. So every model structure with these
cofibrations and weak equivalences is equal to `M`.

The source says that `α` is induced by an equivalence of `X` with `C♮`, and that a fibrant object
has the form `C♮`. Both are read as isomorphisms of ∞-preoperads. A weaker reading would make the
clauses false, since an object that is only weakly equivalent to a fibrant object need not be
fibrant.

All simplicial sets, the ∞-operads in (W) and the generating sets of the combinatorial model
structure lie in one universe `u`. The library notion `simplicialGeometricWeakEquivalences` consists
of the maps whose geometric realization is a weak homotopy equivalence. `POp` is the full
subcategory of `MarkedSSetOver N(Fin∗)` on the objects whose marked edges have inert image, as in
Definition 2.1.4.2, and `natural O p` is the ∞-preoperad `O♮` of Notation 2.1.4.5.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Inert edges are written out as in
Definition 2.1.2.3, and maps and fibrations of ∞-operads as in Definitions 2.1.2.7 and 2.1.2.10.
Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f` is the edge of `N(Fin∗)` given by `f`. -/
def preoperadModelStructure : Prop :=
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
  let isOperadFibration {X Y : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})
      (q : Y ⟶ FinitePointed.nerve.{u}) (F : X ⟶ Y) : Prop :=
    isOperadMap p q F ∧ IsCategoricalFibration F
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let POp := isPreoperad.FullSubcategory
  let natural (X : SSet.{u}) (p : X ⟶ FinitePointed.nerve.{u}) : POp :=
    ⟨MarkedSSetOver.mk (MarkedSSet.ofEdges X {e | inertEdge p e}) p, by
      rintro _ (h | ⟨x, rfl⟩)
      · exact h.1
      · exact ⟨(p.app _ x).obj 0, (p.app _ x).obj 0, 𝟙 _, (SSet.const_comp x p).trans
          ((Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
            (((p.app _ x).map_id 0).trans (Category.comp_id _).symm))),
          fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩⟩
  letI : EnrichedOrdinaryCategory SSet.{u} POp :=
    { Hom := fun X Y ↦ sharpMapOver X.obj Y.obj
      id := fun X ↦ sharpMapOverId X.obj
      comp := fun X Y Z ↦ sharpMapOverComp X.obj Y.obj Z.obj
      id_comp := fun X Y ↦ e_id_comp SSet.{u} X.obj Y.obj
      comp_id := fun X Y ↦ e_comp_id SSet.{u} X.obj Y.obj
      assoc := fun W X Y Z ↦ e_assoc SSet.{u} W.obj X.obj Y.obj Z.obj
      homEquiv := fun {X Y} ↦
        isPreoperad.fullyFaithfulι.homEquiv.trans (sharpMapOverUnitEquiv X.obj Y.obj)
      homEquiv_id := fun X ↦ sharpMapOverUnitEquiv_id X.obj
      homEquiv_comp := fun f g ↦ sharpMapOverUnitEquiv_comp f.hom g.hom }
  let isC {X Y : POp} (f : X ⟶ Y) : Prop := Mono f.hom.left.hom
  let isW {X Y : POp} (f : X ⟶ Y) : Prop :=
    ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}), isInfinityOperad O p →
      simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{u} f (natural O p))
  ∃ M : ModelCategory POp,
    (letI := M;
      (∀ ⦃X Y : POp⦄ (f : X ⟶ Y), Cofibration f ↔ isC f) ∧
      (∀ ⦃X Y : POp⦄ (f : X ⟶ Y), WeakEquivalence f ↔ isW f) ∧
      IsLeftProper POp ∧ IsCombinatorialModelCategory.{u} POp ∧ IsSimplicialModelCategory.{u} POp ∧
      (∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
        isInfinityOperad O p → ∀ (X : POp) (α : X ⟶ natural O p), Fibration α ↔
          ∃ (C : SSet.{u}) (_ : C.Quasicategory) (q : C ⟶ FinitePointed.nerve.{u}) (F : C ⟶ O)
            (e : X ≅ natural C q), isInfinityOperad C q ∧ isOperadFibration q p F ∧
              α.hom.left.hom = e.hom.hom.left.hom ≫ F) ∧
      ∀ X : POp, IsFibrant X ↔ ∃ (C : SSet.{u}) (_ : C.Quasicategory)
        (q : C ⟶ FinitePointed.nerve.{u}), isInfinityOperad C q ∧ Nonempty (X ≅ natural C q)) ∧
    (isInfinityOperad FinitePointed.nerve.{u} (𝟙 _) ∧
      Nonempty (IsTerminal (natural FinitePointed.nerve.{u} (𝟙 _)))) ∧
    ∀ M' : ModelCategory POp,
      (letI := M';
        (∀ ⦃X Y : POp⦄ (f : X ⟶ Y), Cofibration f ↔ isC f) ∧
        ∀ ⦃X Y : POp⦄ (f : X ⟶ Y), WeakEquivalence f ↔ isW f) → M' = M

end HASpec
