module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter5.FactorizationLocalization
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite
  SSet
open HigherToposTheory (AdjunctionUnitTransformation IsCocartesianEdge IsEquivalenceEdge
  IsQuasicategoryLeftAdjoint IsQuillenAdjunction MarkedSSet MarkedSSetOver SmallQuasicategory
  SmallSimplicialCategory bifibrantSimplicialCategory catInfinity catInfinitySimplicial
  coherentNerveVertexEquiv fullSubcategory isEquivalenceEdge_const nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv simplicialEnrichmentULift simplicialGeometricWeakEquivalences
  simplicialNerveFunctor simplicialULiftExpComparison)
open HigherToposTheory.MarkedCartesianExcellentModel (absoluteCartesianModelCategory)
open HigherToposTheory.MarkedSSet (SharpEnrichment ihomSubcomplex flatMapOver markedCore
  markedCoreMap sharpMapOver sharpMapOverComp sharpMapOverId sharpMapOverUnitEquiv
  sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.4.10. `pt` is the ∞-preoperad `{⟨1⟩}♭`, and `B` is `N(Fin∗)` with the
inert morphisms marked. The statement has the following parts.

The induced model structure. The functor `Φ` from the slice `Over pt` to marked simplicial sets
forgets the map to `pt`. It is an equivalence of categories.
* The model structure of the slice is given by the classes of `POp`. Under `Φ` its cofibrations,
  weak equivalences and fibrations are those of `absoluteCartesianModelCategory`. This is the
  library name for the marked model structure of HTT Proposition 3.1.3.7 over a point.
* A map `α : X ⟶ X'` is a cofibration if and only if it is a monomorphism of simplicial sets.
* `α` is a weak equivalence if and only if `Map(X', Y) ⟶ Map(X, Y)`, written `res α Y`, is a
  homotopy equivalence for all `Y = fib O p`. Here `p : O ⟶ N(Fin∗)` is an ∞-operad and `fib O p` is
  the fiber product of `O♮` and `pt` over `B`. An `n`-simplex of `Map(X, Y)` is a map
  `X × (Δⁿ)♯ ⟶ Y`.
* The same holds with all `Y = eqv C`. This is an ∞-category `C` with its equivalences marked.
* `Y` is isomorphic to some `fib O p` if and only if it is isomorphic to some `eqv C`. The source
  derives one direction from Proposition 2.4.1.5. The construction there gives an ∞-operad only if
  `C` has finite products, and even then its fiber over `⟨1⟩` is only equivalent to `C`. The claim
  holds up to isomorphism for every `C`, and it is stated in this form.
* The coherent nerve of the bifibrant marked simplicial sets is equivalent to `catInfinity`. The
  equivalence is the nerve of a simplicial functor. It sends `C` to `eqv C`, and on mapping spaces
  it is the identity on maps `C × Δⁿ ⟶ D`.

The functors `F` and `G`. `F` sends a marked simplicial set `X` to `X` with the constant map to
`⟨1⟩`.
* For `X` over `pt` the object `F (Φ X)` is `X` without its map to `pt`. So `F` is the composite in
  the source.
* `F` is left Quillen. Its right adjoint `G` sends `X` to the fiber product of `X` and `pt` over
  `B`. The projection to `X` is the counit.

The underlying ∞-categories. The simplicial category `OpΔ` of 2.1.4.1 has the ∞-operads as objects.
Its mapping space from `P` to `Q` is `Map(P♮, Q♮)` in `POp`. An `n`-simplex is a map `P × Δⁿ ⟶ Q`
over `N(Fin∗)` whose vertices are ∞-operad maps and whose edges are equivalences. `Op` is its
simplicial nerve. The mapping spaces are lifted to the universe `u + 1`, in which the type of
∞-operads lives. `inc P Q` is the inclusion of `Map(P♮, Q♮)` into the simplicial set of all maps
from `P` to `Q`. The ∞-category `catInfinity` of small ∞-categories is the one of HTT Definition
3.0.0.1.
* `Map(P♮, Q♮)` is the largest Kan complex in the ∞-category `Alg P Q` of Definition 2.1.2.7, and
  the functor `P ↦ P♮` identifies `Op` with the coherent nerve of the bifibrant objects of `POp`.
* `U P` is the simplicial set `G (P♮)`. It is the fiber of `P` over `⟨1⟩`, which is the underlying
  ∞-category of `P`, and exactly its equivalences are marked in `G (P♮)`.
* `g : Op ⟶ catInfinity` is the nerve of a simplicial functor that sends `P` to `U P`. On mapping
  spaces it is given by restriction to the fibers, and the equation for `k` determines it.
* `g` has a left adjoint. Let `f` be a left adjoint with unit `η`. For every ∞-category `C` the unit
  `C ⟶ g (f C)` corresponds under `F ⊣ G` to a weak equivalence from `F (eqv C)` to `(f C)♮`. So
  `f C` is a fibrant replacement of `F (eqv C)`. The unit also determines `f` on maps, so `f` is the
  functor induced by `F`.

The model structure `M` is the one of Proposition 2.1.4.6. It is given here by its cofibrations (C),
written `isC`, and its weak equivalences (W), written `isW`. These two classes determine it. The
mapping spaces in (W) are those of the simplicial category of Remark 2.1.4.4. The library notion
`simplicialGeometricWeakEquivalences` consists of the maps whose geometric realization is a weak
homotopy equivalence.

`POp` is the category of ∞-preoperads as in Definition 2.1.4.2. It is the full subcategory of
`MarkedSSetOver N(Fin∗)` on the objects whose marked edges have inert image. `natural O p` is the
∞-preoperad `O♮` of Notation 2.1.4.5. The three conditions of an ∞-operad are written out as in
Definition 2.1.1.10. Condition (2) is asked for every choice of coCartesian lifts of the maps `ρⁱ`.
Inert edges are written out as in Definition 2.1.2.3. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f`
is the edge of `N(Fin∗)` given by `f`. -/
def operadicSliceModelStructure : Prop :=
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
  let pt : POp :=
    ⟨MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0])
        (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))), by
      rintro _ ⟨x, rfl⟩
      exact ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, (Equiv.eq_symm_apply _).2
        (ComposableArrows.ext₁ rfl rfl rfl), fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩⟩
  let Fun {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) : SSet.{u} :=
    overMappingSpace (Over.mk a) (Over.mk p)
  let map {P X S : SSet.{u}} {a : P ⟶ S} {p : X ⟶ S} (F : (Fun a p) _⦋0⦌) : P ⟶ X :=
    (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) F).left
  let Alg {P X : SSet.{u}} (s : P ⟶ FinitePointed.nerve.{u}) (q : X ⟶ FinitePointed.nerve.{u}) :
      (Fun s q).Subcomplex :=
    fullSubcategory (Fun s q) fun F ↦ isOperadMap s q (map (HomotopyCategory.objEquiv F))
  let B : MarkedSSet.{u} :=
    { obj := FinitePointed.nerve.{u}
      marked := {e | ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ inert f}
      const_mem := fun x ↦ ⟨x.obj 0, x.obj 0, 𝟙 _,
        (Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
          ((x.map_id 0).trans (Category.comp_id _).symm)),
        fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩ }
  let toB (X : POp) : X.obj.left ⟶ B := ⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩
  let Φ : Over pt ⥤ MarkedSSet.{u} := Over.forget pt ⋙ isPreoperad.ι ⋙ Over.forget _
  let Map (X Y : MarkedSSet.{u}) : SSet.{u} := markedCore ((ihom X).obj Y)
  let res {X X' : MarkedSSet.{u}} (α : X ⟶ X') (Y : MarkedSSet.{u}) : Map X' Y ⟶ Map X Y :=
    markedCoreMap ((pre α).app Y)
  let fib (O : SSet.{u}) (p : O ⟶ FinitePointed.nerve.{u}) : MarkedSSet.{u} :=
    pullback (toB (natural O p)) (toB pt)
  let eqv (C : SSet.{u}) [C.Quasicategory] : MarkedSSet.{u} :=
    { obj := C
      marked := {e | IsEquivalenceEdge e}
      const_mem := fun x ↦ isEquivalenceEdge_const x }
  let F : MarkedSSet.{u} ⥤ POp :=
    { obj := fun X ↦ ⟨MarkedSSetOver.mk X (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))),
        fun _ _ ↦ ⟨FinitePointed.obj 1, FinitePointed.obj 1, 𝟙 _, (Equiv.eq_symm_apply _).2
          (ComposableArrows.ext₁ rfl rfl rfl), fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩⟩
      map := fun α ↦ ObjectProperty.homMk (Over.homMk α (MarkedSSet.hom_ext rfl)) }
  let Operads : Type (u + 1) :=
    {P : Σ X : SSet.{u}, X ⟶ FinitePointed.nerve.{u} //
      ∃ _ : P.1.Quasicategory, isInfinityOperad P.1 P.2}
  letI (P : Operads) : P.1.1.Quasicategory := P.2.choose
  let nat (P : Operads) : POp := natural P.1.1 P.1.2
  letI : EnrichedCategory SSet.{u} Operads :=
    { Hom := fun P Q ↦ nat P ⟶[SSet.{u}] nat Q
      id := fun P ↦ eId SSet.{u} (nat P)
      comp := fun P Q R ↦ eComp SSet.{u} (nat P) (nat Q) (nat R)
      id_comp := fun P Q ↦ e_id_comp SSet.{u} (nat P) (nat Q)
      comp_id := fun P Q ↦ e_comp_id SSet.{u} (nat P) (nat Q)
      assoc := fun P Q R S ↦ e_assoc SSet.{u} (nat P) (nat Q) (nat R) (nat S) }
  let OpΔ : SmallSimplicialCategory.{u + 1} := simplicialEnrichmentULift.{u, u + 1} Operads
  let Op : SSet.{u + 1} := simplicialNerveFunctor.obj OpΔ
  let L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}
  let inc (P Q : Operads) : (P ⟶[SSet.{u}] Q) ⟶ (ihom P.1.1).obj Q.1.1 :=
    (sharpMapOver (nat P).obj (nat Q).obj).ι ≫ (flatMapOver (nat P).obj (nat Q).obj).ι ≫
      (ihomSubcomplex (nat P).obj.left (nat Q).obj.left).ι
  letI : EnrichedCategory SSet.{u} MarkedSSet.{u} :=
    inferInstanceAs (EnrichedCategory SSet.{u} SharpEnrichment.{u})
  letI := absoluteCartesianModelCategory.{u}
  letI (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2
  let MarkedΔ : SmallSimplicialCategory.{u + 1} :=
    bifibrantSimplicialCategory.{u, u + 1, u, 0} MarkedSSet.{u}
  let incM (X Y : MarkedSSet.{u}) : Map X Y ⟶ (ihom X.obj).obj Y.obj :=
    (markedCore ((ihom X).obj Y)).ι ≫ (ihomSubcomplex X Y).ι
  ∃ M : ModelCategory POp,
    (letI := M;
      (∀ ⦃X Y : POp⦄ (f : X ⟶ Y), Cofibration f ↔ isC f) ∧
      ∀ ⦃X Y : POp⦄ (f : X ⟶ Y), WeakEquivalence f ↔ isW f) ∧
    letI := M
    -- the slice and the induced model structure
    Φ.IsEquivalence ∧
    (∀ ⦃X Y : Over pt⦄ (f : X ⟶ Y), (Cofibration f.left ↔ Cofibration (Φ.map f)) ∧
      (WeakEquivalence f.left ↔ WeakEquivalence (Φ.map f)) ∧
      (Fibration f.left ↔ Fibration (Φ.map f))) ∧
    (∀ ⦃X X' : MarkedSSet.{u}⦄ (α : X ⟶ X'), (Cofibration α ↔ Mono α.hom) ∧
      (WeakEquivalence α ↔ ∀ (O : SSet.{u}) [O.Quasicategory] (p : O ⟶ FinitePointed.nerve.{u}),
        isInfinityOperad O p → HasSimplicialHomotopyInverse (res α (fib O p))) ∧
      (WeakEquivalence α ↔ ∀ (C : SSet.{u}) [C.Quasicategory],
        HasSimplicialHomotopyInverse (res α (eqv C)))) ∧
    (∀ Y : MarkedSSet.{u},
      (∃ (O : SSet.{u}) (_ : O.Quasicategory) (p : O ⟶ FinitePointed.nerve.{u}),
        isInfinityOperad O p ∧ Nonempty (Y ≅ fib O p)) ↔
      ∃ (C : SSet.{u}) (_ : C.Quasicategory), Nonempty (Y ≅ eqv C)) ∧
    -- the underlying ∞-category of marked simplicial sets
    (∃ b : ∀ C : SmallQuasicategory.{u}, IsCofibrant (eqv C.1) ∧ IsFibrant (eqv C.1),
      let β (C : SmallQuasicategory.{u}) : MarkedΔ := ⟨⟨eqv C.1, b C⟩⟩
      ∃ (l : ∀ C D : SmallQuasicategory.{u}, (C ⟶[SSet.{u + 1}] D) ⟶ (β C ⟶[SSet.{u + 1}] β D))
        (h₁ : ∀ C, eId SSet.{u + 1} C ≫ l C C = eId SSet.{u + 1} (β C))
        (h₂ : ∀ C D E, eComp SSet.{u + 1} C D E ≫ l C E =
          (l C D ⊗ₘ l D E) ≫ eComp SSet.{u + 1} (β C) (β D) (β E)),
        (∀ C D, l C D ≫ L.map (incM (eqv C.1) (eqv D.1)) ≫
          simplicialULiftExpComparison.{u, u + 1} C.1 D.1 = catInfinity.homInclusion C D) ∧
        IsCategoricalEquivalence (simplicialNerveFunctor.map
          (⟨β, l, h₁, h₂⟩ : catInfinitySimplicial.{u} ⟶ MarkedΔ))) ∧
    -- the functors F and G
    (∀ X : Over pt, ∃ e : F.obj (Φ.obj X) ≅ X.left, e.hom.hom.left = 𝟙 _) ∧
    ∃ (G : POp ⥤ MarkedSSet.{u}) (adj : F ⊣ G), IsQuillenAdjunction adj ∧
      (∀ X : POp, ∃ s : G.obj X ⟶ pt.obj.left,
        IsPullback (adj.counit.app X).hom.left s (toB X) (toB pt)) ∧
      -- the ∞-category of ∞-operads
      (∀ P Q : Operads, ∃ θ : (P ⟶[SSet.{u}] Q) ≅ (equivalenceCore (Alg P.1.2 Q.1.2) : SSet.{u}),
        θ.hom ≫ (equivalenceCore (Alg P.1.2 Q.1.2)).ι ≫ (Alg P.1.2 Q.1.2).ι ≫
          pullback.fst _ _ = inc P Q) ∧
      (∃ b : ∀ P : Operads, IsCofibrant (nat P) ∧ IsFibrant (nat P),
        IsCategoricalEquivalence (simplicialNerveFunctor.map
          (⟨fun P ↦ ⟨⟨nat P, b P⟩⟩, fun _ _ ↦ 𝟙 _, fun _ ↦ Category.comp_id _,
            fun _ _ _ ↦ (Category.comp_id _).trans
              ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm⟩ :
              OpΔ ⟶ bifibrantSimplicialCategory.{u, u + 1, u, 0} POp))) ∧
      -- the functor g and its left adjoint f
      ∃ q : ∀ P : Operads, (G.obj (nat P)).obj.Quasicategory,
        let U (P : Operads) : SmallQuasicategory.{u} := ⟨(G.obj (nat P)).obj, q P⟩
        let j (P : Operads) : (U P).1 ⟶ P.1.1 := (adj.counit.app (nat P)).hom.left.hom
        (∀ P, G.obj (nat P) = eqv (U P).1 ∧ ∃ s, IsPullback (j P) s P.1.2
          (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1)) : (Δ[0] : SSet.{u}) ⟶ _)) ∧
        ∃ (k : ∀ P Q : OpΔ, (P ⟶[SSet.{u + 1}] Q) ⟶ (U P ⟶[SSet.{u + 1}] U Q))
          (h₁ : ∀ P, eId SSet.{u + 1} P ≫ k P P = eId SSet.{u + 1} (U P))
          (h₂ : ∀ P Q R, eComp SSet.{u + 1} P Q R ≫ k P R =
            (k P Q ⊗ₘ k Q R) ≫ eComp SSet.{u + 1} (U P) (U Q) (U R)),
          (∀ P Q : Operads, k P Q ≫ catInfinity.homInclusion (U P) (U Q) ≫
              (ihom (L.obj (U P).1)).map (L.map (j Q)) =
            L.map (inc P Q) ≫ simplicialULiftExpComparison.{u, u + 1} P.1.1 Q.1.1 ≫
              (pre (L.map (j P))).app (L.obj Q.1.1)) ∧
          let g : Op ⟶ catInfinity.{u} :=
            simplicialNerveFunctor.map (⟨U, k, h₁, h₂⟩ : OpΔ ⟶ catInfinitySimplicial.{u})
          (∃ f : catInfinity.{u} ⟶ Op, IsQuasicategoryLeftAdjoint f g) ∧
          ∀ (f : catInfinity.{u} ⟶ Op) (η : AdjunctionUnitTransformation f g), η.IsUnit →
            ∀ x : catInfinity.{u} _⦋0⦌,
              let C : SmallQuasicategory.{u} := catInfinity.vertexEquiv x
              let P : Operads := coherentNerveVertexEquiv OpΔ (f.app (op ⦋0⦌) x)
              ∃ w : F.obj (eqv C.1) ⟶ nat P, WeakEquivalence w ∧
                SSet.yonedaEquiv.symm (η.component x).edge =
                  ((catInfinity.edgeEquiv C (U P)).symm (adj.homEquiv _ _ w).hom).val

end HASpec
