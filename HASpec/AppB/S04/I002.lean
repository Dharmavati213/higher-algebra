module

public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter2.CartesianFiberSequences
public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherAlgebra
open HigherToposTheory (IsCartesianFibration IsCocartesianEdge IsCocartesianFibration
  IsEquivalenceEdge IsLocallyCartesianEdge IsQuillenAdjunction MarkedSSet simplicialLeftCone
  simplicialLeftConeFunctor)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Theorem B.4.2 (pp. 1508–1509). Let `π : K ⟶ C` and `π' : K ⟶ C'` be maps
of marked simplicial sets, with categorical patterns on the underlying ∞-categories of `C` and
`C'`. Under the eight conditions below, marked pullback along `π` followed by postcomposition
with `π'` is left Quillen.

The condition `flat` uses the inner horn test on each 2-simplex of `C` from Definitions B.3.1 and
B.3.8. Closure of a marking under composition means that a triangle whose edges 01 and 12 are
marked has marked edge 02. In (6), a target diagram is identified with the composite of the
section by an isomorphism of the indexing simplicial sets inducing the identification of cones.
In (7), taking the first edge of the triangle to be an identity gives the stated consequence
for locally Cartesian edges, since `π` preserves marked edges.

The model structures are supplied with the cofibration and fibrant-object characterizations of
Theorem B.0.20. They are on `MarkedOver`, as in the statement of B.0.20. The equivalences
`MarkedOver.toOver` express the composite on the slices of marked simplicial sets. The source and
target diagrams and their index sets are taken in the universe of the simplicial sets, as in
B.0.20. -/
def markedCorrespondenceLeftQuillen : Prop :=
  let compositionClosed (B : MarkedSSet.{u}) : Prop :=
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ B.obj,
      stdSimplex.δ (2 : Fin 3) ≫ σ ∈ B.marked →
      stdSimplex.δ (0 : Fin 3) ≫ σ ∈ B.marked →
      stdSimplex.δ (1 : Fin 3) ≫ σ ∈ B.marked
  let flat {X S : SSet.{u}} (f : X ⟶ S) : Prop :=
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ S,
      let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := (horn 2 (1 : Fin 3)).ι
      SSet.categoricalEquivalences (pullback.lift (f := f) (g := σ) (pullback.fst f (i ≫ σ))
        (pullback.snd f (i ≫ σ) ≫ i) (by rw [Category.assoc, pullback.condition]))
  let characterized {B : MarkedSSet.{u}} (T : Set ((Δ[2] : SSet.{u}) ⟶ B.obj))
      {A : Type u} {D : A → SSet.{u}} (d : ∀ a, simplicialLeftCone (D a) ⟶ B.obj)
      (model : ModelCategory (MarkedOver B.marked)) : Prop :=
    letI := model
    (∀ ⦃X Y : MarkedOver B.marked⦄ (f : X ⟶ Y), Cofibration f ↔ Mono f.hom.left.hom) ∧
      ∀ X : MarkedOver B.marked, IsFibrant X ↔ IsPatternFibered B.marked T d X.obj
  ∀ (C C' K : MarkedSSet.{u}) (_ : C.obj.Quasicategory) (_ : C'.obj.Quasicategory)
    (T : Set ((Δ[2] : SSet.{u}) ⟶ C.obj)) (T' : Set ((Δ[2] : SSet.{u}) ⟶ C'.obj))
    (A A' : Type u) (D : A → SSet.{u}) (D' : A' → SSet.{u})
    (d : ∀ a, simplicialLeftCone (D a) ⟶ C.obj)
    (d' : ∀ b, simplicialLeftCone (D' b) ⟶ C'.obj),
    IsCategoricalPattern C.obj C.marked T D d →
    IsCategoricalPattern C'.obj C'.marked T' D' d' →
    ∀ (π : K ⟶ C) (π' : K ⟶ C'),
    -- (1) Flat categorical fibration.
    IsCategoricalFibration π.hom → flat π.hom →
    -- (2) Equivalence and composition closure of the source and middle markings.
    (∀ e, IsEquivalenceEdge e → e ∈ C.marked) → compositionClosed C →
    (∀ e, IsEquivalenceEdge e → e ∈ K.marked) → compositionClosed K →
    -- (3) Transport of the chosen triangles and the condition on the first edge.
    (∀ σ, σ ≫ π.hom ∈ T → σ ≫ π'.hom ∈ T') →
    (∀ σ, IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) → σ ∈ T) →
    -- (4) Cartesian fibrations over the source marked edges.
    (∀ e ∈ C.marked, IsCartesianFibration (pullback.snd π.hom e)) →
    -- (5) The source diagram shapes and their pullback projections.
    (∀ a, (D a).Quasicategory ∧ IsCocartesianFibration (pullback.snd π.hom (d a))) →
    -- (6) Images of coCartesian sections are target diagrams.
    (∀ a (s : simplicialLeftCone (D a) ⟶ pullback π.hom (d a)),
      s ≫ pullback.snd π.hom (d a) = 𝟙 _ →
      (∀ e, IsCocartesianEdge (pullback.snd π.hom (d a)) (e ≫ s)) →
      ∃ (b : A') (i : D a ≅ D' b),
        s ≫ pullback.fst π.hom (d a) ≫ π'.hom = (simplicialLeftConeFunctor.mapIso i).hom ≫ d' b) →
    -- (7) Marking in a triangle with locally Cartesian edge 12.
    (∀ σ : (Δ[2] : SSet.{u}) ⟶ K.obj,
      let f := stdSimplex.δ (2 : Fin 3) ≫ σ
      let g := stdSimplex.δ (0 : Fin 3) ≫ σ
      let h := stdSimplex.δ (1 : Fin 3) ≫ σ
      IsLocallyCartesianEdge π.hom g → g ≫ π.hom ∈ C.marked → IsEquivalenceEdge (f ≫ π.hom) →
        (f ∈ K.marked ↔ h ∈ K.marked)) →
    -- (8) Marking in a triangle with coCartesian edge 01 over a source diagram.
    (∀ a (σ : (Δ[2] : SSet.{u}) ⟶ pullback π.hom (d a)),
      let f := stdSimplex.δ (2 : Fin 3) ≫ σ
      let g := stdSimplex.δ (0 : Fin 3) ≫ σ
      let h := stdSimplex.δ (1 : Fin 3) ≫ σ
      IsCocartesianEdge (pullback.snd π.hom (d a)) f →
      IsEquivalenceEdge (g ≫ pullback.snd π.hom (d a)) →
        (g ≫ pullback.fst π.hom (d a) ∈ K.marked ↔ h ≫ pullback.fst π.hom (d a) ∈ K.marked)) →
    ∀ (sourceModel : ModelCategory (MarkedOver C.marked))
      (targetModel : ModelCategory (MarkedOver C'.marked)),
      characterized T d sourceModel → characterized T' d' targetModel →
    letI := sourceModel
    letI := targetModel
    letI := MarkedOver.toOver_isEquivalence C'
    let F := MarkedOver.toOver C ⋙ Over.pullback π ⋙ Over.map π' ⋙
      (MarkedOver.toOver C').asEquivalence.inverse
    ∃ (G : MarkedOver C'.marked ⥤ MarkedOver C.marked) (adj : F ⊣ G), IsQuillenAdjunction adj

end HASpec
