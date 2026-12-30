module

public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.SimplicialFactorizations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HASpec

/-- Higher Algebra, Lemma 2.4.4.5, p. 306. On the join of the n-simplex with the finite
discrete set S, only the restrictions to the last cone must be cocartesian fibrations
with the product condition of Lemma 2.4.4.4. The original maps are inner fibrations.

For each base, Fun₀ is the full subcategory cut out by preservation of cocartesian
edges after restriction to the last cone. This is the pullback along the full inclusion
of Lemma 2.4.4.4, since membership of every simplex is checked at its vertices. The
strict triangle through the boundary specifies the same last cone on both bases.
Restriction to the boundary join is a trivial Kan fibration. -/
def cocartesianBoundaryRestriction : Prop :=
  ∀ (I : Type u) [Finite I],
    let S : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj I
    let L := simplicialLeftCone S
    let j : S ⟶ L := simplicialLeftConeDiagram.app S
    let v : L _⦋0⦌ := simplicialLeftConeVertex S
    let leg (s : S _⦋0⦌) := j.app (op ⦋0⦌) s
    let pt (x : L _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ L := SSet.const x
    let fiber {X : SSet.{u}} (p : X ⟶ L) (x : L _⦋0⦌) := pullback p (pt x)
    let productCondition {X : SSet.{u}} (p : X ⟶ L) : Prop :=
      IsCocartesianFibration p ∧
        ∃ T : ∀ s, fiber p v ⟶ fiber p (leg s),
          (∀ s, ∃ (e : (Δ[1] : SSet.{u}) ⟶ L) (a : (Δ[1] : SSet.{u}) ⊗ fiber p v ⟶ X),
            e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v ∧
            e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = leg s ∧
            a ≫ p = fst _ _ ≫ e ∧
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ a =
              pullback.fst p (pt v) ∧
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ a =
              T s ≫ pullback.fst p (pt (leg s)) ∧
            ∀ x : (fiber p v) _⦋0⦌,
              IsCocartesianEdge p (lift (𝟙 _) (SSet.const x) ≫ a)) ∧
          categoricalEquivalences (Pi.lift T)
    let Fun {A X Y : SSet.{u}} (p : X ⟶ A) (q : Y ⟶ A) :=
      overMappingSpace (Over.mk p) (Over.mk q)
    let map {A X Y : SSet.{u}} {p : X ⟶ A} {q : Y ⟶ A} (f : (Fun p q) _⦋0⦌) : X ⟶ Y :=
      (overMappingSpaceVertexEquiv (Over.mk p) (Over.mk q) f).left
    let Fun₀ {A X Y : SSet.{u}} (p : X ⟶ A) (q : Y ⟶ A) (w : L ⟶ A) :=
      fullSubcategory (Fun p q) fun f ↦
        ∃ r : pullback p w ⟶ pullback q w,
          r ≫ pullback.fst q w = pullback.fst p w ≫ map (HomotopyCategory.objEquiv f) ∧
          r ≫ pullback.snd q w = pullback.snd p w ∧
          ∀ e, IsCocartesianEdge (pullback.snd p w) e →
            IsCocartesianEdge (pullback.snd q w) (e ≫ r)
    ∀ (n : ℕ), 0 < n →
      let B := simplicialJoin (Δ[n] : SSet.{u}) S
      let A := simplicialJoin (∂Δ[n] : SSet.{u}) S
      let last : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
      let l : L ⟶ B := simplicialJoinBifunctor.map (last ×ₘ 𝟙 S)
      let b : A ⟶ B := simplicialJoinBifunctor.map ((boundary n).ι ×ₘ 𝟙 S)
      ∀ (X Y : SSet.{u}) (p : X ⟶ B) (q : Y ⟶ B),
        innerFibrations p → innerFibrations q →
        productCondition (pullback.snd p l) → productCondition (pullback.snd q l) →
        ∃ w : L ⟶ A, w ≫ b = l ∧
          ∃ θ : (Fun₀ p q l : SSet.{u}) ⟶
              (Fun₀ (pullback.snd p b) (pullback.snd q b) w : SSet.{u}),
            θ ≫ (Fun₀ (pullback.snd p b) (pullback.snd q b) w).ι ≫ pullback.fst _ _ ≫
              (ihom (pullback p b)).map (pullback.fst q b) =
              (Fun₀ p q l).ι ≫ pullback.fst _ _ ≫ (pre (pullback.fst p b)).app Y ∧
            trivialKanFibrations θ

end HASpec
