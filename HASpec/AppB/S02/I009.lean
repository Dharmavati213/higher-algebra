module

public import HigherAlgebra.MarkedSimplicialSet.CategoricalPattern
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter3.MarkedLimits
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section

open CategoryTheory HigherAlgebra HigherToposTheory HomotopicalAlgebra SSet
open scoped Simplicial

universe u v w

namespace HASpec

/-- Higher Algebra, Proposition B.2.9 (pp. 1488–1489). A map of simplicial sets compatible with two
categorical patterns induces a left Quillen pushforward. Its right adjoint is pullback in marked
simplicial sets along the map of the two bases with their pattern markings.

The marked map `f` carries the source marked edges into the target marked edges. It also sends
distinguished triangles to distinguished triangles, and the composite of each source cone with
`f.hom` belongs to the target family, including its cone shape. The model structures on the two
categories `MarkedOver` are characterized by the underlying monomorphisms and pattern-fibered
objects as in Theorem B.0.20. The index types may lie in independent universes. -/
def categoricalPatternPushforwardLeftQuillen : Prop :=
  let fromOver (B : MarkedSSet.{u}) : Over B ⥤ MarkedOver B.marked :=
    { obj := fun X ↦ ⟨MarkedSSetOver.mk X.left X.hom.hom, fun _ he ↦ X.hom.map_mem he⟩
      map := fun {X Y} g ↦ ObjectProperty.homMk (Over.homMk g.left (by
        apply MarkedSSet.hom_ext
        change g.left.hom ≫ Y.hom.hom = X.hom.hom
        exact congrArg MarkedSSet.Hom.hom (Over.w g))) }
  let characterized {B : MarkedSSet.{u}} (fibered : MarkedSSetOver B.obj → Prop)
      (model : ModelCategory (MarkedOver B.marked)) : Prop :=
    letI := model
    (∀ ⦃X Y : MarkedOver B.marked⦄ (g : X ⟶ Y), Cofibration g ↔ Mono g.hom.left.hom) ∧
      ∀ X : MarkedOver B.marked, IsFibrant X ↔ fibered X.obj
  ∀ (B B' : MarkedSSet.{u}) (T : Set ((Δ[2] : SSet.{u}) ⟶ B.obj))
    (T' : Set ((Δ[2] : SSet.{u}) ⟶ B'.obj)) (A : Type v) (A' : Type w)
    (K : A → SSet.{u}) (L : A' → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ B.obj)
    (q : ∀ β, simplicialLeftCone (L β) ⟶ B'.obj),
    IsCategoricalPattern B.obj B.marked T K p →
    IsCategoricalPattern B'.obj B'.marked T' L q →
    ∀ (f : B ⟶ B'),
      (∀ σ ∈ T, σ ≫ f.hom ∈ T') →
      (∀ α, (⟨K α, p α ≫ f.hom⟩ : Σ J : SSet.{u}, simplicialLeftCone J ⟶ B'.obj) ∈
        Set.range (fun β ↦ ⟨L β, q β⟩)) →
      ∀ (sourceModel : ModelCategory (MarkedOver B.marked))
        (targetModel : ModelCategory (MarkedOver B'.marked)),
        characterized (IsPatternFibered B.marked T p) sourceModel →
        characterized (IsPatternFibered B'.marked T' q) targetModel →
        letI := sourceModel
        letI := targetModel
        let F := MarkedOver.toOver B ⋙ Over.map f ⋙ fromOver B'
        let G := MarkedOver.toOver B' ⋙ Over.pullback f ⋙ fromOver B
        ∃ adj : F ⊣ G, IsQuillenAdjunction adj

end HASpec
