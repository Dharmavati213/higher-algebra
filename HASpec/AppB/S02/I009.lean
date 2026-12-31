module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
public import HigherToposTheory.Chapter3.MarkedLimits
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Comma.Over.Pullback

@[expose] public section

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open scoped Simplicial

universe u v w

namespace HASpec

/-- Higher Algebra, Proposition B.2.9 (pp. 1488–1489). A map of simplicial sets compatible with two
categorical patterns induces a left Quillen pushforward. Its right adjoint is pullback in marked
simplicial sets along the map of the two bases with their pattern markings.

The marked map `f` carries the source marked edges into the target marked edges. It also sends
distinguished triangles to distinguished triangles, and the composite of each source cone with
`f.hom` belongs to the target family, including its cone shape. The model structures on the two
full subcategories `over` are supplied with the underlying monomorphism and pattern-fibered object
characterizations of Theorem B.0.20. The index types may lie in independent universes. -/
def categoricalPatternPushforwardLeftQuillen : Prop :=
  let isPattern {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (conesRespectPattern : Prop) : Prop :=
    (∀ e, SSet.yonedaEquiv e ∈ S.degenerate 1 → e ∈ MS) ∧
    (∀ σ, SSet.yonedaEquiv σ ∈ S.degenerate 2 → σ ∈ T) ∧ conesRespectPattern
  let respects {S D : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (p : simplicialLeftCone D ⟶ S) : Prop :=
    (∀ e, e ≫ p ∈ MS) ∧ ∀ σ, σ ≫ p ∈ T
  let cocartesian {X S B : SSet.{u}} (f : X ⟶ S) (b : B ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X)
      (k : (Δ[1] : SSet.{u}) ⟶ B) : Prop :=
    ∃ eq : e ≫ f = k ≫ b, IsCocartesianEdge (pullback.snd f b) (pullback.lift e k eq)
  let limitClassified {D E : SSet.{u}} (q : E ⟶ simplicialLeftCone D) : Prop :=
    ∃ χ : simplicialLeftCone (SSet.uliftFunctor.{u + 1, u}.obj D) ⟶ catInfinity.{u},
      ClassifiesCocartesianFibration q ((uliftLeftConeIso.{u, u + 1} D).hom ≫ χ) ∧
        IsLimitDiagram χ
  let oneToFour {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S))
      (T : Set ((Δ[2] : SSet.{u}) ⟶ S)) (X : MarkedSSetOver S) : Prop :=
    let f := X.hom.hom
    InnerFibration f ∧
    (∀ e ∈ MS, IsCocartesianFibration (pullback.snd f e)) ∧
    (∀ e, e ∈ X.left.marked ↔ e ≫ f ∈ MS ∧ cocartesian f (e ≫ f) e (𝟙 _)) ∧
    ∀ e ∈ X.left.marked, ∀ σ ∈ T, e ≫ f = stdSimplex.δ (2 : Fin 3) ≫ σ →
      cocartesian f σ e (stdSimplex.δ (2 : Fin 3))
  let limitSections {X S D : SSet.{u}} (f : X ⟶ S) (p : simplicialLeftCone D ⟶ S) : Prop :=
    ∀ s : simplicialLeftCone D ⟶ X, s ≫ f = p → (∀ e, cocartesian f p (e ≫ s) e) →
      IsRelativeLimitDiagram f s
  let over {S : SSet.{u}} (MS : Set ((Δ[1] : SSet.{u}) ⟶ S)) : ObjectProperty (MarkedSSetOver S) :=
    fun X ↦ ∀ e ∈ X.left.marked, e ≫ X.hom.hom ∈ MS
  let toOver (B : MarkedSSet.{u}) : (over B.marked).FullSubcategory ⥤ Over B :=
    { obj := fun X ↦ Over.mk (⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩ : X.obj.left ⟶ B)
      map := fun g ↦ Over.homMk g.hom.left
        (MarkedSSet.hom_ext (congrArg (fun k ↦ k.hom) (Over.w g.hom))) }
  let fromOver (B : MarkedSSet.{u}) : Over B ⥤ (over B.marked).FullSubcategory :=
    { obj := fun X ↦ ⟨MarkedSSetOver.mk X.left X.hom.hom, fun _ he ↦ X.hom.map_mem he⟩
      map := fun {X Y} g ↦ ObjectProperty.homMk (Over.homMk g.left (by
        apply MarkedSSet.hom_ext
        change g.left.hom ≫ Y.hom.hom = X.hom.hom
        exact congrArg MarkedSSet.Hom.hom (Over.w g))) }
  let characterized {B : MarkedSSet.{u}} (T : Set ((Δ[2] : SSet.{u}) ⟶ B.obj))
      (coneConditions : MarkedSSetOver B.obj → Prop)
      (model : ModelCategory (over B.marked).FullSubcategory) : Prop :=
    letI := model
    (∀ ⦃X Y : (over B.marked).FullSubcategory⦄ (g : X ⟶ Y), Cofibration g ↔ Mono g.hom.left.hom) ∧
      ∀ X : (over B.marked).FullSubcategory, IsFibrant X ↔
        oneToFour B.marked T X.obj ∧ coneConditions X.obj
  ∀ (B B' : MarkedSSet.{u}) (T : Set ((Δ[2] : SSet.{u}) ⟶ B.obj))
    (T' : Set ((Δ[2] : SSet.{u}) ⟶ B'.obj)) (A : Type v) (A' : Type w)
    (K : A → SSet.{u}) (L : A' → SSet.{u})
    (p : ∀ α, simplicialLeftCone (K α) ⟶ B.obj)
    (q : ∀ β, simplicialLeftCone (L β) ⟶ B'.obj),
    isPattern B.marked T (∀ α, respects B.marked T (p α)) →
    isPattern B'.marked T' (∀ β, respects B'.marked T' (q β)) →
    ∀ (f : B ⟶ B'),
      (∀ σ ∈ T, σ ≫ f.hom ∈ T') →
      (∀ α, (⟨K α, p α ≫ f.hom⟩ : Σ J : SSet.{u}, simplicialLeftCone J ⟶ B'.obj) ∈
        Set.range (fun β ↦ ⟨L β, q β⟩)) →
      ∀ (sourceModel : ModelCategory (over B.marked).FullSubcategory)
        (targetModel : ModelCategory (over B'.marked).FullSubcategory),
        characterized T (fun X ↦ (∀ α, limitClassified (pullback.snd X.hom.hom (p α))) ∧
          ∀ α, limitSections X.hom.hom (p α)) sourceModel →
        characterized T' (fun X ↦ (∀ β, limitClassified (pullback.snd X.hom.hom (q β))) ∧
          ∀ β, limitSections X.hom.hom (q β)) targetModel →
        letI := sourceModel
        letI := targetModel
        let F := toOver B ⋙ Over.map f ⋙ fromOver B'
        let G := toOver B' ⋙ Over.pullback f ⋙ fromOver B
        ∃ adj : F ⊣ G, IsQuillenAdjunction adj

end HASpec
