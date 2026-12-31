module

public import HASpec.Ch04.S05.S01.I003

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open HASpec.Ch04S05S01
open HigherToposTheory (fullSubcategory nerveEdge overMappingSpace overMappingSpaceVertexEquiv)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence IsCategoricalFibration)
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HASpec

/-! ### Modules in an ∞-category that is weakly enriched

The ∞-operads `LM^⊗ = lmNerve` and `Assoc^⊗ = assocNerve`, the inclusion
`assocToLMMap : Assoc^⊗ ⟶ LM^⊗`, the simplicial set `deltaOpNerve = N(Δ)ᵒᵖ`, the functor
`cutMap = Cut` and the map `γMap = γ : N(Δ)ᵒᵖ × Δ¹ ⟶ LM^⊗` are those of `HASpec.Ch04S05S01`. The
module categories defined there are for an ∞-operad over `N(Fin∗)`. The definitions below are for a
map `q : O^⊗ ⟶ LM^⊗`. -/

namespace WeaklyEnriched

noncomputable section

/-- A fibration of ∞-operads `F : X ⟶ Y` (Definition 2.1.2.10), where `r : Y ⟶ N(Fin∗)` is the
structure map of `Y` and `F ≫ r` is the structure map of `X`: `X` is an ∞-operad, `F` is a map of
∞-operads, and `F` is a categorical fibration. -/
def IsOperadFibration {X Y : SSet.{u}} [X.Quasicategory] (r : Y ⟶ FinitePointed.nerve.{u})
    (F : X ⟶ Y) : Prop :=
  isInfinityOperad X (F ≫ r) ∧ isOperadMap (F ≫ r) r F ∧ IsCategoricalFibration F

/-- The full simplicial subset of `Fun_S(P, X)` on the maps `P ⟶ X` over `S` with the property
`Q`. -/
def mapsOver {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) (Q : (P ⟶ X) → Prop) :
    (overMappingSpace (Over.mk a) (Over.mk p)).Subcomplex :=
  fullSubcategory _ fun F ↦
    Q (overMappingSpaceVertexEquiv (Over.mk a) (Over.mk p) (HomotopyCategory.objEquiv F)).left

/-- The inclusion of `mapsOver a p Q` into the simplicial set `Fun(P, X)` of all maps. -/
def mapsOverInclusion {P X S : SSet.{u}} (a : P ⟶ S) (p : X ⟶ S) (Q : (P ⟶ X) → Prop) :
    (mapsOver a p Q : SSet.{u}) ⟶ (ihom P).obj X :=
  (mapsOver a p Q).ι ≫ pullback.fst ((ihom P).map p) (functionSpaceDiagramPoint a)

/-- The condition of Definition 4.1.3.16 and Variant 4.1.3.18 on a map
`f : N(Δ)ᵒᵖ ⟶ X`, where `r : X ⟶ N(Fin∗)`: for every inert `α : [m] ⟶ [n]` in `Δ` the edge
`f([n]) ⟶ f([m])` is inert in `X`. -/
def IsAInfAlgebra {X : SSet.{u}} (r : X ⟶ FinitePointed.nerve.{u}) (f : deltaOpNerve.{u} ⟶ X) :
    Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ deltaOpNerve.{u}, isInertDeltaOpEdge e → isInertEdge r (e ≫ f)

/-- The conditions (1), (2) and (3) of Definition 4.2.2.10 on a map
`f : N(Δ)ᵒᵖ × Δ¹ ⟶ O^⊗`. -/
def IsAInfModule {O : SSet.{u}} (q : O ⟶ lmNerve.{u})
    (f : deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}) ⟶ O) : Prop :=
  IsAInfAlgebra (q ≫ lmProj.{u}) (deltaOpInclOne.{u} ≫ f) ∧
  (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
    isInertSimplexHom α → α.toOrderHom (Fin.last m) = Fin.last n →
      isInertEdge (q ≫ lmProj.{u}) (lift
        (nerveEdge (𝒜 := AsSmall.{u} SimplexCategoryᵒᵖ)
          (A := AsSmall.up.obj (op ⦋n⦌)) (B := AsSmall.up.obj (op ⦋m⦌)) (AsSmall.up.map α.op))
        (stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const delta1VertexZero.{u}) ≫ f)) ∧
  ∀ n : ℕ, isInertEdge (q ≫ lmProj.{u}) (lift
    (stdSimplex.isTerminalObj₀.from Δ[1] ≫
      SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌)) : deltaOpNerve.{u} _⦋0⦌))
    (𝟙 (Δ[1] : SSet.{u})) ≫ f)

variable {O : SSet.{u}} (q : O ⟶ lmNerve.{u})

/-- `LMod(M) = Alg_{/LM}(O)` (Definition 4.2.1.13): the full simplicial subset of
`Fun_{LM^⊗}(LM^⊗, O^⊗)` on the maps of ∞-operads. -/
abbrev leftModules : (overMappingSpace (Over.mk (𝟙 lmNerve.{u})) (Over.mk q)).Subcomplex :=
  mapsOver (𝟙 lmNerve.{u}) q (isOperadMap lmProj.{u} (q ≫ lmProj.{u}))

/-- `LMod^{A∞}(M)` (Definition 4.2.2.10): the full simplicial subset of
`Fun_{LM^⊗}(N(Δ)ᵒᵖ × Δ¹, O^⊗)` on the maps with the properties (1), (2) and (3). -/
abbrev aInfLeftModules : (overMappingSpace (Over.mk γMap.{u}) (Over.mk q)).Subcomplex :=
  mapsOver γMap.{u} q (IsAInfModule q)

/-- `leftModules q` inside the simplicial set of all maps `LM^⊗ ⟶ O^⊗`. -/
abbrev leftModulesInclusion : (leftModules q : SSet.{u}) ⟶ (ihom lmNerve.{u}).obj O :=
  mapsOverInclusion _ _ _

/-- `aInfLeftModules q` inside the simplicial set of all maps `N(Δ)ᵒᵖ × Δ¹ ⟶ O^⊗`. -/
abbrev aInfLeftModulesInclusion : (aInfLeftModules q : SSet.{u}) ⟶
    (ihom (deltaOpNerve.{u} ⊗ (Δ[1] : SSet.{u}))).obj O :=
  mapsOverInclusion _ _ _

end

end WeaklyEnriched

open WeaklyEnriched

/-- Higher Algebra, Proposition 4.2.2.12 (p. 517). Let `q : O^⊗ ⟶ LM^⊗` be a fibration of ∞-operads
and let `M = O_m`. Then composition with `γ : N(Δ)ᵒᵖ × Δ¹ ⟶ LM^⊗` (Remark 4.2.2.8) induces an
equivalence of ∞-categories `Alg_{/LM}(O) ⟶ LMod^{A∞}(M)`.

`Alg_{/LM}(O)` is `leftModules q` and `LMod^{A∞}(M)` is `aInfLeftModules q`. Both are full
simplicial subsets of simplicial sets of maps over `LM^⊗`, and these are included into
`Fun(LM^⊗, O^⊗)` and `Fun(N(Δ)ᵒᵖ × Δ¹, O^⊗)`. The equation for `θ` says that `θ` is
the restriction of the map `Fun(LM^⊗, O^⊗) ⟶ Fun(N(Δ)ᵒᵖ × Δ¹, O^⊗)`, `f ↦ f ∘ γ`. The inclusions are
monomorphisms, so there is at most one such `θ`. Its existence is part of the claim: if `f` is a map
of ∞-operads, then `f ∘ γ` has the properties (1), (2) and (3) of Definition 4.2.2.10.

`M` itself does not occur in the statement, because both sides depend on `q` and not only on `M`
(Remark 4.2.1.14). In property (1) the book asks that the restriction to `N(Δ)ᵒᵖ × {1}` takes inert
morphisms to inert morphisms of `C^⊗ = O^⊗ ×_{LM^⊗} Assoc^⊗`. Here the condition is on the edges of
`O^⊗`. The two conditions agree, because `Assoc^⊗` is a full subcategory of `LM^⊗`. -/
def leftModulesAInfinityComparison : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ lmNerve.{u}), IsOperadFibration lmProj.{u} q →
    ∃ θ : (leftModules q : SSet.{u}) ⟶ (aInfLeftModules q : SSet.{u}),
      θ ≫ aInfLeftModulesInclusion q = leftModulesInclusion q ≫ (pre γMap.{u}).app O ∧
        IsCategoricalEquivalence θ

end HASpec
