module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareRightEdge squareLeftEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet (mapHomotopyCategory stdSimplex)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.2.1.16 (pp. 42–43), with the sentence before it. The sentence
says that for a localization functor `L : C ⟶ C` on a quasicategory with pushouts, the edges `f`
such that `L f` is an equivalence form a quasisaturated collection. This is the first clause.

Now let `C` be stable, let `L` be a localization functor on `C`, and let `S` be the collection of
edges that `L` inverts. The following conditions are equivalent. They are listed as printed.
1. Some collection of edges `0 ⟶ X` generates `S` as a quasisaturated collection.
2. The collection of all edges `0 ⟶ X` with `L X` a zero object generates `S`.
3. The essential image of `L` is closed under extensions.
4. For every object `A`, and every `B` in the essential image of `L`, the map
   `Ext¹(L A, B) ⟶ Ext¹(A, B)` is injective.
5. The full subcategories `C≥0`, on the `A` with `L A` a zero object, and `C≤-1`, on the `A`
   equivalent to `L A`, determine a t-structure on `C`.

A localization functor `C ⟶ C` is a composite `g ∘ f` up to equivalence, where `g` is a fully
faithful right adjoint of `f`, as in HTT, §5.2.7. The localization maps `A ⟶ L A` are the components
of a transformation `η` from the identity to `L`. By HTT, Proposition 5.2.7.4, `L` is a localization
functor exactly when there is an `η` such that `L (η A)` and `η (L A)` are equivalences for every
`A`. Every such `η` is a unit, and the equivalence of the five conditions holds for every such `η`.

`Quasisaturated` lists the conditions of 1.2.1.14, and `Generates G S` says that `S` is the smallest
quasisaturated collection which contains `G`. In 1 and 2 the source of an edge may be any zero
object. `Ext¹(A, B)` is the set of maps from `A[-1]` to `B` in `hC`, as in 1.1.2.17. The functor
`A ↦ A[-1]` is the loop functor `Ω` of a section `t` in loop squares, as in 1.1.2.7, and the
equivalence holds for every `t`. The two subcategories in 5 are the classes `above` and `below`. The
phrase `L A ≃ A` is read as the existence of some equivalence.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`.
It is the condition of 1.2.1.4, and `shift Q (-1)` is `C≤-1`. The source gives `C≥0` and `C≤-1`, so
condition 5 says that there is exactly one class `Q` such that `above` and `Q` form a t-structure
and `shift Q (-1)` is `below`. The class `Q` is determined by the second
condition, so the content is that it exists. `Stable` lists the conditions of 1.1.1.9, and
`ClosedUnderExtensions` is the condition of 1.2.1.15.

Two clauses are additions. The first says that `η` and `t` exist. The second says that the possible
readings of `L A ≃ A` agree. There is an equivalence between `L A` and `A` exactly when `A` is in
the essential image of `L`, and exactly when `A ⟶ L A` is an equivalence. -/
@[expose] public def HASpec.tLocalizations : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
      shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
  let ClosedUnderExtensions {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) : Prop :=
    let C' : C.Subcomplex := fullSubcategory C P
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ →
      vertex σ 0 0 ∈ C'.obj (op ⦋0⦌) → vertex σ 1 1 ∈ C'.obj (op ⦋0⦌) →
        vertex σ 1 0 ∈ C'.obj (op ⦋0⦌)
  let Quasisaturated {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
    (∀ f : (Δ[1] : SSet.{u}) ⟶ C, IsEquivalenceEdge f → f ∈ S) ∧
    (∀ σ : (Δ[2] : SSet.{u}) ⟶ C,
      let f := stdSimplex.δ 2 ≫ σ
      let g := stdSimplex.δ 0 ≫ σ
      let h := stdSimplex.δ 1 ≫ σ
      (f ∈ S → g ∈ S → h ∈ S) ∧ (f ∈ S → h ∈ S → g ∈ S) ∧ (g ∈ S → h ∈ S → f ∈ S)) ∧
    (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPushoutSquare σ →
      squareLeftEdge σ ∈ S → squareRightEdge σ ∈ S)
  let Generates {C : SSet.{u}} (G S : Set ((Δ[1] : SSet.{u}) ⟶ C)) : Prop :=
    IsLeast {U | Quasisaturated U ∧ G ⊆ U} S
  let source {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let target {C : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let Inverted {C : SSet.{u}} (L : C ⟶ C) : Set ((Δ[1] : SSet.{u}) ⟶ C) :=
    {f | IsEquivalenceEdge (f ≫ L)}
  let LoopSection {C : SSet.{u}} (t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : Prop :=
    t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, let σ := (SSet.functionSpaceVertexEquiv _ C).symm (t.app (op ⦋0⦌) x)
        IsZero C (vertex σ 1 0) ∧ IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  (∀ (C : SSet.{u}) [C.Quasicategory], AdmitsPushouts C →
    ∀ L : C ⟶ C, IsLocalizationEndofunctor L → Quasisaturated (Inverted L)) ∧
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C → ∀ L : C ⟶ C, IsLocalizationEndofunctor L →
    let S := Inverted L
    let Local : ObjectProperty C.HomotopyCategory := essentialImageProperty L
    let above : ObjectProperty C.HomotopyCategory := fun X ↦
      IsZero C (L.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv X))
    let below : ObjectProperty C.HomotopyCategory := fun X ↦
      Nonempty ((mapHomotopyCategory L).obj X ≅ X)
    (∃ η : LocalizationUnit L, η.HasInvertibleWhiskerings) ∧ (∃ t, LoopSection (C := C) t) ∧
    ∀ (η : LocalizationUnit L) (t : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C),
      η.HasInvertibleWhiskerings → LoopSection t →
      let Ω := mapHomotopyCategory (t ≫ evalAtVertex (squareShapeVertex 0 0) C)
      (∀ A : C _⦋0⦌, List.TFAE [below (SSet.HomotopyCategory.mk A),
        Local (SSet.HomotopyCategory.mk A), IsIso (SSet.HomotopyCategory.homMk (η.app A))]) ∧
      List.TFAE [
        ∃ G : Set ((Δ[1] : SSet.{u}) ⟶ C), (∀ f ∈ G, IsZero C (source f)) ∧ Generates G S,
        Generates {f | IsZero C (source f) ∧ IsZero C (L.app (op ⦋0⦌) (target f))} S,
        ClosedUnderExtensions Local,
        ∀ (A : C _⦋0⦌) (B : C.HomotopyCategory), Local B →
          Function.Injective fun φ : Ω.obj (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) A)) ⟶ B ↦
            Ω.map (SSet.HomotopyCategory.homMk (η.app A)) ≫ φ,
        ∃! Q : ObjectProperty C.HomotopyCategory, IsTStructure above Q ∧ shift Q (-1) = below]
