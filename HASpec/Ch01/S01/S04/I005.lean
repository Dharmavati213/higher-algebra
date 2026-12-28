module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Proposition 1.1.4.5 (p. 35). Let `p : X ⟶ S` be an inner fibration of
simplicial sets. Suppose that
(i) the fiber `X_s` over each vertex `s` of `S` is a stable quasicategory;
(ii) for each edge `e : s ⟶ s'` of `S` the projection `X ×_S Δ¹ ⟶ Δ¹` is a coCartesian fibration,
and it is associated to an exact functor `X_s ⟶ X_{s'}`.
Then
(1) the simplicial set `Map_S(S, X)` of sections of `p` is a stable quasicategory;
(2) a functor `f` from a stable quasicategory `C` to `Map_S(S, X)` is exact if its composite with
the evaluation `Map_S(S, X) ⟶ X_s` is exact for every vertex `s` of `S`;
(3) for every set `E` of edges of `S`, the full subcategory `Y(E)` of the sections that satisfy
(∗) is a stable subcategory of `Map_S(S, X)`. Condition (∗) says that for each `e` in `E` the
section gives a coCartesian edge of `X ×_S Δ¹ ⟶ Δ¹`.

Choices.
* `Map_S(S, X)` is the library object `overMappingSpace`, the strict fiber of
  `Fun(S, X) ⟶ Fun(S, S)` over the identity. The fibers `X_s` and the products `X ×_S Δ¹` are
  strict pullbacks, and `strictFiberSectionEvaluation` is the evaluation at a vertex.
* A functor `F : X_s ⟶ X_{s'}` is associated to the coCartesian fibration over `e` when it is the
  end of a natural family of coCartesian edges over `Δ¹` that starts at the inclusion of `X_s`.
  This is `Associated e F`. Such an `F` exists and is unique up to equivalence. Hypothesis (ii)
  asks that some such `F` is exact. This is the weaker reading, so the statement also covers the
  reading in which every such `F` is exact.
* `Stable` lists the three conditions of 1.1.1.9, and `Exact` is the definition in the text before
  1.1.4.1. A stable subcategory is defined in 1.1.3.2. It is a full subcategory that contains a
  zero object and is closed under fibers and cofibers, and then it is itself stable. All of this is
  written out in (3).
* `S` is any simplicial set, possibly empty, in the universe of `X`. No smallness is needed.
* As in the source, `p` is only an inner fibration. It need not be a coCartesian fibration or a
  categorical fibration, although HTT 5.4.7.11, which the source cites, asks for the latter.

One clause is an addition. The second half of (2) says that each evaluation is exact, so the
converse of the printed (2) holds as well. -/
@[expose] public def HASpec.stableSections : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let corner {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex 0 1)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (corner σ) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (corner σ) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (corner σ) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  ∀ (X S : SSet.{u}) (p : X ⟶ S) [InnerFibration p],
    let fiber (s : S _⦋0⦌) : SSet.{u} := pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
    let edge (e : S _⦋1⦌) : (Δ[1] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm e
    let proj (e : S _⦋1⦌) : pullback p (edge e) ⟶ (Δ[1] : SSet.{u}) := pullback.snd p (edge e)
    let Associated {s s' : S _⦋0⦌} (e : Edge s s') (F : fiber s ⟶ fiber s') : Prop :=
      ∃ H : fiber s ⊗ Δ[1] ⟶ pullback p (edge e.edge),
        H ≫ proj e.edge = snd _ _ ∧
        ι₀ ≫ H ≫ pullback.fst _ _ = pullback.fst _ _ ∧
        ι₁ ≫ H ≫ pullback.fst _ _ = F ≫ pullback.fst _ _ ∧
        ∀ x : (fiber s) _⦋0⦌, IsCocartesianEdge (proj e.edge) (lift (SSet.const x) (𝟙 _) ≫ H)
    (∀ s : S _⦋0⦌, Stable (fiber s)) →
    (∀ (s s' : S _⦋0⦌) (e : Edge s s'), IsCocartesianFibration (proj e.edge) ∧
      ∃ F : fiber s ⟶ fiber s', Associated e F ∧ Exact F) →
    let Sections : SSet.{u} := overMappingSpace (Over.mk (𝟙 S)) (Over.mk p)
    let evaluation (s : S _⦋0⦌) : Sections ⟶ fiber s := strictFiberSectionEvaluation p s
    let section_ (f : Sections _⦋0⦌) : Over.mk (𝟙 S) ⟶ Over.mk p :=
      overMappingSpaceVertexEquiv (Over.mk (𝟙 S)) (Over.mk p) f
    let edgeOf (f : Sections _⦋0⦌) (e : S _⦋1⦌) : (Δ[1] : SSet.{u}) ⟶ pullback p (edge e) :=
      pullback.lift (edge e ≫ (section_ f).left) (𝟙 _)
        (by rw [Category.assoc, Category.id_comp]
            exact congrArg (edge e ≫ ·) (Over.w (section_ f)))
    (Sections.Quasicategory ∧ Stable Sections) ∧
    ((∀ (C : SSet.{u}) [C.Quasicategory], Stable C → ∀ f : C ⟶ Sections,
        (∀ s : S _⦋0⦌, Exact (f ≫ evaluation s)) → Exact f) ∧
      ∀ s : S _⦋0⦌, Exact (evaluation s)) ∧
    ∀ E : Set (S _⦋1⦌),
      let Y : Sections.Subcomplex := HigherToposTheory.fullSubcategory Sections fun f ↦
        ∀ e ∈ E, IsCocartesianEdge (proj e) (edgeOf (HomotopyCategory.objEquiv f) e)
      let Mem (f : Sections _⦋0⦌) : Prop := f ∈ Y.obj (op ⦋0⦌)
      (∃ z, IsZero Sections z ∧ Mem z) ∧
      (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Sections, FiberSequence σ →
        Mem (vertex σ 1 0) → Mem (vertex σ 1 1) → Mem (vertex σ 0 0)) ∧
      (∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Sections, CofiberSequence σ →
        Mem (vertex σ 0 0) → Mem (vertex σ 1 0) → Mem (vertex σ 1 1)) ∧
      (Y : SSet.{u}).Quasicategory ∧ Stable (Y : SSet.{u})
