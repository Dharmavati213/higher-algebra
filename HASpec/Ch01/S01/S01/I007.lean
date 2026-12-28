module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.1.1.7, with a correction. Let `θ` send a cofiber sequence to its top
edge. It is a trivial Kan fibration onto the arrows that admit a cofiber, and each of its fibers is
empty or contractible. The source also calls `θ` a Kan fibration in general. This holds exactly when
every arrow has a cofiber, because an arrow without one still receives a map from the identity of a
zero object. In that case `θ` is a trivial Kan fibration, and its sections, the cofiber functors,
form a contractible space. -/
@[expose] public def HASpec.cofiberUniqueness : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    let Square : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let Arrow : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj C
    let IsCofiberSequence (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    let HasCofiber (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      ∃ σ, IsCofiberSequence σ ∧ SSet.ι₀ ≫ σ = f
    let E : Square.Subcomplex := HigherToposTheory.fullSubcategory Square fun s =>
      IsCofiberSequence ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv s))
    let D : Arrow.Subcomplex := HigherToposTheory.fullSubcategory Arrow fun f =>
      HasCofiber ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv f))
    let θ : (E : SSet.{u}) ⟶ Arrow := E.ι ≫ (pre SSet.ι₀).app C
    let IsContractible (K : SSet.{u}) : Prop := trivialKanFibrations (terminal.from K)
    (∃ θ' : (E : SSet.{u}) ⟶ (D : SSet.{u}), θ' ≫ D.ι = θ ∧ trivialKanFibrations θ') ∧
    (∀ f : (Δ[1] : SSet.{u}) ⟶ C,
      let fiber := pullback θ (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ C f))
      (Nonempty (fiber _⦋0⦌) ↔ HasCofiber f) ∧ (Nonempty (fiber _⦋0⦌) → IsContractible fiber)) ∧
    (SSet.modelCategoryQuillen.J.rlp θ ↔ ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) ∧
    ((∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) → trivialKanFibrations θ ∧
      IsContractible (pullback ((ihom Arrow).map θ)
        (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv Arrow Arrow (𝟙 Arrow)))))
