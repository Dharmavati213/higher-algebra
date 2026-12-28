module

public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (IsZero cylinderMappingFiber cylinderMappingFiberHomEquiv)
open scoped Simplicial

universe u

/-- Higher Algebra, Lemma 1.1.2.10 (pp. 25–26). Fix a suspension square `σ` from `X` to `S`. This
is a pushout square with zero objects at 10 and 01, so `S` is a model of `X[1]`. If a square `τ`
from `X` to `Y` with zero objects at 10 and 01 classifies `θ : S ⟶ Y` in the homotopy category,
then the transposed square classifies the inverse of `θ`.

`Classifies τ θ` says that there is a map of squares from `σ` to `τ` which is constant at `X` at
the vertex 00 and is an edge in the class `θ` at the vertex 11. The first two clauses say that
every `τ` classifies exactly one `θ` and that every `θ` arises.

The group structure comes from loops in the mapping space `Map` from `X` to `Y`. A loop class at
`o` is an automorphism of `o` in the homotopy category of this Kan complex. The base point is the
zero map, given as an arrow `o` with a factorization `T` through a zero object. The two triangles
of `τ` are factorizations of its diagonal. `NullPath T T' p` says that `p` is the class of a path
between two such arrows which is covered by a map between their factorizations. So `τ` gives two
paths from `o` to its diagonal, and the loop of `θ` runs along the first and back along the second.
The statement gives one group structure on the maps `S ⟶ Y` for which this is an isomorphism of
groups for every choice of `o` and `T`.

The orientation of the loop is a convention, and the opposite one has the same inverses. The
source assumes that `C` is pointed and has cofibers. This is used only to get `σ`, which is
given here. -/
@[expose] public def HASpec.transposedSquareNegative : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (X S Y : C _⦋0⦌),
    let Square := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C
    let ZeroSquare (B : C _⦋0⦌) (τ : Square) : Prop :=
      τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = X ∧ τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = B ∧
        IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
          IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 0 1))
    let Map := cylinderMappingFiber X Y
    let arrow (d : Map _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
      SSet.ι₀ ≫ (cylinderMappingFiberHomEquiv X Y (SSet.const d : (Δ[1] : SSet.{u}) ⟶ Map)).val
    let NullPath (T T' : (Δ[2] : SSet.{u}) ⟶ C) {d d' : Map _⦋0⦌}
        (p : SSet.HomotopyCategory.mk d ⟶ SSet.HomotopyCategory.mk d') : Prop :=
      ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (e : SSet.Edge d d'),
        SSet.ι₀ ≫ P = T ∧ SSet.ι₁ ≫ P = T' ∧
          SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ P =
            (cylinderMappingFiberHomEquiv X Y (SSet.yonedaEquiv.symm e.edge)).val ∧
          SSet.HomotopyCategory.homMk e = p
    let first (τ : Square) : (Δ[2] : SSet.{u}) ⟶ C :=
      MarkedSSet.squareTriangle ⟨![(0, 0), (1, 0), (1, 1)], by decide⟩ ≫ τ
    let second (τ : Square) : (Δ[2] : SSet.{u}) ⟶ C :=
      MarkedSSet.squareTriangle ⟨![(0, 0), (0, 1), (1, 1)], by decide⟩ ≫ τ
    ∀ (σ : Square), ZeroSquare S σ → IsPushoutSquare σ →
      let Classifies (τ : Square)
          (θ : SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) : Prop :=
        ∃ (N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (g : SSet.Edge S Y),
          SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
            lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
            lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N = SSet.yonedaEquiv.symm g.edge ∧
            SSet.HomotopyCategory.homMk g = θ
      (∀ τ, ZeroSquare Y τ → ∃! θ, Classifies τ θ) ∧
      (∀ θ, ∃ τ, ZeroSquare Y τ ∧ Classifies τ θ) ∧
      ∃ _ : Group (SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y),
        (∀ (o : Map _⦋0⦌) (T : (Δ[2] : SSet.{u}) ⟶ C),
          IsZero C (T.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)) →
          SSet.stdSimplex.δ 1 ≫ T = arrow o →
          ∃ Φ : (SSet.HomotopyCategory.mk S ⟶ SSet.HomotopyCategory.mk Y) ≃*
              Aut (SSet.HomotopyCategory.mk o),
            ∀ τ θ, ZeroSquare Y τ → Classifies τ θ →
              (∃ (d : Map _⦋0⦌) (p₀ p₁ : SSet.HomotopyCategory.mk o ⟶ SSet.HomotopyCategory.mk d),
                NullPath T (first τ) p₀ ∧ NullPath T (second τ) p₁) ∧
              ∀ (d : Map _⦋0⦌) (p₀ p₁ : SSet.HomotopyCategory.mk o ⟶ SSet.HomotopyCategory.mk d),
                NullPath T (first τ) p₀ → NullPath T (second τ) p₁ → (Φ θ).asIso.hom ≫ p₁ = p₀) ∧
        ∀ τ θ, ZeroSquare Y τ → Classifies τ θ → Classifies ((β_ _ _).hom ≫ τ) θ⁻¹
