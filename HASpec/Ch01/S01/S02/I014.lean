module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Preadditive.Biproducts

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial ZeroObject

universe u

/-- Higher Algebra, Theorem 1.1.2.14 (pp. 27–30). Let `C` be a pointed quasicategory which admits
cofibers. The hypotheses and the predicate `SuspensionSection` are those of 1.1.2.9. The other
local predicates are those of 1.1.2.11.

Let `s` be a section with values in suspension squares whose suspension functor `Σ`, the evaluation
of `s` at the vertex 11, is an equivalence. Let `T` be the functor on the homotopy category induced
by `Σ`. This is the translation functor of 1.1.2.7. The object `X[1]` is the vertex 11 of the square
`s X`, and `Triangle f g h` says that `f`, `g`, `h` form a distinguished triangle for this square.
The theorem holds for every `s`. Sections exist by 1.1.2.9.

The conclusion is Definition 1.1.2.5 for `T` and `Triangle`. The homotopy category is additive, `T`
is an equivalence, and the axioms (TR1) to (TR4) hold, in the form used in the statement of 1.1.2.5
with one translation functor. The additive structure is the one of 1.1.2.9. It is unique because
there are finite products. In (TR4) the objects `U`, `V`, `W` stand for `Y/X`, `Z/Y`, `Z/X`. -/
@[expose] public def HASpec.homotopyCategoryTriangulated : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    (∀ a : Δ[1] ⟶ C, ∃ ρ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZero C (ρ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare ρ ∧
        squareTopEdge ρ = a) →
    let Square := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C
    let vertex (τ : Square) (i j : Fin 2) : C _⦋0⦌ := τ.app (op ⦋0⦌) (squareShapeVertex i j)
    let Represents {A B : C _⦋0⦌} (a : (Δ[1] : SSet.{u}) ⟶ C) (f : mk A ⟶ mk B) : Prop :=
      ∃ e : SSet.Edge A B, SSet.yonedaEquiv.symm e.edge = a ∧ homMk e = f
    let Classifies (X : C _⦋0⦌) {S B : C _⦋0⦌} (σ τ : Square) (θ : mk S ⟶ mk B) : Prop :=
      ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
        lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
          Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ
    let Rectangle (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex (rightSquareInclusion ≫ P) 1 0) ∧
        IsZero C (vertex (leftSquareInclusion ≫ P) 0 1) ∧
          IsPushoutSquare (leftSquareInclusion ≫ P) ∧ IsPushoutSquare (rightSquareInclusion ≫ P)
    let Distinguished {X Y Z S : C _⦋0⦌} (σ : Square)
        (f : mk X ⟶ mk Y) (g : mk Y ⟶ mk Z) (h : mk Z ⟶ mk S) : Prop :=
      ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (W : C _⦋0⦌) (k : mk Z ⟶ mk W) (θ : mk S ⟶ mk W),
        Rectangle P ∧ Represents (squareTopEdge (leftSquareInclusion ≫ P)) f ∧
          Represents (squareRightEdge (leftSquareInclusion ≫ P)) g ∧
            Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k ∧
              Classifies X σ (outerSquareInclusion ≫ P) θ ∧ h ≫ θ = k
    let SuspensionSection (s : C ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌,
          let σ := (SSet.functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C).symm
            (s.app (op ⦋0⦌) x)
          IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
            IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    ∀ s, SuspensionSection s →
      SSet.categoricalEquivalences (s ≫ evalAtVertex (squareShapeVertex 1 1) C) →
      let T : C.HomotopyCategory ⥤ C.HomotopyCategory :=
        SSet.mapHomotopyCategory (s ≫ evalAtVertex (squareShapeVertex 1 1) C)
      let Triangle ⦃X Y Z : C.HomotopyCategory⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X) : Prop :=
        Distinguished ((SSet.functionSpaceVertexEquiv ((Δ[1] : SSet.{u}) ⊗ Δ[1]) C).symm
          (s.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv X))) f g h
      ∃ (_ : Preadditive C.HomotopyCategory) (_ : HasFiniteProducts C.HomotopyCategory)
        (_ : HasZeroObject C.HomotopyCategory),
        T.IsEquivalence ∧
        (∀ (X Y : C.HomotopyCategory) (f : X ⟶ Y),
          ∃ (Z : C.HomotopyCategory) (g : Y ⟶ Z) (h : Z ⟶ T.obj X), Triangle f g h) ∧
        (∀ (X Y Z X' Y' Z' : C.HomotopyCategory) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
            (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X')
            (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
          f ≫ b.hom = a.hom ≫ f' → g ≫ c.hom = b.hom ≫ g' → h ≫ T.map a.hom = c.hom ≫ h' →
            Triangle f g h → Triangle f' g' h') ∧
        (∀ X : C.HomotopyCategory, Triangle (𝟙 X) (0 : X ⟶ 0) (0 : 0 ⟶ T.obj X)) ∧
        (∀ (X Y Z : C.HomotopyCategory) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X),
          Triangle f g h ↔ Triangle g h (-T.map f)) ∧
        (∀ (X Y Z X' Y' Z' : C.HomotopyCategory) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
            (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ⟶ X') (b : Y ⟶ Y'),
          Triangle f g h → Triangle f' g' h' → f ≫ b = a ≫ f' →
            ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ h ≫ T.map a = c ≫ h') ∧
        ∀ (X Y Z U V W : C.HomotopyCategory) (f : X ⟶ Y) (u : Y ⟶ U) (d : U ⟶ T.obj X)
            (g : Y ⟶ Z) (v : Z ⟶ V) (d' : V ⟶ T.obj Y) (w : Z ⟶ W) (d'' : W ⟶ T.obj X),
          Triangle f u d → Triangle g v d' → Triangle (f ≫ g) w d'' →
            ∃ (φ : U ⟶ W) (ψ : W ⟶ V) (θ : V ⟶ T.obj U), Triangle φ ψ θ ∧
              u ≫ φ = g ≫ w ∧ φ ≫ d'' = d ∧ w ≫ ψ = v ∧
                ψ ≫ d' = d'' ≫ T.map f ∧ θ = d' ≫ T.map u
