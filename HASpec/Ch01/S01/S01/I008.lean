module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.1.1.8. Let `C` be pointed and let `cofib` be the cofiber functor of any
section `s` as in Remark 1.1.1.7. By that remark such a section exists exactly when every arrow has
a cofiber. Evaluation of arrows at the vertex `1` is the restriction to `Fun({1}, C)` followed by
its equivalence with `C`.

An arrow is a left Kan extension of its value at `1` exactly when its source is a zero object.
Evaluation at `1` is a trivial Kan fibration from these arrows to `C`, so the extension functor `G`
exists and is unique up to contractible choice. The functor `cofib` is left adjoint to every such
`G`, and it preserves every colimit that exists in the category of arrows. The shape of a colimit is
any simplicial set in the universe of `C`.

The adjunction is the one given by cofiber sequences. A transformation from the identity to
`cofib ≫ G` is a family of squares. For the unit, this family is the section `s` up to a homotopy
that is constant on the top edge `X ⟶ Y` and on the right edge `Y ⟶ cofib f`. Of the four corners
only the zero corner may move, together with the edges at it, the diagonal and the two triangles,
because `s` and `G` may choose different zero objects. The right edge alone would not determine the
unit, since the square also contains a null homotopy of the composite. Such a unit exists, and every
transformation of this form is a unit. -/
@[expose] public def HASpec.cofiberLeftAdjoint : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory], IsPointed C →
    let Square : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let Arrow : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj C
    let vertex (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i
    -- the left Kan extension functor from the vertex 1
    let IsLeftKan (g : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
      IsPointwiseLeftKan (fun x => SSet.HomotopyCategory.objEquiv x = vertex 1) g
    let K : Arrow.Subcomplex := HigherToposTheory.fullSubcategory Arrow fun g =>
      IsLeftKan ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv g))
    let IsKanFunctor (G : C ⟶ Arrow) : Prop := G ≫ evalAtVertex (vertex 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsLeftKan ((SSet.functionSpaceVertexEquiv _ C).symm (G.app _ x))
    -- the cofiber functor
    let IsCofiberSequence (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ
    let E : Square.Subcomplex := HigherToposTheory.fullSubcategory Square fun s =>
      IsCofiberSequence
        ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv s))
    let top : Square ⟶ Arrow := (pre SSet.ι₀).app C
    let right : Square ⟶ Arrow := (pre (lift (SSet.const (vertex 1)) (𝟙 (Δ[1] : SSet.{u})))).app C
    let cofib (s : Arrow ⟶ (E : SSet.{u})) : Arrow ⟶ C :=
      s ≫ E.ι ≫ evalAtVertex (squareShapeVertex 1 1) C
    -- a transformation from the identity of arrows, read as a family of squares
    let squares {F : Arrow ⟶ Arrow} (η : SSet.Homotopy (𝟙 Arrow) F) : Arrow ⟶ Square :=
      curry ((α_ _ _ _).hom ≫ (Δ[1] : SSet.{u}) ◁ (β_ _ _).hom ≫ uncurry η.h)
    let IsCofiberUnit (s : Arrow ⟶ (E : SSet.{u})) {G : C ⟶ Arrow}
        (η : AdjunctionUnitTransformation (cofib s) G) : Prop :=
      ∃ H : SSet.Homotopy (s ≫ E.ι) (squares η),
        H.h ≫ top = fst _ _ ∧ H.h ≫ right = fst _ _ ≫ s ≫ E.ι ≫ right
    (∀ g : (Δ[1] : SSet.{u}) ⟶ C, IsLeftKan g ↔ IsZero C (g.app _ (vertex 0))) ∧
    trivialKanFibrations (K.ι ≫ evalAtVertex (vertex 1) C) ∧
    ∀ (s : Arrow ⟶ (E : SSet.{u})) (G : C ⟶ Arrow), s ≫ E.ι ≫ top = 𝟙 Arrow → IsKanFunctor G →
      IsQuasicategoryLeftAdjoint (cofib s) G ∧
      (∃ η : AdjunctionUnitTransformation (cofib s) G, IsCofiberUnit s η) ∧
      (∀ η : AdjunctionUnitTransformation (cofib s) G, IsCofiberUnit s η → η.IsUnit) ∧
      ∀ (J : SSet.{u}) (q : simplicialJoin J (Δ[0] : SSet.{u}) ⟶ Arrow),
        IsColimitDiagram q → IsColimitDiagram (q ≫ cofib s)
