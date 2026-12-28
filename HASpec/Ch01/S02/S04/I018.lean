module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.CategoryTheory.Comma.Over.Basic

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

/-- Higher Algebra, Corollary 1.2.4.18 (p. 75). Let `C` be a stable quasicategory and let `F` be a
functor from the opposite of `Δ≤n` to `C` with `F [m]` a zero object for all `m < n`. Put
`X = F [n]`. Then the colimit of `F` is canonically isomorphic to `X[n]` in the homotopy category.
Here `n = 0` is allowed.

First clause. `F` has a colimit. This is part of the claim, and `C` is only assumed to be stable.

Second clause. The object `X[n]` is the value at `X` of the `n`th power of the suspension functor,
as in 1.1.2.7. The functor is given by a section `s` that assigns to each object a suspension
square, a pushout square with zero objects at the vertices 10 and 01. The `n` squares that start
at `X` are the diagonal steps of a suspension grid. This is a diagram `H` on `Δ[n] ⊗ Δ[n]` which
is a zero object at `(i, j)` for `i ≠ j`, and for which the square on `k, k + 1` in both directions
is a pushout. So `H (n, n)` is the `n`-fold suspension of `H (0, 0)`, together with the squares
that say so. Every section `s` has such a grid with these squares, from `X` to `X[n]`.

Third and fourth clause. These describe the isomorphism. The category `Faces` is the opposite of the
category `I` of 1.2.4.17, whose objects are the injective maps `f : [m] → [n]`, or the nonempty
faces of the `n`-simplex. Its right cone is the cube of all faces, and the cone point stands for the
empty face. A colimit cone `c` of `F` restricts to this cube. It is `X` at the whole simplex, zero
at the other nonempty faces, and the colimit at the cone point. The map `ψ` from the cube to the
grid sends a face to `(i, j)`, where `i` is the least vertex of the face and `j` is the greatest
vertex which is not in the face, or `0` if the face is the whole simplex. It sends the cone point to
`(n, n)`. There is one such map, and it sends the proper nonempty faces off the diagonal. Now let
`H` be a suspension grid and let `g : X ⟶ H (0, 0)` be a map in the homotopy category. There are
transformations `α` from the restriction of `c` to the restriction of `H` along `ψ` with component
`g` at the whole simplex. They all have the same component `θ` at the cone point. If `g` is an
isomorphism then so is `θ`. For the grid of a section `s` and the identity of `X` this `θ` is the
isomorphism from the colimit of `F` to `X[n]`. For a fixed `s` it does not depend on the grid or on
`α`. Another section gives the same isomorphism up to the canonical equivalence of the two
suspension functors. If all squares of `s` are transposed, the functor is the same, but for `n = 1`
this equivalence is `-1`. The case of an arbitrary grid `H` and an arbitrary map `g` is an addition
to the source.

The source gets the isomorphism from a cofiber sequence whose third term is the tensor of `X` with
the `n`-simplex modulo its boundary. It does not say how this quotient is identified with a sphere.
Another identification can change the isomorphism by a sign, so a convention is needed. It consists
of `ψ` and the order of the two coordinates in the squares of `s`. For `n = 0` and `g` the identity,
the inverse of `θ` is the map from `X` to the colimit. For `n = 1` the cube is a square, and `ψ`
puts the face map `d₀` on the edge from 00 to 10 and `d₁` on the edge from 00 to 01.

`IsComponent α v e` says that the edge `e` is the component of `α` at the vertex `v`. `AsSmall`
moves a category to the universe `u` and does not change its objects and maps. The predicate
`Stable` lists the three conditions of 1.1.1.9. -/
@[expose] public def HASpec.truncatedColimitShift : Prop :=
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
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C → ∀ n : ℕ,
    -- the truncated simplex category, and the category of injective maps to `[n]`
    let Index : SSet.{u} := nerve (AsSmall.{u} (SimplexCategory.Truncated n))ᵒᵖ
    let vertex (a : SimplexCategory.Truncated n) : Index _⦋0⦌ :=
      nerveEquiv.symm (op (AsSmall.up.obj a))
    let top : SimplexCategory.Truncated n := ⟨⦋n⦌, le_rfl⟩
    let Injective : ObjectProperty (Over top) := fun f ↦
      Function.Injective f.hom.hom.toOrderHom
    let Faces : SSet.{u} := nerve (AsSmall.{u} Injective.FullSubcategory)ᵒᵖ
    let source : Faces ⟶ Index :=
      nerveMap (AsSmall.down ⋙ Injective.ι ⋙ Over.forget top ⋙ AsSmall.up).op
    let face (f : Injective.FullSubcategory) : (simplicialRightCone Faces) _⦋0⦌ :=
      (simplicialJoinInl Faces Δ[0]).app _ (nerveEquiv.symm (op (AsSmall.up.obj f)))
    let whole : Injective.FullSubcategory := ⟨Over.mk (𝟙 top), Function.injective_id⟩
    let conePoint (K : SSet.{u}) : (simplicialRightCone K) _⦋0⦌ :=
      SSet.yonedaEquiv (simplicialJoinInr K Δ[0])
    -- diagrams of iterated suspensions
    let Grid : SSet.{u} := Δ[n] ⊗ Δ[n]
    let point (i j : Fin (n + 1)) : Grid _⦋0⦌ :=
      (SSet.stdSimplex.obj₀Equiv.symm i, SSet.stdSimplex.obj₀Equiv.symm j)
    let step (H : Grid ⟶ C) (k : Fin n) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
      (SSet.stdSimplex.map (SimplexCategory.mkOfSucc k) ⊗ₘ
        SSet.stdSimplex.map (SimplexCategory.mkOfSucc k)) ≫ H
    let IsSuspensionGrid (H : Grid ⟶ C) : Prop :=
      (∀ i j, i ≠ j → IsZero C (H.app _ (point i j))) ∧ ∀ k, IsPushoutSquare (step H k)
    -- the suspension functor and its powers
    let Squares : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let square (S : Squares _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
      (SSet.functionSpaceVertexEquiv _ C).symm S
    let SuspensionSection (s : C ⟶ Squares) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌, IsZero C ((square (s.app _ x)).app _ (squareShapeVertex 1 0)) ∧
          IsZero C ((square (s.app _ x)).app _ (squareShapeVertex 0 1)) ∧
          IsPushoutSquare (square (s.app _ x))
    let shift (s : C ⟶ Squares) : C ⟶ C :=
      (fun G ↦ G ≫ s ≫ evalAtVertex (squareShapeVertex 1 1) C)^[n] (𝟙 C)
    -- the component of a transformation at an object
    let IsComponent {K : SSet.{u}} {f g : K ⟶ C} (α : SSet.Homotopy f g) (v : K _⦋0⦌)
        {x y : C _⦋0⦌} (e : SSet.Edge x y) : Prop :=
      e.edge = α.h.app (op ⦋1⦌) (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))
    ∀ F : Index ⟶ C, (∀ a : SimplexCategory.Truncated n, a.obj.len < n →
        IsZero C (F.app _ (vertex a))) →
      let X : C _⦋0⦌ := F.app _ (vertex top)
      (∃ c : simplicialRightCone Index ⟶ C, simplicialJoinInl _ _ ≫ c = F ∧ IsColimitDiagram c) ∧
      (∀ s, SuspensionSection s → ∃ H : Grid ⟶ C, IsSuspensionGrid H ∧
        (∀ k : Fin n, step H k = square (s.app _ (H.app _ (point k.castSucc k.castSucc)))) ∧
        H.app _ (point 0 0) = X ∧
        H.app _ (point (Fin.last n) (Fin.last n)) = (shift s).app _ X) ∧
      let IsFaceMap (ψ : simplicialRightCone Faces ⟶ Grid) : Prop :=
        (∀ f, ψ.app _ (face f) = point (f.obj.hom.hom.toOrderHom 0)
          ((Finset.univ.image f.obj.hom.hom.toOrderHom)ᶜ.sup id)) ∧
        ψ.app _ (conePoint Faces) = point (Fin.last n) (Fin.last n)
      (∃! ψ, IsFaceMap ψ) ∧
      ∀ ψ, IsFaceMap ψ →
        ∀ c : simplicialRightCone Index ⟶ C, simplicialJoinInl _ _ ≫ c = F → IsColimitDiagram c →
          ∀ H : Grid ⟶ C, IsSuspensionGrid H → ∀ g : mk X ⟶ mk (H.app _ (point 0 0)),
            let StartsWith (α : SSet.Homotopy (simplicialRightConeFunctor.map source ≫ c) (ψ ≫ H)) :
              Prop := ∃ a : SSet.Edge X (H.app _ (point 0 0)),
                IsComponent α (face whole) a ∧ homMk a = g
            (∃ α, StartsWith α) ∧
            ∃ θ : mk (c.app _ (conePoint Index)) ⟶ mk (H.app _ (point (Fin.last n) (Fin.last n))),
              (∀ α, StartsWith α → ∃ b, IsComponent α (conePoint Faces) b ∧ homMk b = θ) ∧
              (IsIso g → IsIso θ)
