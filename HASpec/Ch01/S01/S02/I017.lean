module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import Mathlib.CategoryTheory.Preadditive.Basic

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero arrowEndpoint
  cylinderMappingFiber cylinderMappingFiberMap cylinderMappingFiberVertexEquiv
  cylinderMappingFiberHomEquiv cylinderMappingFiber_kanComplex)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet (mapHomotopyCategory)
open scoped Simplicial

universe u

/-- Higher Algebra, Notation 1.1.2.17 (p. 30). Let `C` be a stable quasicategory with objects `X`
and `Y`. Then `Ext n X Y` is the group of maps from `X[-n]` to `Y` in the homotopy category. For
negative `n` it is identified with the homotopy group in degree `-n` of the mapping space from `X`
to `Y`, based at the zero map.

`Stable`, the two kinds of sections and `shift` are as in 1.1.2.7. The group structure on
`Ext n X Y` is the addition of a `Preadditive` structure on the homotopy category. The first clause
says that there is one. By 1.1.2.1 it is unique, because the homotopy category has finite products
(1.1.2.9). The other clauses hold for every such structure and every choice of sections.

`Map X Y` is the simplicial set of arrows from `X` to `Y` with fixed ends, which is a Kan complex.
The base point `o` is any arrow in the class of the zero morphism. The homotopy groups are the
simplicial ones, in degree `k + 1` for `n = -(k + 1)`. The identification `Φ` is an isomorphism
from the additive group `Ext n X Y` to the homotopy group. So the addition in the homotopy
category agrees with the product of homotopy classes. The map `Φ` is not unique, since its negative
also works.

The condition on `Φ` is an addition. It says that `Φ` is natural in both variables and compatible
with a change of base point. `Arr` is the quasicategory of arrows of `C`. A class `a` in the
mapping space from the arrow `F` to the arrow `G` restricts to one class for the sources and one
for the targets. The corresponding maps form a commutative square with `F[-n]` and `G`.

The last sentence of the source identifies `Ext n X Y` for every `n` with a homotopy group of a
spectrum of maps. Spectra are defined later in the book, so the spectrum is given by its spaces.
The space `E m` in degree `m` is `Map X[-m] Y`, with a pointed equivalence `φ m` to the loops of the
next space, and `Ext n X Y` is its homotopy group in degree `m - n` for `m > n`.

The condition on `Ψ` is an addition. It says that these identifications for varying `m` agree under
the maps `φ m`, so that they describe one homotopy group of the spectrum. It uses that a pointed
simplex `β` of `E (m + 1)` gives a pointed simplex `γ` of the loops, of one dimension less. The
map `cone d` from the cylinder on the `d`-simplex to the `d + 1`-simplex sends the bottom to the
vertex `0` and the top to the opposite face, and `γ` is `β` composed with it. -/
@[expose] public def HASpec.extGroups : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory],
    let Square := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C
    let ZeroCorners (σ : Square) : Prop :=
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∧
        IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
    let Stable : Prop :=
      IsPointed C ∧
      (∀ f : Δ[1] ⟶ C,
        (∃ σ : Square, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ ∧
          squareRightEdge σ = f) ∧
        ∃ σ : Square, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPushoutSquare σ ∧
          squareTopEdge σ = f) ∧
      ∀ σ : Square, IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) →
        (IsPullbackSquare σ ↔ IsPushoutSquare σ)
    let Squares : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let square (S : Squares _⦋0⦌) : Square := (SSet.functionSpaceVertexEquiv _ C).symm S
    let SuspensionSection (s : C ⟶ Squares) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌, ZeroCorners (square (s.app _ x)) ∧ IsPushoutSquare (square (s.app _ x))
    let LoopSection (t : C ⟶ Squares) : Prop :=
      t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
        ∀ x : C _⦋0⦌, ZeroCorners (square (t.app _ x)) ∧ IsPullbackSquare (square (t.app _ x))
    let power (F : C ⟶ C) (n : ℕ) : C ⟶ C := (fun G ↦ G ≫ F)^[n] (𝟙 C)
    let shift (s t : C ⟶ Squares) (n : ℤ) : C ⟶ C :=
      if 0 ≤ n then power (s ≫ evalAtVertex (squareShapeVertex 1 1) C) n.toNat
      else power (t ≫ evalAtVertex (squareShapeVertex 0 0) C) (-n).toNat
    let hC := C.HomotopyCategory
    let ob (X : C _⦋0⦌) : hC := SSet.HomotopyCategory.mk X
    let Map (X Y : C _⦋0⦌) : SSet.{u} := cylinderMappingFiber X Y
    let _ (X Y : C _⦋0⦌) : (Map X Y).KanComplex := cylinderMappingFiber_kanComplex X Y
    let Arr : SSet.{u} := (ihom (Δ[1] : SSet.{u})).obj C
    let vertex (i : Fin 2) (F : Arr _⦋0⦌) : C _⦋0⦌ := (arrowEndpoint C i).app _ F
    let restrict (i : Fin 2) (F G : Arr _⦋0⦌) :
        cylinderMappingFiber F G ⟶ Map (vertex i F) (vertex i G) :=
      cylinderMappingFiberMap (arrowEndpoint C i) F G
    let arrow (F : Arr _⦋0⦌) : ob (vertex 0 F) ⟶ ob (vertex 1 F) :=
      SSet.HomotopyCategory.homMk (evaluatedEdge F)
    let cone (d : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[d] ⟶ Δ[d + 1] :=
      ordinalProductMap
        { toFun p := if p.1 = 0 then 0 else p.2.succ
          monotone' := by
            rintro ⟨i, a⟩ ⟨j, b⟩ ⟨hij, hab⟩
            dsimp only at hij hab ⊢
            split_ifs with hi hj
            · exact le_rfl
            · exact Fin.zero_le _
            · exact absurd (Fin.le_zero_iff.1 (‹j = 0› ▸ hij)) hi
            · exact Fin.succ_le_succ_iff.2 hab }
    Stable →
      Nonempty (Preadditive hC) ∧
      ∀ [Preadditive hC] (s t : C ⟶ Squares), SuspensionSection s → LoopSection t →
        let Ext (n : ℤ) (X Y : C _⦋0⦌) : Type u :=
          (mapHomotopyCategory (shift s t (-n))).obj (ob X) ⟶ ob Y
        let ZeroMap {X Y : C _⦋0⦌} (o : (Map X Y) _⦋0⦌) : Prop :=
          SSet.HomotopyCategory.homMk (cylinderMappingFiberVertexEquiv X Y o) = 0
        (∀ k : ℕ,
          ∃ Φ : ∀ (X Y : C _⦋0⦌) (o : (Map X Y) _⦋0⦌), ZeroMap o →
              (Multiplicative (Ext (-(k + 1 : ℕ)) X Y) ≃*
                SimplicialHomotopyGroup (Map X Y) (k + 1) o),
            ∀ (F G : Arr _⦋0⦌) (O : (cylinderMappingFiber F G) _⦋0⦌)
              (h₀ : ZeroMap ((restrict 0 F G).app _ O)) (h₁ : ZeroMap ((restrict 1 F G).app _ O))
              (a : SimplicialHomotopyGroup (cylinderMappingFiber F G) (k + 1) O),
              ((Φ _ _ _ h₀).symm (a.map (restrict 0 F G) _ rfl)).toAdd ≫ arrow G =
                (mapHomotopyCategory (shift s t (-(-(k + 1 : ℕ))))).map (arrow F) ≫
                  ((Φ _ _ _ h₁).symm (a.map (restrict 1 F G) _ rfl)).toAdd) ∧
        ∀ X Y : C _⦋0⦌,
          let E (m : ℕ) : SSet.{u} := Map ((shift s t (-m)).app _ X) Y
          ∀ o : ∀ m, (E m) _⦋0⦌, (∀ m, ZeroMap (o m)) →
            let Loops (m : ℕ) : SSet.{u} := cylinderMappingFiber (o m) (o m)
            let base (m : ℕ) : (Loops m) _⦋0⦌ :=
              (cylinderMappingFiberVertexEquiv _ _).symm (SSet.Edge.id (o m))
            ∃ (φ : ∀ m, E m ⟶ Loops (m + 1)) (hφ : ∀ m, (φ m).app _ (o m) = base (m + 1)),
              (∀ m, SSet.categoricalEquivalences (φ m)) ∧
              ∀ n : ℤ, ∃ Ψ : ∀ m k : ℕ, m - n = k + 1 →
                  (Multiplicative (Ext n X Y) ≃* SimplicialHomotopyGroup (E m) (k + 1) (o m)),
                ∀ (m k : ℕ) (h : m - n = k + 1) (h' : (m + 1 : ℕ) - n = (k + 1 : ℕ) + 1)
                  (e : Multiplicative (Ext n X Y))
                  (β : (E (m + 1)).PtSimplex (k + 2) (o (m + 1)))
                  (γ : (Loops (m + 1)).PtSimplex (k + 1) (base (m + 1))),
                  (cylinderMappingFiberHomEquiv _ _ γ.map).val = cone (k + 1) ≫ β.map →
                  Ψ (m + 1) (k + 1) h' e = .mk β →
                  (Ψ m k h e).map (φ m) (base (m + 1)) (hφ m) = .mk γ
