module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import HigherToposTheory.Chapter1.WeakContractibility

/-!
# Maps to the nerve of a preordered set

Let `P` be a preordered set and `X` a simplicial set. A function `v` from the vertices of `X` to `P`
with `v x ≤ v y` for each edge `x ⟶ y` extends to a map from `X` to the nerve of `P`. If `P` is
partially ordered, then a map to the nerve is determined by its values on vertices. If two maps `f`
and `g` satisfy `f x ≤ g x` for all vertices `x`, then there is a homotopy from `f` to `g`.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra.Nerve

variable {P : Type u} {X : SSet.{u}}

section Preorder

variable [Preorder P]

/-- The value in `P` of a map to the nerve of `P` at a vertex. -/
@[expose] def value (f : X ⟶ nerve P) (x : X _⦋0⦌) : P := (f.app (op ⦋0⦌) x).obj 0

/-- The values of a map to the nerve of a preordered set increase along edges. -/
theorem value_le (f : X ⟶ nerve P) {x y : X _⦋0⦌} (e : SSet.Edge x y) : value f x ≤ value f y :=
  leOfHom (nerve.homEquiv (e.map f))

/-- The map to the nerve of `P` given by a function on vertices that increases along edges. -/
def ofVertices (v : X _⦋0⦌ → P) (hv : ∀ {x y : X _⦋0⦌}, SSet.Edge x y → v x ≤ v y) :
    X ⟶ nerve P where
  app d := ↾fun x ↦
    { obj := fun i ↦ v (X.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
      map := fun {i j} f ↦ homOfLE (by
        refine hv (SSet.Edge.mk (X.map (SimplexCategory.mkOfLe i j (leOfHom f)).op x) ?_ ?_) <;>
        · change X.map _ _ = _
          rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
          refine congrArg (fun g ↦ X.map (Quiver.Hom.op g) x) ?_
          ext k
          fin_cases k; rfl) }
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply nerve.ext_of_isThin
    funext i
    refine congrArg v ?_
    change X.map _ (X.map f x) = X.map _ x
    rw [← ConcreteCategory.comp_apply, ← X.map_comp]
    rfl

/-- The values of the map given by a function on vertices. -/
@[simp]
theorem value_ofVertices (v : X _⦋0⦌ → P) (hv : ∀ {x y : X _⦋0⦌}, SSet.Edge x y → v x ≤ v y)
    (x : X _⦋0⦌) : value (ofVertices v hv) x = v x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
    ext i; exact Fin.ext_iff.1 (Subsingleton.elim (α := Fin 1) _ _)
  exact congrArg v ((congrArg (fun k ↦ X.map (Quiver.Hom.op k) x) h).trans
    (ConcreteCategory.congr_hom (X.map_id (op ⦋0⦌)) x))

end Preorder

variable [PartialOrder P]

/-- A map to the nerve of a partially ordered set is determined by its values on vertices. -/
theorem hom_ext {f g : X ⟶ nerve P} (h : ∀ x, value f x = value g x) : f = g := by
  ext d x
  rename_i k
  let i : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (f.naturality i.op) x)
  have hg := congrArg (fun F : (nerve P).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (g.naturality i.op) x)
  exact hf.symm.trans ((h (X.map i.op x)).trans hg)

private theorem le_of_edge {x y : (Δ[1] : SSet.{u}) _⦋0⦌} (e : SSet.Edge x y) :
    SSet.stdSimplex.obj₀Equiv x ≤ SSet.stdSimplex.obj₀Equiv y := by
  obtain ⟨s, hs, ht⟩ : ∃ s, (Δ[1] : SSet.{u}).δ 1 s = x ∧ (Δ[1] : SSet.{u}).δ 0 s = y :=
    ⟨e.edge, e.src_eq, e.tgt_eq⟩
  rw [← hs, ← ht]
  exact (SSet.stdSimplex.asOrderHom s).monotone (Fin.zero_le 1)

/-- The value of a homotopy at a vertex of the cylinder. -/
private def cylinderValue (f g : X ⟶ nerve P) (p : (X ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) : P :=
  if SSet.stdSimplex.obj₀Equiv p.2 = 0 then value f p.1 else value g p.1

private theorem cylinderValue_le {f g : X ⟶ nerve P} (h : ∀ x, value f x ≤ value g x)
    {x y : (X ⊗ (Δ[1] : SSet.{u})) _⦋0⦌} (e : SSet.Edge x y) :
    cylinderValue f g x ≤ cylinderValue f g y := by
  have h₁ := e.map (CartesianMonoidalCategory.fst X (Δ[1] : SSet.{u}))
  have h₂ : SSet.stdSimplex.obj₀Equiv x.2 ≤ SSet.stdSimplex.obj₀Equiv y.2 :=
    le_of_edge (e.map (CartesianMonoidalCategory.snd X (Δ[1] : SSet.{u})))
  unfold cylinderValue
  split_ifs with hx hy hy
  · exact value_le f h₁
  · exact (h x.1).trans (value_le g h₁)
  · exact absurd (Fin.le_zero_iff.1 (hy ▸ h₂)) hx
  · exact value_le g h₁

/-- Two maps `f` and `g` to the nerve of a partially ordered set are joined by a homotopy if
`f x ≤ g x` for all vertices `x`. -/
def homotopyOfLE (f g : X ⟶ nerve P) (h : ∀ x, value f x ≤ value g x) : SSet.Homotopy f g where
  h := ofVertices (cylinderValue f g) (cylinderValue_le h)
  h₀ := hom_ext fun x ↦ (value_ofVertices (cylinderValue f g) (cylinderValue_le h)
    (SSet.ι₀.app _ x)).trans (ite_eq_left rfl)
  h₁ := hom_ext fun x ↦ (value_ofVertices (cylinderValue f g) (cylinderValue_le h)
    (SSet.ι₁.app _ x)).trans (ite_eq_right (by change ¬ (1 : Fin 2) = 0; decide))
  rel := ((SSet.Subcomplex.isInitialBot (X := X)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

end HigherAlgebra.Nerve
