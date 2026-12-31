module

public import HigherAlgebra.DGCategory.Basic
import Mathlib.Tactic.Abel

/-!
# Cylinders in a differential graded category

Let `X` and `Z` be objects of a differential graded category `D`. A cylinder structure on `Z`
consists of two inclusions of `X`, a homotopy `h` between them, and three elements of `D.Map Z X`
that identify `Z` with a sum of two copies of `X` and one shifted copy, without differentials. So
an element of degree `p` of `D.Map Z Y` is the same as two elements of degree `p` and one element of
degree `p + 1` of `D.Map X Y`. We describe the differential in these terms.

For cylinders of `X` and `X'`, a cycle of degree `0` in `D.Map X X'` gives a cycle in the complex of
the cylinders. This is compatible with identities and composites.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w} (D : DGCategory.{w, v} k C)

/-- The structure of a cylinder of `X` on the object `Z`. -/
structure Cylinder (X Z : C) where
  /-- The first inclusion. -/
  i₀ : (D.Map X Z).X 0
  /-- The second inclusion. -/
  i₁ : (D.Map X Z).X 0
  /-- The homotopy between the inclusions. -/
  h : (D.Map X Z).X 1
  /-- The projection to the first copy of `X`. -/
  r₀ : (D.Map Z X).X 0
  /-- The projection to the second copy of `X`. -/
  r₁ : (D.Map Z X).X 0
  /-- The projection to the shifted copy of `X`. -/
  u : (D.Map Z X).X (-1)
  d_i₀ : (D.Map X Z).d 0 (-1) i₀ = 0
  d_i₁ : (D.Map X Z).d 0 (-1) i₁ = 0
  d_h : (D.Map X Z).d 1 0 h = i₀ - i₁
  d_r₀ : (D.Map Z X).d 0 (-1) r₀ = -u
  d_r₁ : (D.Map Z X).d 0 (-1) r₁ = u
  r₀_i₀ : D.comp (add_zero 0) r₀ i₀ = D.one X
  r₀_i₁ : D.comp (add_zero 0) r₀ i₁ = 0
  r₀_h : D.comp (zero_add 1) r₀ h = 0
  r₁_i₀ : D.comp (add_zero 0) r₁ i₀ = 0
  r₁_i₁ : D.comp (add_zero 0) r₁ i₁ = D.one X
  r₁_h : D.comp (zero_add 1) r₁ h = 0
  u_i₀ : D.comp (add_zero (-1)) u i₀ = 0
  u_i₁ : D.comp (add_zero (-1)) u i₁ = 0
  u_h : D.comp (neg_add_cancel 1) u h = D.one X
  /-- The three inclusions and projections decompose the identity. -/
  sum : D.comp (add_zero 0) i₀ r₀ + D.comp (add_zero 0) i₁ r₁ + D.comp (add_neg_cancel 1) h u =
    D.one Z

namespace Cylinder

variable {D} {X Z Y : C} (c : D.Cylinder X Z)

/-- The element of `D.Map Z Y` that belongs to three elements of `D.Map X Y`. -/
def desc {p q : ℤ} (hq : q + -1 = p) (a b : (D.Map X Y).X p) (e : (D.Map X Y).X q) :
    (D.Map Z Y).X p :=
  D.comp (add_zero p) a c.r₀ + D.comp (add_zero p) b c.r₁ + D.comp hq e c.u

variable {p q : ℤ} (hq : q + -1 = p) (a b : (D.Map X Y).X p) (e : (D.Map X Y).X q)

/-- The element of `D.Map Z Y` that belongs to zero elements. -/
@[simp]
theorem desc_zero : c.desc hq (0 : (D.Map X Y).X p) 0 0 = 0 := by
  simp [desc]

/-- Linear combinations of elements of `D.Map Z Y` in terms of the three components. -/
theorem sum_zsmul_desc {ι : Type*} (s : Finset ι) (n : ι → ℤ) (a b : ι → (D.Map X Y).X p)
    (e : ι → (D.Map X Y).X q) : ∑ i ∈ s, n i • c.desc hq (a i) (b i) (e i) =
      c.desc hq (∑ i ∈ s, n i • a i) (∑ i ∈ s, n i • b i) (∑ i ∈ s, n i • e i) := by
  simp only [desc, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_add,
    Finset.sum_add_distrib]

/-- Composition with the first inclusion. -/
theorem desc_i₀ : D.comp (add_zero p) (c.desc hq a b e) c.i₀ = a := by
  rw [desc, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p),
    D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p),
    D.assoc hq (add_zero (-1)) (add_zero p) hq, c.r₀_i₀, c.r₁_i₀, c.u_i₀, D.comp_one, map_zero,
    map_zero, add_zero, add_zero]

/-- Composition with the second inclusion. -/
theorem desc_i₁ : D.comp (add_zero p) (c.desc hq a b e) c.i₁ = b := by
  rw [desc, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p),
    D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p),
    D.assoc hq (add_zero (-1)) (add_zero p) hq, c.r₀_i₁, c.r₁_i₁, c.u_i₁, D.comp_one, map_zero,
    map_zero, zero_add, add_zero]

/-- Composition with the homotopy. -/
theorem desc_h (hq' : p + 1 = q) : D.comp hq' (c.desc hq a b e) c.h = e := by
  rw [desc, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    D.assoc (add_zero p) (zero_add 1) hq' hq',
    D.assoc (add_zero p) (zero_add 1) hq' hq',
    D.assoc hq (neg_add_cancel 1) hq' (add_zero q), c.r₀_h, c.r₁_h, c.u_h, D.comp_one, map_zero,
    map_zero, zero_add, zero_add]

/-- An element of `D.Map Z Y` is determined by its composites with the inclusions and with the
homotopy. -/
theorem eq_desc (hq' : p + 1 = q) (z : (D.Map Z Y).X p) :
    z = c.desc hq (D.comp (add_zero p) z c.i₀) (D.comp (add_zero p) z c.i₁) (D.comp hq' z c.h) := by
  rw [desc, D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p),
    D.assoc (add_zero p) (add_zero 0) (add_zero p) (add_zero p),
    D.assoc hq' (add_neg_cancel 1) hq (add_zero p), ← map_add, ← map_add, c.sum, D.comp_one]

/-- Two elements of `D.Map Z Y` are equal if their composites with the inclusions and with the
homotopy are equal. -/
theorem hom_ext {z z' : (D.Map Z Y).X p}
    (h₀ : D.comp (add_zero p) z c.i₀ = D.comp (add_zero p) z' c.i₀)
    (h₁ : D.comp (add_zero p) z c.i₁ = D.comp (add_zero p) z' c.i₁)
    (h₂ : D.comp (rfl : p + 1 = p + 1) z c.h = D.comp rfl z' c.h) : z = z' := by
  rw [c.eq_desc (by lia : p + 1 + -1 = p) rfl z, c.eq_desc (by lia : p + 1 + -1 = p) rfl z', h₀,
    h₁, h₂]

/-- The projection to the shifted copy is a cycle. -/
theorem d_u : (D.Map Z X).d (-1) (-1 - 1) c.u = 0 := by
  rw [← c.d_r₁]
  exact ConcreteCategory.congr_hom ((D.Map Z X).d_comp_d 0 (-1) (-1 - 1)) c.r₁

/-- The differential in terms of the three components. -/
theorem d_desc {r : ℤ} (hr : p + -1 = r) : (D.Map Z Y).d p r (c.desc hq a b e) =
    c.desc hr ((D.Map X Y).d p r a) ((D.Map X Y).d p r b)
      ((D.Map X Y).d q p e + p.negOnePow • (b - a)) := by
  obtain rfl : r = p - 1 := by lia
  obtain rfl : p = q - 1 := by lia
  have h₀ : (D.Map Z X).d 0 (0 - 1) c.r₀ = -c.u := c.d_r₀
  have h₁ : (D.Map Z X).d 0 (0 - 1) c.r₁ = c.u := c.d_r₁
  rw [desc, map_add, map_add, D.leibniz, D.leibniz, D.leibniz, h₀, h₁, c.d_u, map_zero, smul_zero,
    add_zero, desc, map_add, LinearMap.add_apply, map_neg]
  have h₂ (z : (D.Map X Y).X (q - 1)) (n : ℤ) (hn : q - 1 + -1 = n) :
      D.comp hn ((q - 1).negOnePow • z) c.u = (q - 1).negOnePow • D.comp hn z c.u := by
    rw [Units.smul_def, Units.smul_def, map_zsmul]; rfl
  rw [h₂, map_sub, LinearMap.sub_apply, smul_sub, smul_neg]
  abel

end Cylinder

end HigherAlgebra.DGCategory
