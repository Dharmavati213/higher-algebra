module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.3.2.3. Let `X` and `Y` be chain complexes in an additive category. Let
`C` be their mapping complex from Definition 1.3.2.1. It is given as any chain complex of abelian
groups with isomorphisms `e p` from `C.X p` to the product over `i` of the groups
`X.X i ⟶ Y.X (i + p)`, which carry the differential of `C` to the printed one. Such a complex
exists and is unique up to isomorphism. The maps `XIsoOfEq` identify `Y.X a` with `Y.X b` for
`a = b`.

The printed homotopy group of the chain complex `C` is read as its homology in degree `n`. The
complex `shift ε` has `Y.X (i + n)` in degree `i` and the differential of `Y` multiplied by `ε`.
The source does not say which sign the shifted complex carries. The usual one is `(-1) ^ n`.
* With this sign, the cycles of degree `n` are the chain maps from `X` to the shifted complex,
  with the same components.
* The homology group in degree `n` is isomorphic to the group of chain homotopy classes of maps
  from `X` to the shifted complex. The class of a cycle goes to the class of its chain map. The
  second group is a group of morphisms in Mathlib's `HomotopyCategory`.
* The shifted complex without the sign is isomorphic to the one with the sign, by the sign
  `(-1) ^ (i * n)` in degree `i`. So the remark holds for both readings.

The sign comparison is not in the source. -/
def mappingComplexHomology : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A]
    (X Y : ChainComplex A ℤ) (C : ChainComplex AddCommGrpCat.{v} ℤ)
    (e : ∀ p : ℤ, C.X p ≃+ (∀ i : ℤ, X.X i ⟶ Y.X (i + p))),
    (∀ (p : ℤ) (x : C.X p) (i : ℤ),
      e (p - 1) (C.d p (p - 1) x) i =
        e p x i ≫ Y.d (i + p) (i + (p - 1)) -
          p.negOnePow • X.d i (i - 1) ≫ e p x (i - 1) ≫ (Y.XIsoOfEq (by lia)).hom) →
    ∀ n : ℤ,
      let shift (ε : ℤˣ) : ChainComplex A ℤ :=
        { X := fun i => Y.X (i + n)
          d := fun i j => ε • Y.d (i + n) (j + n)
          shape := fun i j h => by
            rw [Y.shape _ _ (fun h' => h (by simp only [ComplexShape.down_Rel] at h' ⊢; lia)),
              smul_zero]
          d_comp_d' := fun i j k _ _ => by simp }
      let homotopyClasses := HomotopyCategory.quotient A (ComplexShape.down ℤ)
      (∃ (ψ : C.cycles n ≃+ (X ⟶ shift n.negOnePow))
        (φ : C.homology n ≃+
          (homotopyClasses.obj X ⟶ homotopyClasses.obj (shift n.negOnePow))),
        (∀ (z : C.cycles n) (i : ℤ), (ψ z).f i = e n (C.iCycles n z) i) ∧
        ∀ z : C.cycles n, φ (C.homologyπ n z) = homotopyClasses.map (ψ z)) ∧
      ∃ α : shift n.negOnePow ≅ shift 1, ∀ i : ℤ, α.hom.f i = (i * n).negOnePow • 𝟙 (Y.X (i + n))

end HASpec
