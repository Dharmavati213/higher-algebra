module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HASpec

/-- Higher Algebra, Remark 1.2.3.4. Let `A` be an abelian category.
* The inclusion of the chain complexes that vanish in negative degrees has a right adjoint `τ`.
  For every right adjoint and every complex `M`, the counit `τ M ⟶ M` is an isomorphism in
  positive degrees and a kernel of `M.d 0 (-1)` in degree zero.
* The inclusion of the chain complexes that vanish in positive degrees has a left adjoint `τ`.
  For every left adjoint and every complex `M`, the unit `M ⟶ τ M` is an isomorphism in negative
  degrees and a cokernel of `M.d 1 0` in degree zero.

The first item gives the printed complex. Its terms in negative degrees are zero because it lies in
the subcategory, and its differentials are determined because the counit is a chain map and a
monomorphism in each degree. The source does not print the terms of the left adjoint. The second
item states the dual ones. -/
def chainTruncation : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let nonneg : ObjectProperty (ChainComplex A ℤ) := fun K => ∀ k < 0, IsZero (K.X k)
    let nonpos : ObjectProperty (ChainComplex A ℤ) := fun K => ∀ k > 0, IsZero (K.X k)
    (nonneg.ι.IsLeftAdjoint ∧ ∀ (τ : ChainComplex A ℤ ⥤ nonneg.FullSubcategory)
        (adj : nonneg.ι ⊣ τ) (M : ChainComplex A ℤ),
      let ε : (τ.obj M).obj ⟶ M := adj.counit.app M
      (∀ n > 0, IsIso (ε.f n)) ∧
        ∃ w : ε.f 0 ≫ M.d 0 (-1) = 0, Nonempty (IsLimit (KernelFork.ofι (ε.f 0) w))) ∧
    nonpos.ι.IsRightAdjoint ∧ ∀ (τ : ChainComplex A ℤ ⥤ nonpos.FullSubcategory)
        (adj : τ ⊣ nonpos.ι) (M : ChainComplex A ℤ),
      let η : M ⟶ (τ.obj M).obj := adj.unit.app M
      (∀ n < 0, IsIso (η.f n)) ∧
        ∃ w : M.d 1 0 ≫ η.f 0 = 0, Nonempty (IsColimit (CokernelCofork.ofπ (η.f 0) w))

end HASpec
