module

public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Diagrams for relative slices

In HA 2.2.2.1 (pp. 200–201), the triangle for `p` says that it is a map
over `S` from the first projection to `q`. For each test object `Y` over
`S`, the two squares require the extension to lie over `S` and to restrict
to the pullback of `p` on `Y × K`. Restriction acts on the test factor alone.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.RelativeSlices

noncomputable section

variable {S X K : SSet.{u}} (q : X ⟶ S) (p : Over.mk (fst S K) ⟶ Over.mk q)

@[expose] public section

/-- The presheaf for the relative undercategory, extending along the right cone. -/
def underDiagrams : (Over S)ᵒᵖ ⥤ Type u where
  obj Y := { f : Y.unop.left ⊗ simplicialJoin K Δ[0] ⟶ X //
    f ≫ q = fst _ _ ≫ Y.unop.hom ∧
    Y.unop.left ◁ simplicialJoinInl K Δ[0] ≫ f = Y.unop.hom ▷ K ≫ p.left }
  map g := ↾fun f ↦ ⟨g.unop.left ▷ _ ≫ f.val, by
    rw [Category.assoc, f.property.1, whiskerRight_fst_assoc, Over.w], by
    rw [whisker_exchange_assoc, f.property.2, ← Category.assoc, ← comp_whiskerRight, Over.w]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf for the relative overcategory, extending along the left cone. -/
def overDiagrams : (Over S)ᵒᵖ ⥤ Type u where
  obj Y := { f : Y.unop.left ⊗ simplicialJoin Δ[0] K ⟶ X //
    f ≫ q = fst _ _ ≫ Y.unop.hom ∧
    Y.unop.left ◁ simplicialJoinInr Δ[0] K ≫ f = Y.unop.hom ▷ K ≫ p.left }
  map g := ↾fun f ↦ ⟨g.unop.left ▷ _ ≫ f.val, by
    rw [Category.assoc, f.property.1, whiskerRight_fst_assoc, Over.w], by
    rw [whisker_exchange_assoc, f.property.2, ← Category.assoc, ← comp_whiskerRight, Over.w]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end

end

end HigherAlgebra.RelativeSlices
