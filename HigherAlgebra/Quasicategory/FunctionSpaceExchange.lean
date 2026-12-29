module

public import HigherToposTheory.Chapter3.CartesianExponentials

/-!
# Exchange of the variables of a function complex

For simplicial sets `A`, `B` and `Y`, the map `ihomExchange A B Y` from `Fun(A, Fun(B, Y))` to
`Fun(B, Fun(A, Y))` exchanges the two variables. It is natural in `Y`
(`ihomExchange_naturality`), its inverse is `ihomExchange B A Y`
(`ihomExchange_comp_ihomExchange`), and its value at a vertex of `B` is composition with the
evaluation at this vertex (`ihomExchange_evalAtVertex`).
-/

@[expose] public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory (comp_evalAtVertex evalAtVertex)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The exchange of the two variables of a map with values in a function complex. -/
noncomputable def ihomExchange (A B Y : SSet.{u}) :
    (ihom A).obj ((ihom B).obj Y) ⟶ (ihom B).obj ((ihom A).obj Y) :=
  curry (curry ((α_ _ _ _).inv ≫ (β_ A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    B ◁ (ihom.ev A).app _ ≫ (ihom.ev B).app Y))

/-- The exchange of the first two of three factors. -/
private noncomputable def exchangeFactors (A B T : SSet.{u}) : A ⊗ (B ⊗ T) ⟶ B ⊗ (A ⊗ T) :=
  (α_ _ _ _).inv ≫ (β_ A B).hom ▷ _ ≫ (α_ _ _ _).hom

private theorem exchangeFactors_eq (A B T : SSet.{u}) : exchangeFactors A B T =
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) := by
  unfold exchangeFactors
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

@[reassoc]
private theorem exchangeFactors_comp (A B T : SSet.{u}) :
    exchangeFactors A B T ≫ exchangeFactors B A T = 𝟙 _ := by
  rw [exchangeFactors_eq, exchangeFactors_eq]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The map of three variables given by an exchanged map. -/
private theorem uncurry_uncurry_ihomExchange {A B T Y : SSet.{u}}
    (f : T ⟶ (ihom A).obj ((ihom B).obj Y)) :
    uncurry (uncurry (f ≫ ihomExchange A B Y)) =
      exchangeFactors A B T ≫ uncurry (uncurry f) := by
  have h : A ◁ (B ◁ f) ≫ exchangeFactors A B _ = exchangeFactors A B T ≫ B ◁ (A ◁ f) := by
    rw [exchangeFactors_eq, exchangeFactors_eq]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  have hf : uncurry (uncurry f) = B ◁ (A ◁ f) ≫ B ◁ (ihom.ev A).app _ ≫ (ihom.ev B).app Y := by
    rw [uncurry_eq, uncurry_eq, whiskerLeft_comp, Category.assoc]
  rw [uncurry_natural_left, ihomExchange, uncurry_curry, uncurry_natural_left, uncurry_curry, hf,
    ← reassoc_of% h]
  simp only [exchangeFactors, Category.assoc]

private theorem uncurry_uncurry_ihomExchange_self (A B Y : SSet.{u}) :
    uncurry (uncurry (ihomExchange A B Y)) = exchangeFactors A B _ ≫ uncurry (uncurry (𝟙 _)) := by
  rw [← uncurry_uncurry_ihomExchange, Category.id_comp]

/-- Exchanging the variables twice gives the identity. -/
@[reassoc (attr := simp)]
theorem ihomExchange_comp_ihomExchange (A B Y : SSet.{u}) :
    ihomExchange A B Y ≫ ihomExchange B A Y = 𝟙 _ := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_ihomExchange, uncurry_uncurry_ihomExchange_self, exchangeFactors_comp_assoc]

/-- The exchange of variables is natural in the target. -/
@[reassoc]
theorem ihomExchange_naturality {A B Y Z : SSet.{u}} (f : Y ⟶ Z) :
    (ihom A).map ((ihom B).map f) ≫ ihomExchange A B Z =
      ihomExchange A B Y ≫ (ihom B).map ((ihom A).map f) := by
  apply uncurry_injective
  apply uncurry_injective
  have h : uncurry ((ihom A).map ((ihom B).map f)) = uncurry (𝟙 _) ≫ (ihom B).map f := by
    rw [← uncurry_natural_right, Category.id_comp]
  rw [uncurry_uncurry_ihomExchange, uncurry_natural_right, uncurry_natural_right,
    uncurry_uncurry_ihomExchange_self, h, uncurry_natural_right, Category.assoc]

/-- The value of an exchanged map at a vertex `b` is composition with the evaluation at `b`. -/
@[reassoc]
theorem ihomExchange_evalAtVertex (A : SSet.{u}) {B : SSet.{u}} (Y : SSet.{u}) (b : B _⦋0⦌) :
    ihomExchange A B Y ≫ evalAtVertex b _ = (ihom A).map (evalAtVertex b Y) := by
  apply uncurry_injective
  have h : A ◁ lift (SSet.const b) (𝟙 ((ihom A).obj ((ihom B).obj Y))) ≫ exchangeFactors A B _ =
      lift (SSet.const b) (𝟙 _) := by
    rw [exchangeFactors_eq]
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [comp_evalAtVertex, uncurry_natural_left, uncurry_uncurry_ihomExchange_self, reassoc_of% h,
    ← comp_evalAtVertex, ← uncurry_natural_right, Category.id_comp]

/-- A family of maps `f` from `A` to `Y` gives a family of maps to `Fun(B, Y)` whose values are
constant. If the variables are exchanged, this is the family that does not depend on `B`. -/
theorem comp_map_curry_snd_ihomExchange {A T Y : SSet.{u}} (B : SSet.{u})
    (f : T ⟶ (ihom A).obj Y) :
    f ≫ (ihom A).map (curry (snd B Y)) ≫ ihomExchange A B Y = curry (snd B T ≫ f) := by
  apply uncurry_injective
  apply uncurry_injective
  have h : exchangeFactors A B T ≫ snd _ _ = A ◁ snd B T := by
    rw [exchangeFactors_eq]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, uncurry_uncurry_ihomExchange, uncurry_natural_right, uncurry_curry,
    uncurry_natural_left, uncurry_natural_left, uncurry_curry, whiskerLeft_snd, reassoc_of% h]

end HigherAlgebra.Quasicategory
