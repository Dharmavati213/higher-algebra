module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.OfBiproducts
import Mathlib.CategoryTheory.Limits.Constructions.ZeroObjects

/-!
# The sum of morphisms defined by the identity matrix

In a category with zero morphisms, binary products and binary coproducts, the identity matrix is a
map `X ⨿ Y ⟶ X ⨯ Y`. If all these maps are isomorphisms, two morphisms `f g : X ⟶ Y` have a sum

`X ⟶ X ⨯ X ⟶ Y ⨯ Y ⟶ Y ⨿ Y ⟶ Y`.

This sum makes each hom set a commutative monoid and composition is bilinear for it. It is the
addition of every preadditive structure. A category with finite products admits a preadditive
structure exactly when it also has finite coproducts and a zero object, the identity matrices are
invertible and every morphism has a negative.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HigherAlgebra.Additive

variable {A : Type u} [Category.{v} A]

section Zero

variable [HasZeroMorphisms A] [HasBinaryProducts A] [HasBinaryCoproducts A]

/-- The map from the coproduct to the product given by the identity matrix. -/
noncomputable abbrev identityMatrix (X Y : A) : X ⨿ Y ⟶ X ⨯ Y :=
  coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 Y))

/-- The sum of two morphisms through the inverse of the identity matrix. -/
noncomputable abbrev matrixSum {X Y : A} [IsIso (identityMatrix Y Y)] (f g : X ⟶ Y) :
    X ⟶ Y :=
  prod.lift (𝟙 X) (𝟙 X) ≫ prod.map f g ≫ inv (identityMatrix Y Y) ≫ coprod.desc (𝟙 Y) (𝟙 Y)

private noncomputable def identityMatrixIso (X Y : A) [IsIso (identityMatrix X Y)] :
    X ⨿ Y ≅ X ⨯ Y :=
  asIso (identityMatrix X Y)

/-- Invertible identity matrices make products into biproducts. -/
theorem hasBinaryBiproducts_of_isIso_identityMatrix [∀ X Y : A, IsIso (identityMatrix X Y)] :
    HasBinaryBiproducts A where
  has_binary_biproduct X Y := .mk
    { bicone :=
        { pt := X ⨯ Y, fst := prod.fst, snd := prod.snd
          inl := prod.lift (𝟙 X) 0, inr := prod.lift 0 (𝟙 Y) }
      isBilimit :=
        { isLimit := (prodIsProd X Y).ofIsoLimit (BinaryFan.ext (Iso.refl _) (by simp) (by simp))
          isColimit := (coprodIsCoprod X Y).ofIsoColimit
            (BinaryCofan.ext (identityMatrixIso X Y) (by simp [identityMatrixIso])
              (by simp [identityMatrixIso])) } }

section Biproducts

variable [HasBinaryBiproducts A]

/-- The identity matrix is the comparison from the coproduct to the product through the
biproduct. -/
theorem identityMatrix_eq_isoCoprod_inv_comp_isoProd_hom (X Y : A) :
    identityMatrix X Y = (biprod.isoCoprod X Y).inv ≫ (biprod.isoProd X Y).hom := by
  ext <;> simp [identityMatrix]

/-- Identity matrices are invertible in a category with binary biproducts. -/
theorem isIso_identityMatrix (X Y : A) : IsIso (identityMatrix X Y) := by
  rw [identityMatrix_eq_isoCoprod_inv_comp_isoProd_hom]; infer_instance

/-- The matrix sum computed with biproducts. -/
theorem matrixSum_eq_lift_desc {X Y : A} [IsIso (identityMatrix Y Y)] (f g : X ⟶ Y) :
    matrixSum f g = biprod.lift f g ≫ biprod.desc (𝟙 Y) (𝟙 Y) := by
  have h : inv (identityMatrix Y Y) =
      (biprod.isoProd Y Y).inv ≫ (biprod.isoCoprod Y Y).hom := by
    rw [← cancel_epi (identityMatrix Y Y), IsIso.hom_inv_id,
      identityMatrix_eq_isoCoprod_inv_comp_isoProd_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id]
  have h₁ : prod.lift (𝟙 X) (𝟙 X) ≫ prod.map f g ≫ (biprod.isoProd Y Y).inv =
      biprod.lift f g := by
    ext <;> simp
  have h₂ : (biprod.isoCoprod Y Y).hom ≫ coprod.desc (𝟙 Y) (𝟙 Y) =
      biprod.desc (𝟙 Y) (𝟙 Y) := by
    rw [← cancel_epi (biprod.isoCoprod Y Y).inv]; ext <;> simp
  simp only [matrixSum, h, Category.assoc, h₂]
  simp only [← h₁, Category.assoc]

end Biproducts

section Sum

variable [∀ X Y : A, IsIso (identityMatrix X Y)]

open SemiadditiveOfBinaryBiproducts

private noncomputable abbrev homMonoid (X Y : A) : AddCommMonoid (X ⟶ Y) :=
  letI := hasBinaryBiproducts_of_isIso_identityMatrix (A := A)
  addCommMonoidHomOfHasBinaryBiproducts X Y

private theorem homMonoid_add {X Y : A} (f g : X ⟶ Y) :
    (homMonoid X Y).add f g = matrixSum f g := by
  let := hasBinaryBiproducts_of_isIso_identityMatrix (A := A)
  exact (add_eq_left_addition f g).trans (matrixSum_eq_lift_desc f g).symm

/-- The matrix sum is associative. -/
theorem matrixSum_assoc {X Y : A} (f g h : X ⟶ Y) :
    matrixSum (matrixSum f g) h = matrixSum f (matrixSum g h) := by
  simp only [← homMonoid_add]; exact (homMonoid X Y).add_assoc f g h

/-- The matrix sum is commutative. -/
theorem matrixSum_comm {X Y : A} (f g : X ⟶ Y) : matrixSum f g = matrixSum g f := by
  simp only [← homMonoid_add]; exact (homMonoid X Y).add_comm f g

/-- The zero morphism is a right unit for the matrix sum. -/
theorem matrixSum_zero {X Y : A} (f : X ⟶ Y) : matrixSum f 0 = f := by
  rw [← homMonoid_add]; exact (homMonoid X Y).add_zero f

/-- The zero morphism is a left unit for the matrix sum. -/
theorem zero_matrixSum {X Y : A} (f : X ⟶ Y) : matrixSum 0 f = f := by
  rw [matrixSum_comm, matrixSum_zero]

/-- Postcomposition distributes over the matrix sum. -/
theorem matrixSum_comp {X Y Z : A} (f g : X ⟶ Y) (h : Y ⟶ Z) :
    matrixSum f g ≫ h = matrixSum (f ≫ h) (g ≫ h) := by
  let := hasBinaryBiproducts_of_isIso_identityMatrix (A := A)
  rw [← homMonoid_add, ← homMonoid_add]; exact add_comp f g h

/-- Precomposition distributes over the matrix sum. -/
theorem comp_matrixSum {X Y Z : A} (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ matrixSum g h = matrixSum (f ≫ g) (f ≫ h) := by
  let := hasBinaryBiproducts_of_isIso_identityMatrix (A := A)
  rw [← homMonoid_add, ← homMonoid_add]; exact comp_add f g h

/-- If every morphism has a negative, the matrix sum is the addition of a preadditive structure. -/
theorem exists_preadditive_add_eq_matrixSum
    (H : ∀ (X Y : A) (f : X ⟶ Y), ∃ g : X ⟶ Y, matrixSum f g = 0) :
    ∃ _ : Preadditive A, ∀ (X Y : A) (f g : X ⟶ Y), f + g = matrixSum f g :=
  ⟨{ homGroup := fun X Y =>
      letI := homMonoid X Y
      { homMonoid X Y with
        neg := fun f => (H X Y f).choose
        zsmul := letI : Neg (X ⟶ Y) := ⟨fun f => (H X Y f).choose⟩; zsmulRec
        neg_add_cancel := fun f => by
          change (homMonoid X Y).add _ f = 0
          exact ((homMonoid X Y).add_comm _ _).trans
            ((homMonoid_add f _).trans (H X Y f).choose_spec) }
     add_comp := fun X Y Z f g h => by
      change (homMonoid X Y).add f g ≫ h = (homMonoid X Z).add _ _
      rw [homMonoid_add, homMonoid_add, matrixSum_comp]
     comp_add := fun X Y Z f g h => by
      change f ≫ (homMonoid Y Z).add g h = (homMonoid X Z).add _ _
      rw [homMonoid_add, homMonoid_add, comp_matrixSum] },
    fun _ _ f g => homMonoid_add f g⟩

end Sum

end Zero

/-- The addition of any preadditive structure is the matrix sum. -/
theorem add_eq_matrixSum [Preadditive A] [HasBinaryProducts A] [HasBinaryCoproducts A]
    {X Y : A} [IsIso (identityMatrix Y Y)] (f g : X ⟶ Y) : f + g = matrixSum f g := by
  have : HasBinaryBiproducts A := .of_hasBinaryProducts
  rw [matrixSum_eq_lift_desc]; simp [biprod.lift_desc]

/-- A category with finite products admits a preadditive structure exactly when it has finite
coproducts, a zero object, invertible identity matrices and negatives for the matrix sum. -/
theorem nonempty_preadditive_iff (A : Type u) [Category.{v} A] [HasFiniteProducts A] :
    Nonempty (Preadditive A) ↔
      ∃ (_ : HasFiniteCoproducts A) (_ : HasZeroObject A) (_ : HasZeroMorphisms A)
        (_ : ∀ X Y : A, IsIso (identityMatrix X Y)),
        ∀ (X Y : A) (f : X ⟶ Y), ∃ g : X ⟶ Y, matrixSum f g = 0 := by
  constructor
  · rintro ⟨_⟩
    have : HasFiniteBiproducts A := .of_hasFiniteProducts
    have : HasBinaryBiproducts A := hasBinaryBiproducts_of_finite_biproducts A
    have (X Y : A) : IsIso (identityMatrix X Y) := isIso_identityMatrix X Y
    exact ⟨inferInstance, hasZeroObject_of_hasFiniteBiproducts A, inferInstance, inferInstance,
      fun X Y f => ⟨-f, (add_eq_matrixSum f (-f)).symm.trans (add_neg_cancel f)⟩⟩
  · rintro ⟨_, _, _, _, H⟩
    exact ⟨(exists_preadditive_add_eq_matrixSum H).choose⟩

end HigherAlgebra.Additive
