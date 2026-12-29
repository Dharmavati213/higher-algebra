module

public import HigherAlgebra.DoldKan.QuasiInverse
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# The normalized Moore complex as a normalization

For a simplicial object `X` of an abelian category, the normalized Moore complex consists of the
intersections of the kernels of the faces `d_1, …, d_n`. It is a normalization of `X`, naturally in
`X`. This determines the functor `normalizedMooreComplex` up to isomorphism.

A chain complex `L` and the normalized Moore complex of `Γ₀.obj L` are two normalizations of
`Γ₀.obj L`. The isomorphism between them is the unit of an adjunction between the Dold–Kan
construction `Γ₀` and the functor `normalizedMooreComplex`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Normalization

/-- The normalized Moore complex is a normalization. -/
@[simps i r]
noncomputable def moore (X : SimplicialObject A) :
    Normalization X ((normalizedMooreComplex A).obj X) where
  i := inclusionOfMooreComplexMap X
  r := PInftyToNormalizedMooreComplex X
  retract := (splitMonoInclusionOfMooreComplexMap X).id
  r_i := PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X

/-- In degree `n` the map `i` is the inclusion of a subobject of `X _⦋n⦌`. -/
theorem moore_i_f (X : SimplicialObject A) (n : ℕ) :
    (moore X).i.f n = (NormalizedMooreComplex.objX X n).arrow :=
  inclusionOfMooreComplexMap_f X n

/-- The normalization of `X` by its normalized Moore complex is natural in `X`. -/
theorem moore_naturality {X Y : SimplicialObject A} (f : X ⟶ Y) :
    (normalizedMooreComplex A).map f ≫ (moore Y).i =
      (moore X).i ≫ AlternatingFaceMapComplex.map f :=
  (inclusionOfMooreComplex A).naturality f

end Normalization

/-- A functor `N` is isomorphic to the normalized Moore complex exactly when `N.obj X` is a
normalization of `X`, naturally in `X`. -/
theorem nonempty_iso_normalizedMooreComplex_iff (N : SimplicialObject A ⥤ ChainComplex A ℕ) :
    Nonempty (N ≅ normalizedMooreComplex A) ↔
      ∃ s : ∀ X, Normalization X (N.obj X), ∀ ⦃X Y : SimplicialObject A⦄ (f : X ⟶ Y),
        N.map f ≫ (s Y).i = (s X).i ≫ AlternatingFaceMapComplex.map f := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun X => (Normalization.moore X).ofIso (e.app X), fun X Y f => ?_⟩
    have h := e.hom.naturality f
    simp only [Normalization.ofIso_i, Iso.app_hom, Category.assoc,
      ← Normalization.moore_naturality]
    rw [reassoc_of% h]
  · rintro ⟨s, hs⟩
    exact ⟨Normalization.natIso (F := 𝟭 _) s Normalization.moore hs
      fun _ _ => Normalization.moore_naturality⟩

variable (A)

/-- A chain complex `L` is isomorphic to the normalized Moore complex of `Γ₀.obj L`. -/
noncomputable def normalizedMooreComplexΓ₀Iso :
    𝟭 (ChainComplex A ℕ) ≅ Γ₀ ⋙ normalizedMooreComplex A :=
  Normalization.natIso (F := Γ₀) Normalization.gamma
    (fun L => Normalization.moore (Γ₀.obj L)) (fun _ _ => Normalization.gamma_naturality)
    (fun _ _ f => Normalization.moore_naturality (Γ₀.map f))

/-- The isomorphism from `L` to the normalized Moore complex of `Γ₀.obj L`, followed by the
inclusion in `Γ₀.obj L`, is the inclusion of the summand of the identity in every degree. -/
theorem normalizedMooreComplexΓ₀Iso_hom_app_f_arrow (L : ChainComplex A ℕ) (n : ℕ) :
    ((normalizedMooreComplexΓ₀Iso A).hom.app L).f n ≫
        (NormalizedMooreComplex.objX (Γ₀.obj L) n).arrow =
      ((Γ₀.splitting L).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌)) := by
  have h := HomologicalComplex.congr_hom
    ((Normalization.gamma L).iso_hom_i (Normalization.moore (Γ₀.obj L))) n
  rwa [HomologicalComplex.comp_f, Normalization.moore_i_f, Normalization.gamma_i_f] at h

/-- The Dold–Kan construction is left adjoint to the normalized Moore complex. The unit is the
isomorphism `normalizedMooreComplexΓ₀Iso`. -/
noncomputable def Γ₀NormalizedMooreComplexAdjunction :
    (Γ₀ : ChainComplex A ℕ ⥤ _) ⊣ normalizedMooreComplex A :=
  (CategoryTheory.Equivalence.mk (normalizedMooreComplex A) Γ₀
    (Abelian.DoldKan.equivalence (A := A)).unitIso
    (normalizedMooreComplexΓ₀Iso A).symm).symm.toAdjunction

/-- The unit of the adjunction is the isomorphism `normalizedMooreComplexΓ₀Iso`. -/
theorem Γ₀NormalizedMooreComplexAdjunction_unit :
    (Γ₀NormalizedMooreComplexAdjunction A).unit = (normalizedMooreComplexΓ₀Iso A).hom :=
  rfl

end HigherAlgebra.DoldKan
