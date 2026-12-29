module

public import HigherAlgebra.DoldKan.MooreComplex

/-!
# The identity summand of the Dold–Kan construction

Let `L` be a chain complex in an abelian category. The summand `L.X n` of `(Γ₀.obj L) _⦋n⦌` that
belongs to the identity of `⦋n⦌` is the term of degree `n` of the normalized Moore complex, as a
subobject. On these summands the face `d_0` is the differential of `L`. There is exactly one natural
isomorphism from `L` to the normalized Moore complex of `Γ₀.obj L` that is compatible with the
inclusions.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
  (L : ChainComplex C ℕ) (n : ℕ)

/-- The inclusion of the summand of the identity is a monomorphism. -/
theorem mono_inj_id :
    Mono (((Γ₀.splitting L).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌))) :=
  Normalization.gamma_i_f L n ▸ (Normalization.gamma L).mono_i_f n

/-- The face `d_0` restricts to the differential on the summands of the identities. -/
theorem inj_id_comp_δ_zero :
    ((Γ₀.splitting L).cofan (op ⦋n + 1⦌)).inj (Splitting.IndexSet.id (op ⦋n + 1⦌)) ≫
        (Γ₀.obj L).δ 0 =
      L.d (n + 1) n ≫ ((Γ₀.splitting L).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌)) := by
  rw [← Normalization.gamma_i_f, ← Normalization.gamma_i_f]
  exact ((Normalization.gamma L).d_i_f n).symm

end Preadditive

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The summand of the identity and the term of the normalized Moore complex are the same
subobject. -/
theorem mk_inj_id_eq_objX (L : ChainComplex A ℕ) (n : ℕ) :
    have := mono_inj_id L n
    Subobject.mk (((Γ₀.splitting L).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌))) =
      NormalizedMooreComplex.objX (Γ₀.obj L) n := by
  have := mono_inj_id L n
  refine Eq.trans ?_ (Subobject.mk_arrow _)
  exact Subobject.mk_eq_mk_of_comm _ _
    ((HomologicalComplex.eval A _ n).mapIso ((normalizedMooreComplexΓ₀Iso A).app L))
    (normalizedMooreComplexΓ₀Iso_hom_app_f_arrow A L n)

variable (A) in
/-- There is exactly one natural isomorphism from a chain complex `L` to the normalized Moore
complex of `Γ₀.obj L` that is compatible with the inclusions in `Γ₀.obj L`. -/
theorem existsUnique_normalizedMooreComplexΓ₀Iso :
    ∃! u : 𝟭 (ChainComplex A ℕ) ≅ Γ₀ ⋙ normalizedMooreComplex A,
      ∀ (L : ChainComplex A ℕ) (n : ℕ),
        (u.hom.app L).f n ≫ (NormalizedMooreComplex.objX (Γ₀.obj L) n).arrow =
          ((Γ₀.splitting L).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌)) := by
  refine ⟨normalizedMooreComplexΓ₀Iso A, normalizedMooreComplexΓ₀Iso_hom_app_f_arrow A, ?_⟩
  intro u hu
  ext L n
  exact (cancel_mono (NormalizedMooreComplex.objX (Γ₀.obj L) n).arrow).1
    ((hu L n).trans (normalizedMooreComplexΓ₀Iso_hom_app_f_arrow A L n).symm)

end HigherAlgebra.DoldKan
