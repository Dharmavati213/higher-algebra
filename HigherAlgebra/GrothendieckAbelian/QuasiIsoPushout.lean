module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# Pushouts of quasi-isomorphisms along monomorphisms

In complexes over an abelian category, the pushout of a quasi-isomorphism `g : K ⟶ K'` along a
monomorphism `i : K ⟶ L` is a quasi-isomorphism `g' : L ⟶ L'`. The pushout square gives a short
exact sequence `K ⟶ L ⊞ K' ⟶ L'`. It receives a map from the sequence `K ⟶ L ⊞ K ⟶ L` for the
identity of `K` in place of `g`. This map is a quasi-isomorphism on the first two terms, hence also
on the third.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.GrothendieckAbelian

variable {A : Type*} [Category* A] [Abelian A] {ι : Type*} {c : ComplexShape ι}

private theorem quasiIso_biprod_map_id (L : HomologicalComplex A c) {K K' : HomologicalComplex A c}
    (g : K ⟶ K') [QuasiIso g] : QuasiIso (biprod.map (𝟙 L) g) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := HomologicalComplex.homologyFunctor A c n
  have : IsIso (H.map g) := inferInstanceAs (IsIso (HomologicalComplex.homologyMap g n))
  change IsIso (H.map (biprod.map (𝟙 L) g))
  refine ⟨H.map biprod.fst ≫ H.map biprod.inl +
    H.map biprod.snd ≫ inv (H.map g) ≫ H.map biprod.inr, ?_, ?_⟩
  · rw [Preadditive.comp_add, ← H.map_comp_assoc, ← H.map_comp_assoc, biprod.map_fst,
      biprod.map_snd, H.map_comp _ g, Category.assoc, IsIso.hom_inv_id_assoc, Category.comp_id,
      ← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id]
  · rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, ← H.map_comp,
      ← H.map_comp biprod.inr, biprod.inl_map, biprod.inr_map, Category.id_comp, H.map_comp g,
      IsIso.inv_hom_id_assoc, ← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id]

/-- The pushout of a quasi-isomorphism along a monomorphism is a quasi-isomorphism. -/
theorem quasiIso_of_isPushout_of_mono {K L K' L' : HomologicalComplex A c} {i : K ⟶ L}
    {g : K ⟶ K'} {g' : L ⟶ L'} {i' : K' ⟶ L'} (sq : IsPushout i g g' i') [Mono i] [QuasiIso g] :
    QuasiIso g' := by
  have sq₀ : IsPushout i (𝟙 K) (𝟙 L) i := IsPushout.of_vert_isIso ⟨by simp⟩
  have h₀ : sq₀.shortComplex.ShortExact :=
    { exact := sq₀.exact_shortComplex
      mono_f := inferInstanceAs (Mono (biprod.lift i (-𝟙 K)))
      epi_g := sq₀.epi_shortComplex_g }
  have h : sq.shortComplex.ShortExact :=
    { exact := sq.exact_shortComplex
      mono_f := inferInstanceAs (Mono (biprod.lift i (-g)))
      epi_g := sq.epi_shortComplex_g }
  let φ : sq₀.shortComplex ⟶ sq.shortComplex :=
    { τ₁ := 𝟙 K
      τ₂ := biprod.map (𝟙 L) g
      τ₃ := g'
      comm₁₂ := by
        change 𝟙 K ≫ biprod.lift i (-g) = biprod.lift i (-𝟙 K) ≫ biprod.map (𝟙 L) g
        exact biprod.hom_ext _ _ (by simp) (by simp)
      comm₂₃ := by
        change biprod.map (𝟙 L) g ≫ biprod.desc g' i' = biprod.desc (𝟙 L) i ≫ g'
        exact biprod.hom_ext' _ _ (by simp) (by simp [sq.w]) }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ h₀ h
    (inferInstanceAs (QuasiIso (𝟙 K))) (quasiIso_biprod_map_id L g)

end HigherAlgebra.GrothendieckAbelian
