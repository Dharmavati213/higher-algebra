module

public import HigherAlgebra.SimplicialAbelian.KanFibration
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import HigherAlgebra.DoldKan.MooreComplex
import HigherToposTheory.Chapter4.DoldKanMappingFibers
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Discrete simplicial abelian groups from the Dold–Kan construction

Let `T` be a chain complex of abelian groups that is exact in all positive degrees, and let `ρ` be
a surjection from `T.X 0` to an abelian group `G` whose kernel consists of the boundaries. We
construct a map from the simplicial abelian group attached to `T` to the constant one on `G`. It
extends `ρ`, and it is a trivial Kan fibration.

The Dold–Kan construction is left adjoint to the normalized Moore complex. So the map amounts to a
chain map from `T` to the normalized Moore complex of the constant object. This complex is `G` in
degree zero and vanishes in the other degrees, because the only element of a constant object with a
vanishing face is zero. The chain map is surjective with acyclic kernel, and the `HigherToposTheory`
library shows that such maps correspond to trivial Kan fibrations.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open HigherToposTheory.DoldKanMappingFibers HigherAlgebra.DoldKan
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

/-- The normalized Moore complex of a constant simplicial abelian group vanishes in positive
degrees. -/
theorem subsingleton_normalizedMooreComplex_const (G : AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (((normalizedMooreComplex AddCommGrpCat.{u}).obj
      ((SimplicialObject.const AddCommGrpCat.{u}).obj G)).X (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => objX_arrow_injective _ _ ?_
  have hx := Set.mem_range_self (f := (NormalizedMooreComplex.objX
    ((SimplicialObject.const AddCommGrpCat.{u}).obj G) (n + 1)).arrow) x
  rw [range_objX_arrow, SetLike.mem_coe, mem_positiveFaceKernel] at hx
  exact (hx 0).trans (map_zero _).symm

variable {T : ChainComplex AddCommGrpCat.{u} ℕ} {G : AddCommGrpCat.{u}}

/-- Let `T` be a chain complex of abelian groups that is exact in all positive degrees, and let `ρ`
be a surjection from `T.X 0` to `G` whose kernel consists of the boundaries. Then `ρ` extends to a
trivial Kan fibration from the simplicial abelian group attached to `T` to the constant simplicial
abelian group on `G`. -/
theorem exists_rlp_toSSet_map_const (ρ : T.X 0 ⟶ G) (hs : Function.Surjective ρ)
    (hρ : ∀ x, ρ x = 0 ↔ ∃ w : T.X 1, T.d 1 0 w = x) (hT : ∀ n : ℕ, T.ExactAt (n + 1)) :
    ∃ q : DoldKan.Γ₀.obj T ⟶ (SimplicialObject.const AddCommGrpCat.{u}).obj G,
      (∀ x, q.app (op ⦋0⦌) ((DoldKan.Γ₀.splitting T).ι 0 x) = ρ x) ∧
        SSet.modelCategoryQuillen.I.rlp (toSSet.map q) := by
  let B := (SimplicialObject.const AddCommGrpCat.{u}).obj G
  let N := normalizedMooreComplex AddCommGrpCat.{u}
  have hB := subsingleton_normalizedMooreComplex_const G
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : T.X 0 ⟶ (N.obj B).X 0,
      ρ' ≫ (NormalizedMooreComplex.objX B 0).arrow = ρ := by
    obtain ⟨j, -, hj⟩ := (ConcreteCategory.isIso_iff_bijective _).2
      ⟨objX_arrow_injective B 0, objX_zero_arrow_surjective B⟩
    exact ⟨ρ ≫ j, (Category.assoc _ _ _).trans ((congrArg (ρ ≫ ·) hj).trans (Category.comp_id ρ))⟩
  have hρ₀ (x : T.X 0) : ρ' x = 0 ↔ ρ x = 0 :=
    ((objX_arrow_injective B 0).eq_iff' (map_zero _)).symm.trans
      (iff_of_eq (congrArg (· = 0) (ConcreteCategory.congr_hom hρ' x)))
  -- the chain map that corresponds to the map of simplicial objects
  let g : T ⟶ N.obj B :=
    { f := fun n => match n with
        | 0 => ρ'
        | _ + 1 => 0
      comm' := by
        rintro _ j rfl
        ext x
        obtain _ | j := j
        · exact (map_zero ((N.obj B).d 1 0).hom).trans ((hρ₀ _).2 ((hρ _).2 ⟨x, rfl⟩)).symm
        · exact (hB j).elim _ _ }
  have hg (n : ℕ) : Function.Surjective (g.f n) := by
    obtain _ | n := n
    · intro y
      obtain ⟨x, hx⟩ := hs ((NormalizedMooreComplex.objX B 0).arrow y)
      exact ⟨x, objX_arrow_injective B 0 ((ConcreteCategory.congr_hom hρ' x).trans hx)⟩
    · exact fun y => ⟨0, (hB n).elim _ _⟩
  have hE : ChainRelAcyclic g := by
    rintro (_ | n) c hc hd
    · obtain ⟨w, hw⟩ := (hρ c).1 ((hρ₀ c).1 hc)
      exact ⟨w, (hB 0).elim _ _, hw⟩
    · have h := hT n
      rw [T.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp), ShortComplex.ab_exact_iff] at h
      obtain ⟨w, hw⟩ := h c hd
      exact ⟨w, (hB (n + 1)).elim _ _, hw⟩
  let adj := Γ₀NormalizedMooreComplexAdjunction AddCommGrpCat.{u}
  let u := normalizedMooreComplexΓ₀Iso AddCommGrpCat.{u}
  let q := (adj.homEquiv T B).symm g
  have hq : u.hom.app T ≫ N.map q = g :=
    (adj.homEquiv_unit T B q).symm.trans ((adj.homEquiv T B).apply_symm_apply g)
  have w : N.map q ≫ (Iso.refl (N.obj B)).hom = (u.app T).symm.hom ≫ g := by
    rw [← hq]
    simp
  refine ⟨q, fun x => ?_, rlp_boundary_of_normalizedMooreComplex q
    (fun n => surjective_f_of_arrow_iso _ _ w n (hg n)) (chainRelAcyclic_of_arrow_iso _ _ w hE)⟩
  have hι : (NormalizedMooreComplex.objX (DoldKan.Γ₀.obj T) 0).arrow ((u.hom.app T).f 0 x) =
      (DoldKan.Γ₀.splitting T).ι 0 x :=
    ConcreteCategory.congr_hom ((normalizedMooreComplexΓ₀Iso_hom_app_f_arrow _ T 0).trans
      ((DoldKan.Γ₀.splitting T).cofan_inj_id 0)) x
  rw [← hι]
  refine (normalizedMooreComplex_map_f_arrow_apply q 0 _).symm.trans ?_
  exact (congrArg (fun k : T ⟶ N.obj B => (NormalizedMooreComplex.objX B 0).arrow (k.f 0 x))
    hq).trans (ConcreteCategory.congr_hom hρ' x)

end HigherAlgebra.SimplicialAbelian
