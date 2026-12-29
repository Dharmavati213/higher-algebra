module

public import HigherAlgebra.Homology.MappingComplex
import HigherAlgebra.Homology.HomotopyLifting

/-!
# Chain maps in the mapping complex

Let `M` and `N` be chain complexes indexed by the integers. A chain map from `M` to `N` gives a
family of morphisms of degree zero. We show that these families are exactly the cycles of degree
zero in the mapping complex, and that such a family is a boundary exactly when the chain map is
homotopic to zero.

The file `HigherAlgebra.Homology.MappingComplexHomology` has the version in general degree, for
chain maps from `M` to a shifted complex.
-/

@[expose] public section

open CategoryTheory CochainComplex.HomComplex

universe v u

namespace HigherAlgebra.MappingComplex

variable {A : Type u} [Category.{v} A] [Preadditive A] {M N : ChainComplex A ℤ}

/-- The family of degree zero that consists of the components of a chain map. -/
def ofHom : (M ⟶ N) →+ Family M N 0 where
  toFun f n := f.f n ≫ (N.XIsoOfEq (add_zero n).symm).hom
  map_zero' := by
    ext n
    simp
  map_add' f g := by
    ext n
    simp

theorem ofHom_apply (f : M ⟶ N) (n : ℤ) :
    ofHom f n = f.f n ≫ (N.XIsoOfEq (add_zero n).symm).hom := rfl

/-- A chain map is determined by its family. -/
theorem ofHom_injective : Function.Injective (ofHom : (M ⟶ N) → Family M N 0) := by
  intro f g h
  ext n
  exact (cancel_mono (N.XIsoOfEq (add_zero n).symm).hom).1 (congrFun h n)

/-- The family of the identity map is the identity family. -/
theorem ofHom_id (M : ChainComplex A ℤ) : ofHom (𝟙 M) = identity M := by
  ext n
  simp [ofHom_apply, identity]

/-- The cochain attached to the family of a chain map is the cochain of the regraded map. -/
theorem toCochain_ofHom (f : M ⟶ N) :
    toCochain (add_zero 0) (ofHom f) =
      Cochain.ofHom ((ChainComplex.cochainComplexEquivalence A).functor.map f) := by
  ext i
  rw [toCochain_v, Cochain.ofHom_v]
  simp only [entry, ofHom_apply, Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]
  exact Category.comp_id _

/-- The families given by chain maps are the cycles of degree zero. -/
theorem differential_eq_zero_iff_exists_ofHom {q : ℤ} (h : q + 1 = 0) (x : Family M N 0) :
    differential h x = 0 ↔ ∃ f : M ⟶ N, ofHom f = x := by
  rw [← (toCochain_bijective h).1.eq_iff' (map_zero _), ← δ_toCochain (add_zero 0) h h]
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := Homology.exists_ofHom_eq_of_δ_eq_zero _ hx
    exact ⟨f, (toCochain_bijective (add_zero 0)).1 ((toCochain_ofHom f).trans hf)⟩
  · rintro ⟨f, rfl⟩
    rw [toCochain_ofHom, δ_ofHom]

/-- The family given by a chain map is a boundary exactly when the chain map is homotopic to
zero. -/
theorem exists_differential_eq_ofHom_iff (h : (0 : ℤ) + 1 = 1) (f : M ⟶ N) :
    (∃ y : Family M N 1, differential h y = ofHom f) ↔ Nonempty (Homotopy f 0) := by
  rw [Homology.nonempty_homotopy_iff_exists_cochain]
  refine (exists_congr fun y => ?_).trans (toCochain_bijective (add_neg_cancel 1)).2.exists.symm
  rw [← (toCochain_bijective (add_zero 0)).1.eq_iff, toCochain_ofHom,
    ← δ_toCochain (add_neg_cancel 1) (add_zero 0) h]
  simp [eq_comm]

end HigherAlgebra.MappingComplex
