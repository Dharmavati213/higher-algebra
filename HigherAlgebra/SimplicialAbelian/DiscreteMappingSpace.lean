module

public import HigherAlgebra.Homology.MappingComplexChainMaps
public import HigherAlgebra.Homology.NonnegativeTruncation
public import HigherAlgebra.SimplicialAbelian.KanFibration
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import HigherAlgebra.Homology.HomotopyClassesHomology
import HigherAlgebra.Homology.MappingComplexProjective
import HigherAlgebra.SimplicialAbelian.DiscreteQuotient

/-!
# Discrete mapping spaces of chain complexes

Let `P` and `Q` be chain complexes indexed by the integers in an abelian category. Suppose that `P`
consists of projective objects and vanishes below degree `n`, and that the homology of `Q` vanishes
above degree `n`. The mapping space of `P` and `Q` is the simplicial abelian group attached to the
truncation of the mapping complex to nonnegative degrees. We show that it has a trivial Kan
fibration to the constant simplicial abelian group on the group of maps from `H_n(P)` to `H_n(Q)`.

The elements of degree zero in the truncation are the chain maps, and the boundaries are the chain
maps that are homotopic to zero. A chain map is homotopic to zero exactly when it is zero on
homology in degree `n`, and every map on homology comes from a chain map. In positive degrees the
mapping complex is exact.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open HigherAlgebra.MappingComplex HigherAlgebra.Homology
open scoped Simplicial

universe v u

namespace HigherAlgebra.SimplicialAbelian

variable {A : Type u} [Category.{v} A] [Abelian A] {P Q : ChainComplex A ℤ}
  {C : ChainComplex AddCommGrpCat.{v} ℤ} (e : ∀ p : ℤ, C.X p ≃+ Family P Q p)
  (he : ∀ (p : ℤ) (x : C.X p),
    e (p - 1) (C.d p (p - 1) x) = differential (sub_add_cancel p 1) (e p x))
  (n : ℤ) (hP : ∀ k, Projective (P.X k)) (hP' : ∀ k < n, IsZero (P.X k))
  (hQ : ∀ k > n, IsZero (Q.homology k))

include he hP hP' hQ in
/-- Let `P` be a complex of projective objects that vanishes below degree `n`, and let `Q` have no
homology above degree `n`. Let `T` be the truncation of the mapping complex to nonnegative degrees.
The simplicial abelian group attached to `T` has a trivial Kan fibration to the constant one on the
group of maps from `H_n(P)` to `H_n(Q)`. It sends the vertex given by a chain map to the induced map
on homology. -/
theorem exists_rlp_mappingSpace_homology {T : ChainComplex AddCommGrpCat.{v} ℕ}
    {i : ∀ k : ℕ, T.X k ⟶ C.X k} (hT : IsNonnegativeTruncation i) :
    ∃ q : DoldKan.Γ₀.obj T ⟶ (SimplicialObject.const AddCommGrpCat.{v}).obj
        (AddCommGrpCat.of (P.homology n ⟶ Q.homology n)),
      (∀ (x : T.X 0) (f : P ⟶ Q), e (0 : ℕ) (i 0 x) = ofHom f →
        q.app (op ⦋0⦌) ((DoldKan.Γ₀.splitting T).ι 0 x) = HomologicalComplex.homologyMap f n) ∧
      SSet.modelCategoryQuillen.I.rlp (toSSet.map q) := by
  -- the elements of degree zero in the truncation are the chain maps
  have h₀ (c : C.X (0 : ℕ)) : (∃ x, i 0 x = c) ↔ ∃ f : P ⟶ Q, ofHom f = e (0 : ℕ) c := by
    rw [hT.exists_eq_iff, ← (e (-1)).map_eq_zero_iff]
    refine Iff.trans (iff_of_eq (congrArg (· = 0) (he 0 c))) ?_
    exact differential_eq_zero_iff_exists_ofHom (neg_add_cancel 1) _
  choose f hf using fun x : T.X 0 => (h₀ (i 0 x)).1 ⟨x, rfl⟩
  let ρ : T.X 0 →+ (P.homology n ⟶ Q.homology n) :=
    AddMonoidHom.mk' (fun x => HomologicalComplex.homologyMap (f x) n) fun x y => by
      rw [← HomologicalComplex.homologyMap_add]
      refine congrArg (HomologicalComplex.homologyMap · n) (ofHom_injective ?_)
      rw [map_add, hf, hf, hf, map_add]
      exact map_add _ _ _
  have hρ (x : T.X 0) (g : P ⟶ Q) (hg : e (0 : ℕ) (i 0 x) = ofHom g) :
      ρ x = HomologicalComplex.homologyMap g n :=
    congrArg (HomologicalComplex.homologyMap · n) (ofHom_injective ((hf x).trans hg))
  have hs : Function.Surjective ρ := fun γ => by
    obtain ⟨g, hg⟩ := exists_homologyMap_eq_of_projective n hP hP' hQ γ
    obtain ⟨c, hc⟩ := (e (0 : ℕ)).surjective (ofHom g)
    obtain ⟨x, rfl⟩ := (h₀ c).2 ⟨g, hc.symm⟩
    exact ⟨x, (hρ x g hc).trans hg⟩
  have hk (x : T.X 0) : ρ x = 0 ↔ ∃ w : T.X 1, T.d 1 0 w = x := by
    refine (nonempty_homotopy_zero_iff_homologyMap_eq_zero n hP hP' hQ (f x)).symm.trans ?_
    refine Iff.trans ?_ (hT.exists_d_eq_iff 0 x).symm
    refine (exists_differential_eq_ofHom_iff (zero_add 1) (f x)).symm.trans ?_
    refine (e 1).surjective.exists.trans (exists_congr fun y => ?_)
    rw [hf]
    exact (iff_of_eq (congrArg (· = _) (he 1 y).symm)).trans (e (0 : ℕ)).injective.eq_iff
  obtain ⟨q, hq, hq'⟩ := exists_rlp_toSSet_map_const (T := T)
    (G := AddCommGrpCat.of (P.homology n ⟶ Q.homology n)) (AddCommGrpCat.ofHom ρ) hs hk
    fun k => hT.exactAt k (exactAt_of_family_of_projective e he n hP hP' hQ _ (by lia))
  exact ⟨q, fun x g hg => (hq x).trans (hρ x g hg), hq'⟩

end HigherAlgebra.SimplicialAbelian
