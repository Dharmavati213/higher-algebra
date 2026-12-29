module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The truncation of a chain complex to nonnegative degrees

Let `M` be a chain complex of modules indexed by the integers. This file describes the truncation of
`M` to the degrees `≥ 0` as a chain complex of abelian groups indexed by the natural numbers. It
consists of a complex `T` with homomorphisms `i n : T.X n →+ M.X n` that commute with the
differentials, are bijective in positive degrees, and identify `T.X 0` with the cycles of `M` of
degree `0`. Every complex `M` has a truncation, see `exists_isTruncation`.

A chain complex `K` indexed by the natural numbers can be extended by zero in negative degrees. The
predicate `IsChainMap M φ` says that the homomorphisms `φ n : K.X n →+ M.X n` form a chain map from
this extension to `M`. Such chain maps are the same as chain maps from `K` to the truncation.
-/

@[expose] public section

open CategoryTheory

universe v v' u

namespace HigherAlgebra.Homology

variable {k : Type u} [Ring k] (M : ChainComplex (ModuleCat.{v} k) ℤ)

/-- The homomorphisms `φ n` commute with the differentials, and `φ 0` has values in the cycles. -/
def IsChainMap {K : ChainComplex AddCommGrpCat.{v'} ℕ} (φ : ∀ n : ℕ, K.X n →+ M.X (n : ℤ)) :
    Prop :=
  (∀ (n : ℕ) (z : K.X (n + 1)), M.d (n + 1 : ℕ) n (φ (n + 1) z) = φ n (K.d (n + 1) n z)) ∧
    ∀ z : K.X 0, M.d (0 : ℕ) (-1) (φ 0 z) = 0

/-- The complex `T` with the homomorphisms `i n` is the truncation of `M` to degrees `≥ 0`. -/
structure IsTruncation (T : ChainComplex AddCommGrpCat.{v'} ℕ) (i : ∀ n : ℕ, T.X n →+ M.X (n : ℤ)) :
    Prop where
  /-- The homomorphisms commute with the differentials. -/
  map_d (n : ℕ) (t : T.X (n + 1)) :
    i n (T.d (n + 1) n t) = M.d (n + 1 : ℕ) n (i (n + 1) t)
  /-- They are bijective in positive degrees. -/
  bijective (n : ℕ) (h : 0 < n) : Function.Bijective (i n)
  /-- They are injective in degree `0`. -/
  injective_zero : Function.Injective (i 0)
  /-- The image in degree `0` consists of the cycles. -/
  exists_eq_iff (f : M.X (0 : ℕ)) : (∃ t, i 0 t = f) ↔ M.d (0 : ℕ) (-1) f = 0

namespace IsTruncation

variable {M} {T : ChainComplex AddCommGrpCat.{v'} ℕ} {i : ∀ n : ℕ, T.X n →+ M.X (n : ℤ)}
  (hi : IsTruncation M T i)
include hi

/-- The inclusion of the truncation is injective in all degrees. -/
theorem injective : ∀ n, Function.Injective (i n)
  | 0 => hi.injective_zero
  | n + 1 => (hi.bijective _ n.succ_pos).1

/-- The inclusion of the truncation is a chain map. -/
theorem isChainMap : IsChainMap M i :=
  ⟨fun n t => (hi.map_d n t).symm, fun t => (hi.exists_eq_iff _).1 ⟨t, rfl⟩⟩

variable {K : ChainComplex AddCommGrpCat.{v'} ℕ}

/-- A chain map to the truncation gives a chain map to `M`. -/
theorem isChainMap_comp (f : K ⟶ T) : IsChainMap M fun n => (i n).comp (f.f n).hom :=
  ⟨fun n z => (hi.map_d n _).symm.trans
      (congrArg (i n) (ConcreteCategory.congr_hom (f.comm (n + 1) n) z)),
    fun z => hi.isChainMap.2 (f.f 0 z)⟩

/-- Every chain map to `M` factors through the truncation. -/
theorem exists_hom {φ : ∀ n : ℕ, K.X n →+ M.X (n : ℤ)} (hφ : IsChainMap M φ) :
    ∃ f : K ⟶ T, ∀ n z, i n (f.f n z) = φ n z := by
  have hex : ∀ n z, ∃ t, i n t = φ n z
    | 0, z => (hi.exists_eq_iff _).2 (hφ.2 z)
    | n + 1, z => (hi.bijective _ n.succ_pos).2 _
  choose g hg using hex
  exact ⟨{ f := fun n => AddCommGrpCat.ofHom (AddMonoidHom.mk' (g n) fun a b =>
              hi.injective n (by rw [map_add, hg, hg, hg, map_add]))
           comm' := by
            rintro _ n rfl
            ext z
            apply hi.injective n
            change i n (T.d (n + 1) n (g (n + 1) z)) = i n (g n _)
            rw [hi.map_d, hg, hg]
            exact hφ.1 n z }, hg⟩

/-- Chain maps to the truncation are the same as chain maps to `M`. -/
noncomputable def homEquiv :
    (K ⟶ T) ≃ {φ : ∀ n : ℕ, K.X n →+ M.X (n : ℤ) // IsChainMap M φ} :=
  Equiv.ofBijective (fun f => ⟨fun n => (i n).comp (f.f n).hom, hi.isChainMap_comp f⟩)
    ⟨fun f g h => by
      ext n z
      exact hi.injective n (DFunLike.congr_fun (congrFun (congrArg Subtype.val h) n) z),
    fun φ => by
      obtain ⟨f, hf⟩ := hi.exists_hom φ.2
      exact ⟨f, Subtype.ext (funext fun n => AddMonoidHom.ext (hf n))⟩⟩

/-- The chain map to `M` is the composite with the inclusion of the truncation. -/
@[simp]
theorem homEquiv_apply (f : K ⟶ T) (n : ℕ) (z : K.X n) :
    (hi.homEquiv f).1 n z = i n (f.f n z) :=
  rfl

end IsTruncation

section Existence

/-- The groups of the truncation, the cycles in degree `0` and all chains in positive degrees. -/
private def truncX : ℕ → AddCommGrpCat.{v}
  | 0 => AddCommGrpCat.of (LinearMap.ker (M.d (0 : ℕ) (-1)).hom)
  | n + 1 => AddCommGrpCat.of (M.X (n + 1 : ℕ))

private def truncι : ∀ n : ℕ, truncX M n →+ M.X (n : ℤ)
  | 0 => (LinearMap.ker (M.d (0 : ℕ) (-1)).hom).subtype.toAddMonoidHom
  | _ + 1 => AddMonoidHom.id _

private theorem truncι_injective : ∀ n, Function.Injective (truncι M n)
  | 0 => Subtype.val_injective
  | _ + 1 => fun _ _ h => h

private theorem d_d_apply (a b c : ℤ) (z : M.X a) : M.d b c (M.d a b z) = 0 :=
  ConcreteCategory.congr_hom (M.d_comp_d a b c) z

private def truncD : ∀ n : ℕ, truncX M (n + 1) ⟶ truncX M n
  | 0 => AddCommGrpCat.ofHom ((M.d (0 + 1 : ℕ) (0 : ℕ)).hom.codRestrict _
      fun z => LinearMap.mem_ker.2 (d_d_apply M _ _ _ z)).toAddMonoidHom
  | n + 1 => AddCommGrpCat.ofHom (M.d (n + 1 + 1 : ℕ) (n + 1 : ℕ)).hom.toAddMonoidHom

private theorem truncι_truncD : ∀ (n : ℕ) (z : truncX M (n + 1)),
    truncι M n (truncD M n z) = M.d (n + 1 : ℕ) n (truncι M (n + 1) z)
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem truncD_comp (n : ℕ) : truncD M (n + 1) ≫ truncD M n = 0 := by
  ext z
  apply truncι_injective M
  change truncι M n (truncD M n (truncD M (n + 1) z)) = truncι M n 0
  rw [truncι_truncD, truncι_truncD, d_d_apply, map_zero]

/-- Every chain complex of modules has a truncation to degrees `≥ 0`. -/
theorem exists_isTruncation :
    ∃ (T : ChainComplex AddCommGrpCat.{v} ℕ) (i : ∀ n : ℕ, T.X n →+ M.X (n : ℤ)),
      IsTruncation M T i := by
  refine ⟨ChainComplex.of (truncX M) (truncD M) (truncD_comp M), truncι M, fun n t => ?_, ?_,
    Subtype.val_injective, fun f => ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun h => ⟨⟨f, h⟩, rfl⟩⟩⟩
  · refine (congrArg (truncι M n) (ConcreteCategory.congr_hom ?_ t)).trans (truncι_truncD M n t)
    exact ChainComplex.of_d _ _ _
  · rintro (_ | n) h
    · exact absurd h (lt_irrefl _)
    · exact Function.bijective_id

end Existence

end HigherAlgebra.Homology
