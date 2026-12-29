module

public import HigherAlgebra.DGCategory.Nerve.CubeFamily
public import HigherAlgebra.SimplicialCategory.ThickeningPaths

/-!
# Simplices of the thickened simplex as chains of subsets of `Fin (n + 1)`

The simplicial thickening of `Fin (n + 1)` is a simplicial category with mapping spaces in the
universe `v`, so its objects are the elements of `ULift (Fin (n + 1))`. A simplex of the mapping
space from `a` to `b` is an increasing chain of subsets with least element `a` and greatest element
`b`. This file writes these chains as chains of subsets of `Fin (n + 1)` itself. The results are the
ones for `pathSets` in `HigherAlgebra.SimplicialCategory.ThickeningPaths`.

The simplex `flagSimplex` starts at `{a, b}` and adds the elements of a list one after the other.
-/

@[expose] public section

open CategoryTheory Finset MonoidalCategory Opposite SimplicialThickening
open HigherAlgebra.SimplicialCategory
open scoped Simplicial

universe v

namespace HigherAlgebra.DGNerve

variable {m n : ℕ} {a b i : Fin (n + 1)}

/-- The object of the simplicial thickening of `Fin (n + 1)`, moved to the universe `v`, for an
element of `Fin (n + 1)`. -/
abbrev vertex (j : Fin (n + 1)) : SimplicialThickening (ULift.{v} (Fin (n + 1))) :=
  mk ⟨j⟩

/-- The mapping space from `a` to `b` in the simplicial thickening of `Fin (n + 1)`, which is moved
to the universe `v`. -/
abbrev ThickeningHom (a b : Fin (n + 1)) : SSet.{v} :=
  vertex a ⟶[SSet.{v}] vertex b

/-- The chain of subsets of `Fin (n + 1)` of a simplex of a mapping space of the simplicial
thickening. -/
noncomputable def downSets (t : (ThickeningHom.{v} a b) _⦋m⦌) (r : Fin (m + 1)) :
    Finset (Fin (n + 1)) :=
  (pathSets t r).map Equiv.ulift.toEmbedding

/-- The elements of the subsets of a simplex. -/
theorem mem_downSets (t : (ThickeningHom.{v} a b) _⦋m⦌) (r : Fin (m + 1)) {x : Fin (n + 1)} :
    x ∈ downSets t r ↔ (⟨x⟩ : ULift.{v} (Fin (n + 1))) ∈ pathSets t r := by
  simp [downSets]

/-- A simplex is determined by its subsets. -/
theorem downSets_injective :
    Function.Injective (downSets : (ThickeningHom.{v} a b) _⦋m⦌ → _) := fun _ _ h =>
  pathSets_injective (funext fun r => map_injective _ (congrFun h r))

/-- The subsets of a nondegenerate simplex are different. -/
theorem injective_downSets_of_nonDegenerate {t : (ThickeningHom.{v} a b) _⦋m⦌}
    (ht : t ∈ (ThickeningHom.{v} a b).nonDegenerate m) : Function.Injective (downSets t) :=
  (map_injective _).comp ((mem_nonDegenerate_iff_strictMono_pathSets t).1 ht).injective

/-- The subsets of a simplex form an increasing chain with ends `a` and `b`. -/
theorem isPathChain_downSets (t : (ThickeningHom.{v} a b) _⦋m⦌) :
    IsPathChain a b (downSets t) := by
  refine isPathChain_iff.2 ⟨fun r s h => map_subset_map.2 (monotone_pathSets t h), fun r => ?_⟩
  obtain ⟨h1, h2⟩ := pathSets_mem t r
  exact ⟨⟨(mem_downSets t r).2 h1.1, fun x hx => h1.2 ((mem_downSets t r).1 hx)⟩,
    ⟨(mem_downSets t r).2 h2.1, fun x hx => h2.2 ((mem_downSets t r).1 hx)⟩⟩

/-- Every increasing chain of subsets with ends `a` and `b` belongs to a simplex. -/
theorem exists_downSets_eq {x : Fin (m + 1) → Finset (Fin (n + 1))} (hx : IsPathChain a b x) :
    ∃ t : (ThickeningHom.{v} a b) _⦋m⦌, downSets t = x := by
  obtain ⟨h, h'⟩ := isPathChain_iff.1 hx
  obtain ⟨t, ht⟩ := exists_pathSets_eq (J := ULift.{v} (Fin (n + 1))) (a := ⟨a⟩) (b := ⟨b⟩)
    (S := fun r => (x r).map Equiv.ulift.symm.toEmbedding)
    (fun r s hrs => map_subset_map.2 (h hrs)) fun r => by
      obtain ⟨h1, h2⟩ := h' r
      refine ⟨⟨by simpa using h1.1, fun y hy => ?_⟩, ⟨by simpa using h2.1, fun y hy => ?_⟩⟩
      · obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
        exact h1.2 hz
      · obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
        exact h2.2 hz
  refine ⟨t, funext fun r => ?_⟩
  rw [downSets, ht]
  ext
  simp

/-- The simplex that starts at `{a, b}` and adds the elements `e 0, e 1, …` one after the other. -/
noncomputable def flagSimplex (e : Fin m → Fin (n + 1)) (hab : a ≤ b)
    (h : ∀ j, a < e j ∧ e j < b) : (ThickeningHom.{v} a b) _⦋m⦌ :=
  (exists_downSets_eq (isPathChain_flag hab h)).choose

/-- The subsets of `flagSimplex`. -/
theorem downSets_flagSimplex (e : Fin m → Fin (n + 1)) (hab : a ≤ b)
    (h : ∀ j, a < e j ∧ e j < b) : downSets (flagSimplex.{v} e hab h) = flag {a, b} e :=
  (exists_downSets_eq (isPathChain_flag hab h)).choose_spec

/-- A simplex is `flagSimplex` if the elements of its paths are those of the flag. -/
theorem eq_flagSimplex {t : (ThickeningHom.{v} a b) _⦋m⦌} {e : Fin m → Fin (n + 1)} (hab : a ≤ b)
    (h : ∀ j, a < e j ∧ e j < b)
    (ht : ∀ (r : Fin (m + 1)) (x : Fin (n + 1)),
      ⟨x⟩ ∈ ((t : ComposableArrows (Path (⟨a⟩ : ULift.{v} (Fin (n + 1))) ⟨b⟩) m).obj r).I ↔
        x = a ∨ x = b ∨ ∃ j, j.castSucc < r ∧ x = e j) : t = flagSimplex e hab h := by
  refine downSets_injective (funext fun r => Finset.ext fun x => ?_)
  rw [downSets_flagSimplex, mem_downSets, ← mem_coe, coe_pathSets, ht, mem_flag, mem_insert,
    mem_singleton, or_assoc]
  exact or_congr_right (or_congr_right (exists_congr fun j => and_congr_right fun _ => eq_comm))

/-- The subsets of a simplex after a simplicial operator. -/
theorem downSets_map {l : ℕ} (t : (ThickeningHom.{v} a b) _⦋m⦌) (β : ⦋l⦌ ⟶ ⦋m⦌) :
    downSets ((ThickeningHom.{v} a b).map β.op t) = downSets t ∘ β.toOrderHom :=
  rfl

/-- The subsets of the identity of `a` are `{a}`. -/
theorem downSets_id (z : (𝟙_ SSet.{v}) _⦋m⦌) :
    downSets ((eId SSet.{v} (vertex a)).app (op ⦋m⦌) z) =
      fun _ => {a} := by
  funext r
  rw [downSets, pathSets_id]
  rfl

/-- The subsets of a composite are the unions of the subsets. -/
theorem downSets_comp (s : (ThickeningHom.{v} a i) _⦋m⦌) (t : (ThickeningHom.{v} i b) _⦋m⦌) :
    downSets ((eComp SSet.{v} (vertex a) (vertex i) (vertex b)).app
      (op ⦋m⦌) (s, t)) = fun r => downSets s r ∪ downSets t r := by
  funext r
  ext x
  rw [mem_downSets, pathSets_comp, Finset.mem_union (α := Fin (n + 1)), mem_downSets, mem_downSets]
  exact @mem_union _ (_) _ _ _

/-- The subsets of the image of a simplex under a monotone map are the images of the subsets. -/
theorem downSets_functorMap {l : ℕ} (α : Fin (n + 1) →o Fin (l + 1))
    (t : (ThickeningHom.{v} a b) _⦋m⦌) :
    downSets (a := α a) (b := α b)
      ((nerveMap (functorMap α.uliftMap (vertex a) (vertex b))).app (op ⦋m⦌) t) =
      fun r => (downSets t r).image α := by
  funext r
  ext x
  refine (mem_downSets _ r).trans ?_
  refine (Finset.ext_iff.1 (pathSets_functorMap α.uliftMap t r) ⟨x⟩).trans ?_
  refine (@mem_image _ _ (_) _ _ _).trans (Iff.trans ?_ mem_image.symm)
  constructor
  · rintro ⟨⟨y⟩, h, h'⟩
    exact ⟨y, (mem_downSets t r).2 h, congrArg ULift.down h'⟩
  · rintro ⟨y, h, rfl⟩
    exact ⟨⟨y⟩, (mem_downSets t r).1 h, rfl⟩

end HigherAlgebra.DGNerve
