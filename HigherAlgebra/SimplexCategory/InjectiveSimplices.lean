module

public import HigherToposTheory.Chapter4.Cofinality
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HigherAlgebra.Nerve.PosetContractibility
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Injective simplices of a standard simplex

Let `Δ≤n` be the full subcategory of the simplex category on the objects `[k]` with `k ≤ n`, and
let `I` be the category of injective maps `[k] → [n]`. The functor `I ⥤ Δ≤n` sends an injective
map to its source. We prove that the opposite functor has a cofinal nerve.

By Quillen's Theorem A it is enough that for `m ≤ n` the following category has a weakly
contractible nerve. Its objects are the pairs of an injective map `[k] → [n]` and a map
`[k] → [m]`. Such a pair is a strictly increasing sequence in the set of all `(a, b)` with `a ≤ n`
and `b ≤ m`, where `(a, b) < (a', b')` means `a < a'` and `b ≤ b'`. So the category is
equivalent to the partially ordered set of nondegenerate simplices of the nerve of this grid, and
it is enough that the grid has a weakly contractible nerve.

This is proved by induction on `m`. For `m = 0` the grid has a least element. For the grid of
size `(n + 1, m + 1)` we first remove the points `(a, m + 1)` with `a ≤ n`. The corner
`(n + 1, m + 1)` is the only remaining point above such a point. Then we remove the corner. The
remaining points below it form the grid of size `(n, m)`, which has a weakly contractible nerve by
induction. What is left is the grid of size `(n + 1, m)`, and induction applies again.
-/

public section

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplexCategory

open HigherAlgebra.Nerve

/-! ### The grid -/

/-- Pairs of natural numbers, with `(a, b) < (a', b')` if `a < a'` and `b ≤ b'`. -/
private def Grid : Type u := ULift.{u} (ℕ × ℕ)

private abbrev Grid.fst (p : Grid.{u}) : ℕ := p.down.1

private abbrev Grid.snd (p : Grid.{u}) : ℕ := p.down.2

private abbrev Grid.mk (a b : ℕ) : Grid.{u} := ULift.up (a, b)

private theorem Grid.ext {p q : Grid.{u}} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  ULift.ext (Prod.ext h₁ h₂)

private instance : PartialOrder Grid.{u} where
  le p q := p = q ∨ p.fst < q.fst ∧ p.snd ≤ q.snd
  le_refl _ := Or.inl rfl
  le_trans p q r := by
    rintro (rfl | h) (rfl | h')
    · exact Or.inl rfl
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm p q := by
    rintro (h | h) (h' | h')
    · exact h
    · exact h
    · exact h'.symm
    · exact absurd h.1 h'.1.asymm

private theorem Grid.le_iff {p q : Grid.{u}} :
    p ≤ q ↔ p = q ∨ p.fst < q.fst ∧ p.snd ≤ q.snd := Iff.rfl

private theorem Grid.lt_iff {p q : Grid.{u}} : p < q ↔ p.fst < q.fst ∧ p.snd ≤ q.snd := by
  rw [lt_iff_le_and_ne, le_iff]
  refine ⟨fun h ↦ h.1.resolve_left h.2, fun h ↦ ⟨Or.inr h, ?_⟩⟩
  rintro rfl
  exact lt_irrefl _ h.1

/-- The points `(a, b)` with `a ≤ n` and `b ≤ m`. -/
private def rectangle (n m : ℕ) : Set Grid.{u} := {p | p.fst ≤ n ∧ p.snd ≤ m}

private theorem isWeaklyContractible_nerve_rectangle (m : ℕ) :
    ∀ n, m ≤ n → IsWeaklyContractible (nerve (rectangle.{u} n m)) := by
  induction m with
  | zero =>
    refine fun n _ ↦ isWeaklyContractible_nerve_of_isLeast (p := .mk 0 0)
      ⟨⟨n.zero_le, le_rfl⟩, fun p hp ↦ ?_⟩
    rcases Nat.eq_zero_or_pos p.fst with h | h
    · exact Or.inl (Grid.ext h.symm (Nat.le_zero.1 hp.2).symm)
    · exact Or.inr ⟨h, Nat.zero_le _⟩
  | succ m ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    -- the points of height at most `m` together with the corner
    let S : Set Grid.{u} := {p | p ∈ rectangle (n + 1) (m + 1) ∧ (p.snd = m + 1 → p.fst = n + 1)}
    have hS : rectangle.{u} (n + 1) m ⊆ S := fun p hp ↦
      ⟨⟨hp.1, hp.2.trans m.le_succ⟩, fun h ↦ absurd (h ▸ hp.2) (by simp)⟩
    refine (isWeaklyContractible_nerve_iff_of_forall_ge (S := S) (fun p hp ↦ hp.1)
      fun t ht ↦ ?_).1 ((isWeaklyContractible_nerve_iff_of_forall_le hS fun t ht ↦ ?_).1
        (ih _ (by omega)))
    · by_cases h : t ∈ S
      · exact isWeaklyContractible_nerve_of_isLeast (p := t) ⟨⟨h, le_rfl⟩, fun p hp ↦ hp.2⟩
      · have h₁ : t.snd = m + 1 := by
          by_contra h'
          exact h ⟨ht, fun h'' ↦ absurd h'' h'⟩
        have h₂ : t.fst < n + 1 := lt_of_le_of_ne ht.1 fun h' ↦ h ⟨ht, fun _ ↦ h'⟩
        refine isWeaklyContractible_nerve_of_isLeast (p := .mk (n + 1) (m + 1))
          ⟨⟨⟨⟨le_rfl, le_rfl⟩, fun _ ↦ rfl⟩, Or.inr ⟨h₂, h₁.le⟩⟩, ?_⟩
        rintro p ⟨hp, hp'⟩
        have h₃ : p.snd = m + 1 := by
          refine le_antisymm hp.1.2 (h₁.ge.trans ?_)
          rcases hp' with rfl | hp'
          exacts [le_rfl, hp'.2]
        exact Or.inl (Grid.ext (hp.2 h₃).symm h₃.symm)
    · by_cases h : t.snd ≤ m
      · exact isWeaklyContractible_nerve_of_isGreatest (p := t)
          ⟨⟨⟨ht.1.1, h⟩, le_rfl⟩, fun p hp ↦ hp.2⟩
      · have h₁ : t.snd = m + 1 := le_antisymm ht.1.2 (not_le.1 h)
        have h₂ : t.fst = n + 1 := ht.2 h₁
        have e : {p | p ∈ rectangle.{u} (n + 1) m ∧ p ≤ t} = rectangle n m := by
          ext p
          constructor
          · rintro ⟨hp, rfl | hp'⟩
            · exact absurd hp.2 h
            · exact ⟨Nat.lt_succ_iff.1 (hp'.1.trans_eq h₂), hp.2⟩
          · exact fun hp ↦ ⟨⟨hp.1.trans n.le_succ, hp.2⟩,
              Or.inr ⟨h₂.symm ▸ Nat.lt_succ_iff.2 hp.1, h₁.symm ▸ hp.2.trans m.le_succ⟩⟩
        rw [e]
        exact ih _ (by omega)

/-! ### Injective simplices -/

/-- The property of a map `[k] → [n]` in the truncated simplex category to be injective. -/
abbrev isInjective (n : ℕ) :
    ObjectProperty (Over (⟨⦋n⦌, le_rfl⟩ : SimplexCategory.Truncated n)) :=
  fun f ↦ Function.Injective f.hom.hom.toOrderHom

/-- The functor from the injective maps `[k] → [n]` to the truncated simplex category that sends
a map to its source. The categories are moved to the universe `u`. -/
abbrev injectiveSource (n : ℕ) :
    AsSmall.{u} (isInjective n).FullSubcategory ⥤ AsSmall.{u} (SimplexCategory.Truncated n) :=
  AsSmall.down ⋙ (isInjective n).ι ⋙ Over.forget _ ⋙ AsSmall.up

section Comma

variable {n : ℕ} {d : AsSmall.{u} (SimplexCategory.Truncated n)}

private abbrev len (d : AsSmall.{u} (SimplexCategory.Truncated n)) : ℕ := (ULift.down d).obj.len

private abbrev dim (x : CostructuredArrow (injectiveSource.{u} n) d) : ℕ :=
  (ULift.down x.left).obj.left.obj.len

/-- The injective map to `[n]`. -/
private abbrev inj (x : CostructuredArrow (injectiveSource.{u} n) d) :
    Fin (dim x + 1) →o Fin (n + 1) :=
  (ULift.down x.left).obj.hom.hom.toOrderHom

/-- The map to `d`. -/
private abbrev val (x : CostructuredArrow (injectiveSource.{u} n) d) :
    Fin (dim x + 1) →o Fin (len d + 1) :=
  x.hom.down.hom.toOrderHom

private theorem inj_injective (x : CostructuredArrow (injectiveSource.{u} n) d) :
    Function.Injective (inj x) :=
  (ULift.down x.left).property

private abbrev homMap {x y : CostructuredArrow (injectiveSource.{u} n) d} (g : x ⟶ y) :
    Fin (dim x + 1) →o Fin (dim y + 1) :=
  g.left.down.hom.left.hom.toOrderHom

private theorem inj_homMap {x y : CostructuredArrow (injectiveSource.{u} n) d} (g : x ⟶ y) (t) :
    inj y (homMap g t) = inj x t :=
  DFunLike.congr_fun (congrArg (fun q ↦ q.hom.toOrderHom) (Over.w g.left.down.hom)) t

private theorem val_homMap {x y : CostructuredArrow (injectiveSource.{u} n) d} (g : x ⟶ y) (t) :
    val y (homMap g t) = val x t :=
  DFunLike.congr_fun (congrArg (fun q ↦ q.down.hom.toOrderHom) (CostructuredArrow.w g)) t

private theorem comma_hom_ext {x y : CostructuredArrow (injectiveSource.{u} n) d}
    (g g' : x ⟶ y) : g = g' := by
  apply CostructuredArrow.hom_ext
  apply ULift.ext
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ ?_))
  exact inj_injective y ((inj_homMap g t).trans (inj_homMap g' t).symm)

private def commaHomMk {x y : CostructuredArrow (injectiveSource.{u} n) d}
    (h : Fin (dim x + 1) →o Fin (dim y + 1)) (h₁ : ∀ t, inj y (h t) = inj x t)
    (h₂ : ∀ t, val y (h t) = val x t) : x ⟶ y :=
  CostructuredArrow.homMk ⟨ObjectProperty.homMk (Over.homMk
    (ObjectProperty.homMk (SimplexCategory.mkHom h)) (by
      apply ObjectProperty.hom_ext
      exact SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ h₁)))⟩ (by
    apply ULift.ext
    apply ObjectProperty.hom_ext
    exact SimplexCategory.Hom.ext _ _ (DFunLike.ext _ _ h₂))

/-- The point of the grid with coordinates the two values at `t`. -/
private def point (x : CostructuredArrow (injectiveSource.{u} n) d) (t : Fin (dim x + 1)) :
    rectangle.{u} n (len d) :=
  ⟨.mk (inj x t) (val x t), Nat.lt_succ_iff.1 (inj x t).2, Nat.lt_succ_iff.1 (val x t).2⟩

private theorem strictMono_point (x : CostructuredArrow (injectiveSource.{u} n) d) :
    StrictMono (point x) := fun _ _ h ↦
  Grid.lt_iff.2 ⟨(inj x).monotone.strictMono_of_injective (inj_injective x) h,
    (val x).monotone h.le⟩

private def simplex (x : CostructuredArrow (injectiveSource.{u} n) d) :
    (nerve (rectangle.{u} n (len d))).N :=
  SSet.N.mk (n := dim x) (strictMono_point x).monotone.functor
    ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 (strictMono_point x))

private theorem simplex_le_iff (x y : CostructuredArrow (injectiveSource.{u} n) d) :
    simplex x ≤ simplex y ↔ Set.range (point x) ⊆ Set.range (point y) :=
  PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _

private def toSimplices (d : AsSmall.{u} (SimplexCategory.Truncated n)) :
    CostructuredArrow (injectiveSource.{u} n) d ⥤ (nerve (rectangle.{u} n (len d))).N where
  obj := simplex
  map {x y} g := homOfLE ((simplex_le_iff x y).2 (by
    rintro _ ⟨t, rfl⟩
    refine ⟨homMap g t, Subtype.ext (Grid.ext ?_ ?_)⟩
    · exact congrArg Fin.val (inj_homMap g t)
    · exact congrArg Fin.val (val_homMap g t)))

private instance : (toSimplices d).Faithful := ⟨fun _ ↦ comma_hom_ext _ _⟩

private instance : (toSimplices d).Full := ⟨fun {x y} g ↦ by
  have key (t) : ∃ t', point y t' = point x t := (simplex_le_iff x y).1 (leOfHom g) ⟨t, rfl⟩
  choose h hh using key
  refine ⟨commaHomMk ⟨h, fun a b hab ↦ ?_⟩
    (fun t ↦ Fin.ext (congrArg (fun p ↦ p.1.fst) (hh t)))
    (fun t ↦ Fin.ext (congrArg (fun p ↦ p.1.snd) (hh t))), Subsingleton.elim _ _⟩
  rw [← (strictMono_point y).le_iff_le, hh, hh]
  exact (strictMono_point x).monotone hab⟩

private instance : (toSimplices d).EssSurj := ⟨fun s ↦ by
  obtain ⟨k, ⟨s, hs⟩, rfl⟩ := s.mk_surjective
  have hs' : StrictMono s.obj := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 hs
  have hs₁ : StrictMono fun t ↦ (s.obj t).1.fst := fun _ _ h ↦ (Grid.lt_iff.1 (hs' h)).1
  have hs₂ : Monotone fun t ↦ (s.obj t).1.snd := fun a b h ↦ by
    rcases h.eq_or_lt with rfl | h
    exacts [le_rfl, (Grid.lt_iff.1 (hs' h)).2]
  let i : Fin (k + 1) →o Fin (n + 1) :=
    ⟨fun t ↦ ⟨(s.obj t).1.fst, Nat.lt_succ_iff.2 (s.obj t).2.1⟩, fun _ _ h ↦ hs₁.monotone h⟩
  let v : Fin (k + 1) →o Fin (len d + 1) :=
    ⟨fun t ↦ ⟨(s.obj t).1.snd, Nat.lt_succ_iff.2 (s.obj t).2.2⟩, fun _ _ h ↦ hs₂ h⟩
  have hi : Function.Injective i := fun _ _ h ↦ hs₁.injective (congrArg Fin.val h)
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective i hi
  let a : (isInjective n).FullSubcategory :=
    ⟨Over.mk (Y := (⟨⦋k⦌, hk⟩ : SimplexCategory.Truncated n))
      (ObjectProperty.homMk (SimplexCategory.mkHom i)), hi⟩
  let a' : AsSmall.{u} (isInjective n).FullSubcategory := ULift.up a
  let x : CostructuredArrow (injectiveSource.{u} n) d := CostructuredArrow.mk (Y := a')
    ⟨ObjectProperty.homMk (SimplexCategory.mkHom v)⟩
  refine ⟨x, ⟨eqToIso (le_antisymm ?_ ?_)⟩⟩ <;>
    exact (PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).2 subset_rfl⟩

private theorem isWeaklyContractible_nerve_comma
    (d : AsSmall.{u} (SimplexCategory.Truncated n)) :
    IsWeaklyContractible (nerve (CostructuredArrow (injectiveSource.{u} n) d)) := by
  have : (toSimplices d).IsEquivalence := {}
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence (toSimplices d))).2
      (isWeaklyContractible_nerve_nonDegenerate
        (isWeaklyContractible_nerve_rectangle _ _ (ULift.down d).property))

end Comma

/-- The functor that sends an injective map `[k] → [n]` to its source in the opposite of the
truncated simplex category has a cofinal nerve. -/
theorem isCofinal_nerveMap_op_injectiveSource (n : ℕ) :
    IsCofinal (nerveMap (injectiveSource.{u} n).op) := by
  refine (isCofinal_nerveMap_iff _).2 fun d ↦ ?_
  refine (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (costructuredArrowOpEquivalence (injectiveSource.{u} n) d.unop).functor)).1 ?_
  exact (isWeaklyContractible_nerve_op_iff _).2 (isWeaklyContractible_nerve_comma d.unop)

/-- The opposite of the nerve of the functor that sends an injective map `[k] → [n]` to its source
in the truncated simplex category is cofinal. -/
theorem isCofinal_opFunctor_map_nerveMap_injectiveSource (n : ℕ) :
    IsCofinal (SSet.opFunctor.map (nerveMap (injectiveSource.{u} n))) := by
  have e : SSet.opFunctor.map (nerveMap (injectiveSource.{u} n)) =
      (nerveOpIso _).inv ≫ nerveMap (injectiveSource.{u} n).op ≫ (nerveOpIso _).hom := by
    rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
  rw [e]
  exact (isCofinal_of_isIso _).comp
    ((isCofinal_nerveMap_op_injectiveSource n).comp (isCofinal_of_isIso _))

end HigherAlgebra.SimplexCategory
