module

public import HigherAlgebra.ColoredOperad.Operators
public import HigherAlgebra.Operad.Examples
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Operads with at most one operation in each arity

Let `P` be a set of natural numbers that contains `1` and is closed under the sums `∑ j, n j` with
`m` and all `n j` in `P`, where `j` runs through `m` indices (`IsOperadicArity`). Then there is an
operad with one color, one operation in each arity that belongs to `P`, and no other operations
(`ColoredOperad.ofArities`).

A morphism in its category of operators is a map of finite pointed sets such that the number of
elements in the fiber over each element other than the base point belongs to `P`. So the category of
operators is isomorphic to a wide subcategory of the category of finite pointed sets, and the nerves
are isomorphic over the nerve of the category of finite pointed sets
(`ColoredOperad.ofArities.exists_iso_nerve_wideSubcategory`). There are three examples.

* If `P` contains all numbers, the projection gives an isomorphism of nerves
  (`ColoredOperad.ofArities.isIso_nerveMap_projection`).
* If `P` consists of `0` and `1`, we get the maps with at most one preimage for each ordinary
  element (`FinitePointed.atMostOnePreimage_iff_card_fiber`).
* If `P` consists of `1`, we get the inert maps (`FinitePointed.isInert_iff_card_fiber`).
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace HigherAlgebra

/-- The numbers in `P` are the arities of an operad with at most one operation in each arity. -/
structure IsOperadicArity (P : ℕ → Prop) : Prop where
  /-- The arity of the unit. -/
  one : P 1
  /-- The arity of a composite. -/
  sum : ∀ {m : ℕ} {n : Fin m → ℕ}, P m → (∀ j, P (n j)) → P (∑ j, n j)

namespace IsOperadicArity

/-- All arities. -/
protected theorem true : IsOperadicArity fun _ ↦ True :=
  ⟨trivial, fun _ _ ↦ trivial⟩

/-- The arities `0` and `1`. -/
theorem le_one : IsOperadicArity (· ≤ 1) :=
  ⟨le_rfl, fun hm hn ↦ (Finset.sum_le_sum fun j _ ↦ hn j).trans (by simpa using hm)⟩

/-- The arity `1`. -/
theorem eq_one : IsOperadicArity (· = 1) :=
  ⟨rfl, fun hm hn ↦ by simpa [hn] using hm⟩

/-- The number of elements of a disjoint union belongs to `P` if the number of elements of the index
type and those of the members do. -/
theorem card_of_sigma_equiv {P : ℕ → Prop} (h : IsOperadicArity P) {I J : Type w} [Finite J]
    {F : J → Type w} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) (hF : ∀ j, P (Nat.card (F j)))
    (hJ : P (Nat.card J)) : P (Nat.card I) := by
  have := Fintype.ofFinite J
  rw [← Nat.card_congr e, Nat.card_sigma, ← (Finite.equivFin J).symm.sum_comp]
  exact h.sum hJ fun _ ↦ hF _

end IsOperadicArity

namespace ColoredOperad

/-- One operation in each arity that belongs to `P`, and no other operations. -/
abbrev ArityMul (P : ℕ → Prop) (I : Type w) [Finite I] (_ : I → PUnit.{u + 1})
    (_ : PUnit.{u + 1}) : Type v :=
  ULift.{v} (PLift (P (Nat.card I)))

variable {P : ℕ → Prop}

/-- The operad with one color and one operation in each arity that belongs to `P`. -/
def ofArities (h : IsOperadicArity P) :
    ColoredOperad PUnit.{u + 1} (ArityMul.{u, v, w} P) where
  one _ := ⟨⟨by simpa using h.one⟩⟩
  comp e _ _ _ _ _ φ ψ := ⟨⟨h.card_of_sigma_equiv e (fun j ↦ (φ j).down.down) ψ.down.down⟩⟩
  comp_one _ := rfl
  one_comp _ := rfl
  assoc _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- Mutually inverse functors over `B` give an isomorphism of nerves over the nerve of `B`. -/
private theorem exists_iso_nerve {D E B : Type u} [SmallCategory D] [SmallCategory E]
    [SmallCategory B] (F : D ⥤ E) (G : E ⥤ D) (hFG : F ⋙ G = 𝟭 D) (hGF : G ⋙ F = 𝟭 E)
    (q : E ⥤ B) :
    ∃ e : nerve D ≅ nerve E, e.hom ≫ nerveMap.{u, u} q = nerveMap.{u, u} (F ⋙ q) :=
  ⟨{ hom := nerveMap.{u, u} F
     inv := nerveMap.{u, u} G
     hom_inv_id := congrArg nerveMap.{u, u} hFG
     inv_hom_id := congrArg nerveMap.{u, u} hGF }, rfl⟩

namespace ofArities

variable (h : IsOperadicArity P)

/-- Let `W` be the class of the maps such that the number of elements in the fiber over each element
other than the base point belongs to `P`. The nerve of the category of operators of `ofArities h` is
isomorphic to the nerve of the wide subcategory given by `W`, over the nerve of the category of
finite pointed sets. -/
theorem exists_iso_nerve_wideSubcategory (W : MorphismProperty FinitePointed.{max u v w})
    [W.IsMultiplicative] (hW : ∀ {S T : FinitePointed.{max u v w}} (f : S ⟶ T),
      W f ↔ ∀ j, P (Nat.card (FinitePointed.Fiber f j))) :
    ∃ e : nerve (ofArities.{u, v, max u v w} h).Operators ≅ nerve (WideSubcategory W),
      e.hom ≫ nerveMap.{max u v w, max u v w} (wideSubcategoryInclusion W) =
        nerveMap.{max u v w, max u v w} (ofArities.{u, v, max u v w} h).projection :=
  let F : (ofArities.{u, v, max u v w} h).Operators ⥤ WideSubcategory W :=
    { obj A := ⟨A.1⟩, map f := ⟨f.1, (hW _).2 fun j ↦ (f.2 j).down.down⟩ }
  let G : WideSubcategory W ⥤ (ofArities.{u, v, max u v w} h).Operators :=
    { obj N := ⟨N.obj, fun _ ↦ ⟨⟩⟩, map f := ⟨f.1, fun j ↦ ⟨⟨(hW _).1 f.2 j⟩⟩⟩ }
  exists_iso_nerve.{max u v w} F G rfl rfl (wideSubcategoryInclusion W)

/-- If `P` contains all numbers, the nerve of the category of operators of `ofArities h` is
isomorphic to the nerve of the category of finite pointed sets by the projection. -/
theorem isIso_nerveMap_projection (hP : ∀ n, P n) :
    IsIso (nerveMap.{max u v w, max u v w} (ofArities.{u, v, max u v w} h).projection) := by
  let G : FinitePointed.{max u v w} ⥤ (ofArities.{u, v, max u v w} h).Operators :=
    { obj N := ⟨N, fun _ ↦ ⟨⟩⟩, map f := ⟨f, fun j ↦ ⟨⟨hP _⟩⟩⟩ }
  obtain ⟨e, he⟩ := exists_iso_nerve.{max u v w} (ofArities.{u, v, max u v w} h).projection G
    rfl rfl (𝟭 _)
  have he : e.hom = nerveMap.{max u v w, max u v w} (ofArities.{u, v, max u v w} h).projection := he
  exact he ▸ inferInstance

end ofArities

end ColoredOperad

end HigherAlgebra
