module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Graded compositions and linear categories

Let `C` be a type of objects and let `Map X Y i` be modules over a commutative ring `k`, indexed by
objects `X`, `Y` and by the elements `i` of an additive monoid `ι`. Consider bilinear maps
`comp h : Map Y Z p × Map X Y q → Map X Z n` for `h : p + q = n`, and elements `one X` of degree
`0`. We show that `comp` is associative and unital with respect to `one` exactly when it makes the
direct sums `⨁ i, Map X Y i` the morphisms of a `k`-linear category with objects `C`.

Mathlib writes the composite of `g` and `f` as `f ≫ g`.
-/

public section

open CategoryTheory
open scoped DirectSum

universe w v t u

namespace HigherAlgebra

variable {k : Type u} [CommRing k] {C : Type w} {ι : Type t} [AddMonoid ι] [DecidableEq ι]
  {Map : C → C → ι → Type v} [∀ X Y i, AddCommGroup (Map X Y i)] [∀ X Y i, Module k (Map X Y i)]

/-- A graded composition extends to the direct sums. -/
private theorem exists_sumComp
    (comp : ∀ {X Y Z : C} {p q n : ι}, p + q = n → (Map Y Z p →ₗ[k] Map X Y q →ₗ[k] Map X Z n))
    (X Y Z : C) : ∃ c : (⨁ i, Map Y Z i) →ₗ[k] (⨁ i, Map X Y i) →ₗ[k] ⨁ i, Map X Z i,
      ∀ {p q n : ι} (h : p + q = n) (g : Map Y Z p) (f : Map X Y q),
        c (DirectSum.lof k ι (Map Y Z) p g) (DirectSum.lof k ι (Map X Y) q f) =
          DirectSum.lof k ι (Map X Z) n (comp h g f) := by
  refine ⟨DirectSum.toModule k ι _ fun p => LinearMap.flip (DirectSum.toModule k ι _ fun q =>
    LinearMap.flip ((comp (rfl : p + q = p + q)).compr₂ (DirectSum.lof k ι (Map X Z) (p + q)))),
    ?_⟩
  rintro p q _ rfl g f
  rw [DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

/-- A graded bilinear composition is unital and associative exactly when it defines a linear
category whose morphisms are the direct sums of the graded pieces. -/
theorem unital_and_assoc_iff_exists_linear
    (comp : ∀ {X Y Z : C} {p q n : ι}, p + q = n → (Map Y Z p →ₗ[k] Map X Y q →ₗ[k] Map X Z n))
    (one : ∀ X : C, Map X X 0) :
    ((∀ (X Y : C) (p : ι), (∀ g : Map X Y p, comp (add_zero p) g (one X) = g) ∧
          ∀ f : Map X Y p, comp (zero_add p) (one Y) f = f) ∧
        ∀ (W X Y Z : C) (p q r a b n : ι) (hrq : r + q = a) (hqp : q + p = b)
          (ha : a + p = n) (hb : r + b = n) (f : Map W X p) (g : Map X Y q) (h : Map Y Z r),
          comp ha (comp hrq h g) f = comp hb h (comp hqp g f)) ↔
      ∃ (_ : Category.{max t v} C) (_ : Preadditive C) (_ : Linear k C)
        (e : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] ⨁ i, Map X Y i),
        (∀ X : C, e X X (𝟙 X) = DirectSum.lof k ι (Map X X) 0 (one X)) ∧
        ∀ (X Y Z : C) (p q n : ι) (h : p + q = n) (g : Map Y Z p) (f : Map X Y q),
          e X Z ((e X Y).symm (DirectSum.lof k ι (Map X Y) q f) ≫
              (e Y Z).symm (DirectSum.lof k ι (Map Y Z) p g)) =
            DirectSum.lof k ι (Map X Z) n (comp h g f) := by
  constructor
  · rintro ⟨unit, assoc⟩
    choose c hc using exists_sumComp @comp
    have right_unit (X Y : C) : (c X X Y).flip (DirectSum.lof k ι (Map X X) 0 (one X)) = .id :=
      DirectSum.linearMap_ext _ fun p => LinearMap.ext fun x =>
        (hc _ _ _ (add_zero p) x (one X)).trans (congrArg _ ((unit X Y p).1 x))
    have left_unit (X Y : C) : c X Y Y (DirectSum.lof k ι (Map Y Y) 0 (one Y)) = .id :=
      DirectSum.linearMap_ext _ fun p => LinearMap.ext fun x =>
        (hc _ _ _ (zero_add p) (one Y) x).trans (congrArg _ ((unit X Y p).2 x))
    have assoc' (W X Y Z : C) (f : ⨁ i, Map W X i) (g : ⨁ i, Map X Y i) (h : ⨁ i, Map Y Z i) :
        c W Y Z h (c W X Y g f) = c W X Z (c X Y Z h g) f := by
      induction f using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | of p f =>
        induction g using DirectSum.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
        | of q g =>
          induction h using DirectSum.induction_on with
          | zero => simp only [map_zero, LinearMap.zero_apply]
          | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
          | of r h =>
            change c W Y Z (DirectSum.lof k ι (Map Y Z) r h) (c W X Y
              (DirectSum.lof k ι (Map X Y) q g) (DirectSum.lof k ι (Map W X) p f)) =
              c W X Z (c X Y Z (DirectSum.lof k ι (Map Y Z) r h) (DirectSum.lof k ι (Map X Y) q g))
                (DirectSum.lof k ι (Map W X) p f)
            rw [hc _ _ _ rfl, hc _ _ _ (add_assoc r q p).symm, hc _ _ _ rfl, hc _ _ _ rfl]
            exact congrArg _ (assoc W X Y Z p q r _ _ _ rfl rfl rfl _ f g h).symm
    let _ : Category.{max t v} C :=
      { Hom := fun X Y => ⨁ i, Map X Y i
        id := fun X => DirectSum.lof k ι (Map X X) 0 (one X)
        comp := fun {X Y Z} f g => c X Y Z g f
        id_comp := fun {X Y} f => LinearMap.congr_fun (right_unit X Y) f
        comp_id := fun {X Y} f => LinearMap.congr_fun (left_unit X Y) f
        assoc := fun {W X Y Z} f g h => assoc' W X Y Z f g h }
    let _ : Preadditive C :=
      { homGroup := fun X Y => inferInstanceAs (AddCommGroup (⨁ i, Map X Y i))
        add_comp := fun X Y Z f f' g => (c X Y Z g).map_add f f'
        comp_add := fun X Y Z f g g' => LinearMap.map_add₂ (c X Y Z) g g' f }
    exact ⟨inferInstance, inferInstance,
      { homModule := fun X Y => inferInstanceAs (Module k (⨁ i, Map X Y i))
        smul_comp := fun X Y Z a f g => (c X Y Z g).map_smul a f
        comp_smul := fun X Y Z f a g => LinearMap.map_smul₂ (c X Y Z) a g f },
      fun X Y => LinearEquiv.refl k (⨁ i, Map X Y i), fun X => rfl,
      fun X Y Z p q n h g f => hc X Y Z h g f⟩
  · rintro ⟨_, _, _, e, he_one, he⟩
    have inj (X Y : C) (p : ι) : Function.Injective (DirectSum.lof k ι (Map X Y) p) :=
      DirectSum.of_injective (β := Map X Y) p
    have one' (X : C) : (e X X).symm (DirectSum.lof k ι (Map X X) 0 (one X)) = 𝟙 X := by
      rw [LinearEquiv.symm_apply_eq, he_one]
    have comp' {X Y Z : C} {p q n : ι} (h : p + q = n) (g : Map Y Z p) (f : Map X Y q) :
        (e X Z).symm (DirectSum.lof k ι (Map X Z) n (comp h g f)) =
          (e X Y).symm (DirectSum.lof k ι (Map X Y) q f) ≫
            (e Y Z).symm (DirectSum.lof k ι (Map Y Z) p g) := by
      rw [LinearEquiv.symm_apply_eq, he X Y Z p q n h]
    refine ⟨fun X Y p => ⟨fun g => ?_, fun f => ?_⟩,
      fun W X Y Z p q r a b n hrq hqp ha hb f g h => ?_⟩
    all_goals
      refine inj _ _ _ ((e _ _).symm.injective ?_)
      simp only [comp', one', Category.id_comp, Category.comp_id, Category.assoc]

end HigherAlgebra
