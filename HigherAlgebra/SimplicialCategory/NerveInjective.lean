module

public import HigherToposTheory.Chapter1.SimplicialNerve

/-!
# Nerves of injective simplicial functors

Let `F : C ⟶ D` be a simplicial functor that is injective on objects and on the simplices of mapping
spaces. Then the nerve of `F` is injective in each degree. A simplex of the nerve of `D` comes from
`C` if and only if all simplices of mapping spaces that occur in it come from `C`.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace CoherentNerve

private theorem map_app_heq {J C : Type u} [EnrichedCategory SSet.{u} J]
    [EnrichedCategory SSet.{u} C] {s t : EnrichedFunctor SSet.{u} J C} (h : s = t) (x y : J) (m)
    (p : (x ⟶[SSet.{u}] y).obj m) : (s.map x y).app m p ≍ (t.map x y).app m p := by
  subst h
  rfl

private theorem exists_comp_eq {J C D : Type u} [EnrichedCategory SSet.{u} J]
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} C D)
    (hobj : Function.Injective F.obj)
    (hmap : ∀ X Y n, Function.Injective ((F.map X Y).app n)) (s : EnrichedFunctor SSet.{u} J D)
    (h : ∀ x y k (p : (x ⟶[SSet.{u}] y).obj k), ∃ (X Y : C) (f : (X ⟶[SSet.{u}] Y).obj k),
      (⟨F.obj X, F.obj Y, (F.map X Y).app k f⟩ : Σ A B : D, (A ⟶[SSet.{u}] B).obj k) =
        ⟨s.obj x, s.obj y, (s.map x y).app k p⟩) :
    ∃ t : EnrichedFunctor SSet.{u} J C, t.comp SSet.{u} F = s := by
  obtain ⟨o, m, mi, mc⟩ := s
  obtain ⟨g, rfl⟩ : ∃ g : J → C,
      (fun x ↦ F.obj (g x)) = o := by
    have : ∀ x, ∃ X, F.obj X = o x := by
      intro x
      obtain ⟨X, _, _, h⟩ := h x x (op ⦋0⦌) ((eId SSet.{u} x).app _ PUnit.unit)
      exact ⟨X, congrArg Sigma.fst h⟩
    choose g hg using this
    exact ⟨g, funext hg⟩
  have : ∀ x y k p, ∃ f, (F.map (g x) (g y)).app k f = (m x y).app k p := by
    intro x y k p
    obtain ⟨X, Y, f, h⟩ := h x y k p
    obtain rfl : X = g x := hobj (congrArg Sigma.fst h)
    have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    obtain rfl : Y = g y := hobj (congrArg Sigma.fst h')
    exact ⟨f, eq_of_heq (Sigma.mk.inj_iff.1 h').2⟩
  choose N hN using this
  let M (x y) : (x ⟶[SSet.{u}] y) ⟶ (g x ⟶[SSet.{u}] g y) :=
    { app k := ↾fun p ↦ N x y k p
      naturality k l a := ConcreteCategory.hom_ext _ _ fun p ↦ hmap _ _ _ (by
        refine (hN x y l _).trans ((NatTrans.naturality_apply (m x y) a p).trans ?_)
        refine Eq.trans ?_ (NatTrans.naturality_apply (F.map (g x) (g y)) a (N x y k p)).symm
        exact congrArg _ (hN x y k p).symm) }
  have hM (x y) : M x y ≫ F.map (g x) (g y) = m x y :=
    NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ hN x y k p)
  have cancel {A : SSet.{u}} {X Y : C} {a b : A ⟶ (X ⟶[SSet.{u}] Y)}
      (h : a ≫ F.map X Y = b ≫ F.map X Y) : a = b :=
    NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ hmap _ _ _
      (ConcreteCategory.congr_hom (NatTrans.congr_app h k) p))
  refine ⟨⟨g, M, fun x ↦ cancel ?_, fun x y z ↦ cancel ?_⟩, ?_⟩
  · rw [Category.assoc, hM, F.map_id]
    exact mi x
  · rw [Category.assoc, hM, Category.assoc, F.map_comp, tensorHom_comp_tensorHom_assoc, hM, hM]
    exact mc x y z
  · exact EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun x y ↦ (Category.comp_id _).trans (hM x y)

/-- Equal simplices of the nerve have the same values on the mapping spaces of the thickening. -/
theorem map_app_heq_of_eq {C : SmallSimplicialCategory.{u}} {n : ℕ}
    {s t : (simplicialNerveFunctor.obj C) _⦋n⦌} (h : s = t)
    (x y : SimplicialThickening (ULift.{u} (Fin (n + 1)))) (m) (p : (x ⟶[SSet.{u}] y).obj m) :
    (s.map x y).app m p ≍ (t.map x y).app m p :=
  map_app_heq h x y m p

variable {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) (hobj : Function.Injective F.obj)
  (hmap : ∀ X Y n, Function.Injective ((F.map X Y).app n))

include hobj hmap

/-- The nerve of an injective simplicial functor is injective in each degree. -/
theorem injective_map_app (n : ℕ) :
    Function.Injective ((simplicialNerveFunctor.map F).app (op ⦋n⦌)) := by
  rintro ⟨o, m, mi, mc⟩ ⟨o', m', mi', mc'⟩ h
  obtain rfl : o = o' := funext fun x ↦ hobj (congrFun (congrArg EnrichedFunctor.obj h) x)
  obtain rfl : m = m' := by
    funext x y
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    exact hmap _ _ _ (eq_of_heq (map_app_heq_of_eq h x y k p))
  rfl

/-- Let `s` be a simplex of the nerve of `D`. If each simplex of a mapping space that occurs in `s`
comes from `C`, then `s` comes from `C`. -/
theorem exists_map_app_eq {n : ℕ} (s : (simplicialNerveFunctor.obj D) _⦋n⦌)
    (h : ∀ x y k (p : (x ⟶[SSet.{u}] y).obj k), ∃ (X Y : C) (f : (X ⟶[SSet.{u}] Y).obj k),
      (⟨F.obj X, F.obj Y, (F.map X Y).app k f⟩ : Σ A B : D, (A ⟶[SSet.{u}] B).obj k) =
        ⟨s.obj x, s.obj y, (s.map x y).app k p⟩) :
    ∃ t, (simplicialNerveFunctor.map F).app (op ⦋n⦌) t = s :=
  exists_comp_eq F hobj hmap s h

end CoherentNerve

end HigherAlgebra
