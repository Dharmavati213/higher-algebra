module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multi-additive functors

Let `F` be a functor from a product of preadditive categories `A j` to a preadditive category. It is
multi-additive if its action on families of morphisms is additive in each variable. This file
compares the definition with conditions on the functors of one variable that are obtained from `F`
by fixing the other variables. All of them have to be additive. If the categories `A j` have finite
biproducts, it is equivalent that all of them preserve finite coproducts.

In terms of modules, `F` is multi-additive exactly when its action on families of morphisms is
multilinear over the integers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w

namespace HigherAlgebra.MultiAdditive

section Coproducts

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor preserves finite coproducts exactly when it sends coproduct cofans of finite families
to coproduct cofans. -/
theorem preservesFiniteCoproducts_iff_isColimit_cofan [HasFiniteCoproducts C] (G : C ⥤ D) :
    PreservesFiniteCoproducts G ↔
      ∀ (m : ℕ) (a : Fin m → C) (s : C) (ι : ∀ k, a k ⟶ s),
        Nonempty (IsColimit (Cofan.mk s ι)) →
          Nonempty (IsColimit (Cofan.mk (G.obj s) fun k => G.map (ι k))) := by
  constructor
  · intro _ m a s ι ⟨hs⟩
    exact ⟨isColimitMapCoconeCofanMkEquiv G a ι (isColimitOfPreserves G hs)⟩
  · refine fun h => ⟨fun m => ⟨fun {K} => ?_⟩⟩
    let a : Fin m → C := fun k => K.obj ⟨k⟩
    have : PreservesColimit (Discrete.functor a) G :=
      preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct a)
        ((isColimitMapCoconeCofanMkEquiv G a (Sigma.ι a)).symm
          (h m a _ (Sigma.ι a) ⟨coproductIsCoproduct a⟩).some)
    exact preservesColimit_of_iso_diagram G
      (Discrete.natIso fun _ => Iso.refl _ : Discrete.functor a ≅ K)

/-- A functor between preadditive categories that preserves finite coproducts is additive. -/
theorem additive_of_preservesFiniteCoproducts [Preadditive C] [Preadditive D]
    [HasFiniteBiproducts C] (G : C ⥤ D) [PreservesFiniteCoproducts G] : G.Additive := by
  have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  obtain ⟨Z, hZ⟩ := hasZeroObject_of_hasFiniteBiproducts C
  have hz : IsZero (G.obj Z) := by
    rw [IsZero.iff_id_eq_zero]
    exact (IsInitial.isInitialObj G Z hZ.isInitial).hom_ext _ _
  have : G.PreservesZeroMorphisms := ⟨fun X Y => by
    rw [← comp_zero (f := (0 : X ⟶ Z)), G.map_comp, hz.eq_of_tgt (G.map (0 : X ⟶ Z)) 0,
      zero_comp]⟩
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
  exact Functor.additive_of_preservesBinaryBiproducts G

end Coproducts

variable {J : Type w} [dec : DecidableEq J] {A : J → Type u} [∀ j, Category.{v} (A j)]

/-- The functor that puts a variable object in the place `i` and the objects `X j` in the other
places. -/
abbrev insertFunctor (i : J) (X : ∀ j, A j) : A i ⥤ ∀ j, A j :=
  Functor.pi' fun j => if h : i = j then h ▸ 𝟭 (A i) else (Functor.const (A i)).obj (X j)

/-- The functor `insertFunctor i X` replaces the object in the place `i`. -/
theorem insertFunctor_obj (i : J) (X : ∀ j, A j) (a : A i) :
    (insertFunctor i X).obj a = Function.update X i a := by
  funext j
  by_cases h : i = j
  · subst h
    simp
  · simp [h, Function.update_of_ne (Ne.symm h)]

/-- The functor of the `i`th variable in the place `j`. -/
private abbrev component (i : J) (X : ∀ j, A j) (j : J) : A i ⥤ A j :=
  if h : i = j then h ▸ 𝟭 (A i) else (Functor.const (A i)).obj (X j)

private lemma component_self (i : J) (X : ∀ j, A j) : component i X i = 𝟭 (A i) := by
  simp [component]

private lemma component_ne {i j : J} (h : i ≠ j) (X : ∀ j, A j) :
    component i X j = (Functor.const (A i)).obj (X j) := by
  simp [component, h]

variable [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B] [Preadditive B]

/-- A functor on a product of preadditive categories is multi-additive if its action on families of
morphisms is additive in each variable. -/
def IsMultiAdditive (F : (∀ j, A j) ⥤ B) : Prop :=
  ∀ (X Y : ∀ j, A j) (f : X ⟶ Y) (i : J) (g g' : X i ⟶ Y i),
    F.map (Function.update f i (g + g')) =
      F.map (Function.update f i g) + F.map (Function.update f i g')

namespace IsMultiAdditive

variable {F : (∀ j, A j) ⥤ B}

/-- A multi-additive functor sends a family of morphisms with a zero component to zero. -/
theorem map_eq_zero (hF : IsMultiAdditive F) {X Y : ∀ j, A j} (f : X ⟶ Y) (i : J)
    (h : f i = 0) : F.map f = 0 := by
  have := hF X Y f i 0 0
  rw [add_zero, left_eq_add] at this
  rwa [← h, Function.update_eq_self] at this

/-- A multi-additive functor sends a family of objects with a zero object to a zero object. -/
theorem isZero_obj (hF : IsMultiAdditive F) (X : ∀ j, A j) (i : J) (h : IsZero (X i)) :
    IsZero (F.obj X) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id]
  exact hF.map_eq_zero _ i (h.eq_of_src _ _)

/-- The functors of one variable obtained from a multi-additive functor are additive. -/
theorem additive (hF : IsMultiAdditive F) (i : J) (X : ∀ j, A j) :
    (insertFunctor i X ⋙ F).Additive where
  map_add {a b} g g' := by
    have map_const {C D : Type u} [Category.{v} C] [Category.{v} D] {G : C ⥤ D} {d : D}
        (h : G = (Functor.const C).obj d) {X Y : C} (f g : X ⟶ Y) : G.map f = G.map g := by
      subst h; rfl
    have map_add {C : Type u} [Category.{v} C] [Preadditive C] {G : C ⥤ C}
        (h : G = 𝟭 C) {X Y : C} (f g : X ⟶ Y) : G.map (f + g) = G.map f + G.map g := by
      subst h; rfl
    have key (g'' : a ⟶ b) : (insertFunctor i X).map g'' =
        Function.update ((insertFunctor i X).map g) i ((insertFunctor i X).map g'' i) := by
      funext j
      by_cases h : j = i
      · subst h
        exact (Function.update_self
          (β := fun k => (insertFunctor j X).obj a k ⟶ (insertFunctor j X).obj b k) j _ _).symm
      · refine Eq.trans ?_ (Function.update_of_ne
          (β := fun k => (insertFunctor i X).obj a k ⟶ (insertFunctor i X).obj b k) h _ _).symm
        exact map_const (component_ne (Ne.symm h) X) _ _
    have h := hF _ _ ((insertFunctor i X).map g) i ((insertFunctor i X).map g i)
      ((insertFunctor i X).map g' i)
    have hadd : (insertFunctor i X).map (g + g') i =
        (insertFunctor i X).map g i + (insertFunctor i X).map g' i :=
      map_add (component_self i X) g g'
    rw [← hadd, ← key, ← key, ← key] at h
    exact h

/-- The functors of one variable obtained from a multi-additive functor preserve finite
coproducts. -/
theorem preservesFiniteCoproducts (hF : IsMultiAdditive F) (i : J) (X : ∀ j, A j) :
    PreservesFiniteCoproducts (insertFunctor i X ⋙ F) :=
  have := hF.additive i X
  ⟨fun _ => inferInstance⟩

end IsMultiAdditive

omit [∀ j, Preadditive (A j)] in
/-- Changing the component `i` of a family of morphisms factors through the functor of the `i`th
variable. -/
private lemma exists_update_eq (X Y : ∀ j, A j) (f : X ⟶ Y) (i : J) :
    ∃ (a : X ⟶ (insertFunctor i Y).obj (X i)) (b : (insertFunctor i Y).obj (Y i) ⟶ Y),
      ∀ g : X i ⟶ Y i, Function.update f i g = a ≫ (insertFunctor i Y).map g ≫ b := by
  have map_id {C : Type u} [Category.{v} C] {G : C ⥤ C} (h : G = 𝟭 C) {X Y : C} (g : X ⟶ Y) :
      g = eqToHom (by rw [h]; rfl) ≫ G.map g ≫ eqToHom (by rw [h]; rfl) := by
    subst h; simp
  refine ⟨fun j => if h : j = i then eqToHom (by subst h; simp)
      else f j ≫ eqToHom (by simp [Ne.symm h]), fun j => eqToHom (by
        by_cases h : i = j
        · subst h; simp
        · simp [h]), fun g => ?_⟩
  funext j
  by_cases h : j = i
  · subst h
    simp only [Function.update_self, Pi.comp_apply, dite_true]
    exact map_id (component_self j Y) g
  · rw [Function.update_of_ne h]
    simp only [Pi.comp_apply, h, dite_false, Functor.pi'_map]
    have map_const (G : A i ⥤ A j) (hG : G = (Functor.const (A i)).obj (Y j)) :
        f j = (f j ≫ eqToHom (by rw [hG]; rfl)) ≫ G.map g ≫ eqToHom (by rw [hG]; rfl) := by
      subst hG; simp
    exact map_const _ (component_ne (Ne.symm h) Y)

variable (F : (∀ j, A j) ⥤ B)

/-- A functor is multi-additive exactly when it is additive in each variable, with the other
variables fixed. -/
theorem isMultiAdditive_iff_additive :
    IsMultiAdditive F ↔ ∀ (i : J) (X : ∀ j, A j), (insertFunctor i X ⋙ F).Additive := by
  refine ⟨fun h => h.additive, fun hF X Y f i g g' => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_update_eq X Y f i
  have h := (hF i Y).map_add (f := g) (g := g')
  simp only [Functor.comp_map] at h
  simp only [hab, Functor.map_comp, h, Preadditive.comp_add, Preadditive.add_comp]

/-- If the categories `A j` have finite biproducts, a functor is multi-additive exactly when it
preserves finite coproducts in each variable, with the other variables fixed. -/
theorem isMultiAdditive_iff_preservesFiniteCoproducts [∀ j, HasFiniteBiproducts (A j)] :
    IsMultiAdditive F ↔
      ∀ (i : J) (X : ∀ j, A j), PreservesFiniteCoproducts (insertFunctor i X ⋙ F) := by
  refine ⟨fun h => h.preservesFiniteCoproducts, fun h => ?_⟩
  refine (isMultiAdditive_iff_additive F).2 fun i X => ?_
  have := h i X
  exact additive_of_preservesFiniteCoproducts _

/-- A functor is multi-additive exactly when its action on families of morphisms is multilinear
over the integers. -/
theorem isMultiAdditive_iff_exists_multilinearMap :
    IsMultiAdditive F ↔ ∀ X Y : ∀ j, A j,
      ∃ μ : (∀ j, X j ⟶ Y j) →ₘₗ[ℤ] (F.obj X ⟶ F.obj Y), ∀ f, μ f = F.map f := by
  constructor
  · intro h X Y
    let a (f : ∀ j, X j ⟶ Y j) (i : J) : (X i ⟶ Y i) →+ (F.obj X ⟶ F.obj Y) :=
      AddMonoidHom.mk' (fun g => F.map (X := X) (Y := Y) (Function.update f i g)) (h X Y f i)
    refine ⟨{ toFun := fun f => F.map f
              map_update_add' := ?_
              map_update_smul' := ?_ }, fun _ => rfl⟩
    · intro inst f i g g'
      rw [Subsingleton.elim inst dec]
      exact h X Y f i g g'
    · intro inst f i c g
      rw [Subsingleton.elim inst dec]
      exact map_zsmul (a f i) c g
  · intro h X Y f i g g'
    obtain ⟨μ, hμ⟩ := h X Y
    exact (hμ _).symm.trans ((μ.map_update_add f i g g').trans
      (congrArg₂ (· + ·) (hμ _) (hμ _)))

end HigherAlgebra.MultiAdditive
