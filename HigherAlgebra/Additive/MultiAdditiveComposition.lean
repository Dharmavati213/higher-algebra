module

public import HigherAlgebra.Additive.MultiAdditive

/-!
# Sums, composition and change of variables for multi-additive functors

A multi-additive functor `F` commutes with finite sums in each variable. If a sum is given in every
variable, then `F` sends the family of the sums to the sum over all choices of one term in each
variable.

Multi-additive functors can be composed. The variables `j` are divided into groups by a map `α`.
A functor `G i` is applied to the variables of the group `i`, and `F` is applied to the values. The
variables of a multi-additive functor can also be renamed by a bijection.
-/

public section

open CategoryTheory

universe v v' v₁ v₂ v₃ u u' u₁ u₂ u₃ w w'

namespace HigherAlgebra.MultiAdditive

namespace IsMultiAdditive

variable {J : Type w} [DecidableEq J] {A : J → Type u} [∀ j, Category.{v} (A j)]
  [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B] [Preadditive B] {F : (∀ j, A j) ⥤ B}

/-- A multi-additive functor commutes with linear combinations in one variable. -/
theorem map_update_sum_zsmul (hF : IsMultiAdditive F) {X Y : ∀ j, A j} (f : X ⟶ Y) (i : J)
    {R : Type*} (s : Finset R) (c : R → ℤ) (g : R → (X i ⟶ Y i)) :
    F.map (Function.update f i (∑ r ∈ s, c r • g r)) =
      ∑ r ∈ s, c r • F.map (Function.update f i (g r)) := by
  let a : (X i ⟶ Y i) →+ (F.obj X ⟶ F.obj Y) :=
    AddMonoidHom.mk' (fun g => F.map (X := X) (Y := Y) (Function.update f i g)) (hF X Y f i)
  exact (map_sum a _ _).trans (Finset.sum_congr rfl fun r _ => map_zsmul a _ _)

variable [Fintype J]

/-- A multi-additive functor sends a family of sums to the sum over all choices of one term in each
variable. -/
protected theorem map_sum (hF : IsMultiAdditive F) {X Y : ∀ j, A j} {R : J → Type*}
    (s : ∀ j, Finset (R j)) (g : ∀ j, R j → (X j ⟶ Y j)) :
    F.map (X := X) (Y := Y) (fun j => ∑ r ∈ s j, g j r) =
      ∑ P ∈ Fintype.piFinset s, F.map (X := X) (Y := Y) (fun j => g j (P j)) := by
  classical
  obtain ⟨μ, hμ⟩ := (isMultiAdditive_iff_exists_multilinearMap F).1 hF X Y
  exact (hμ _).symm.trans ((μ.map_sum_finset g s).trans (Finset.sum_congr rfl fun P _ => hμ _))

/-- Let the identity of each `X j` be a sum of endomorphisms `e j r`. Then maps out of `F.obj X` are
determined by their composites with the values of `F` on the families of these endomorphisms. -/
theorem hom_ext_of_id_eq_sum (hF : IsMultiAdditive F) {X : ∀ j, A j} {R : J → Type*}
    (s : ∀ j, Finset (R j)) (e : ∀ j, R j → (X j ⟶ X j)) (he : ∀ j, 𝟙 (X j) = ∑ r ∈ s j, e j r)
    {Z : B} {f g : F.obj X ⟶ Z} (h : ∀ P : ∀ j, R j, (∀ j, P j ∈ s j) →
      F.map (X := X) (Y := X) (fun j => e j (P j)) ≫ f =
        F.map (X := X) (Y := X) (fun j => e j (P j)) ≫ g) : f = g := by
  have h₁ : 𝟙 (F.obj X) = ∑ P ∈ Fintype.piFinset s,
      F.map (X := X) (Y := X) (fun j => e j (P j)) := by
    rw [← hF.map_sum, ← F.map_id]
    exact congrArg F.map (funext he)
  rw [← Category.id_comp f, ← Category.id_comp g, h₁, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun P hP => h P (Fintype.mem_piFinset.1 hP)

end IsMultiAdditive

section Composition

variable {I : Type w} {J : Type w'} (α : J → I)
  {A : J → Type u₁} [∀ j, Category.{v₁} (A j)] {B : I → Type u₂} [∀ i, Category.{v₂} (B i)]
  {C : Type u₃} [Category.{v₃} C] (F : (∀ i, B i) ⥤ C)
  (G : ∀ i, (∀ j : {j // α j = i}, A j) ⥤ B i)

/-- The composite of a functor `F` of variables `i` with functors `G i` of the variables `j` with
`α j = i`. -/
@[expose] def groupedComp : (∀ j, A j) ⥤ C :=
  Functor.pi' (fun i => Functor.pi' (fun j : {j // α j = i} => Pi.eval A j) ⋙ G i) ⋙ F

variable [DecidableEq I] [DecidableEq J] [∀ i, DecidableEq {j // α j = i}]
  [∀ j, Preadditive (A j)] [∀ i, Preadditive (B i)] [Preadditive C] {F G}

/-- A composite of multi-additive functors is multi-additive. -/
theorem IsMultiAdditive.groupedComp (hF : IsMultiAdditive F) (hG : ∀ i, IsMultiAdditive (G i)) :
    IsMultiAdditive (groupedComp α F G) := by
  intro X Y f j g g'
  let j₀ : {j' // α j' = α j} := ⟨j, rfl⟩
  let c (f : X ⟶ Y) (i : I) : (G i).obj (fun j => X j) ⟶ (G i).obj (fun j => Y j) :=
    (G i).map (X := fun j => X j) (Y := fun j => Y j) fun j => f j
  have key (g : X j ⟶ Y j) : c (Function.update f j g) = Function.update (c f) (α j)
      ((G (α j)).map (X := fun j => X j) (Y := fun j => Y j)
        (Function.update (fun j' : {j' // α j' = α j} => f j') j₀ g)) := by
    funext i
    by_cases h : i = α j
    · subst h
      rw [Function.update_self]
      refine congrArg (G _).map (funext fun j' => ?_)
      by_cases h : j' = j₀
      · subst h
        exact (Function.update_self (β := fun j => X j ⟶ Y j) j g f).trans
          (Function.update_self (β := fun j' : {j' // α j' = α j} => X j' ⟶ Y j') j₀ g _).symm
      · rw [Function.update_of_ne h]
        exact Function.update_of_ne (fun h' => h (Subtype.ext h')) _ _
    · rw [Function.update_of_ne h]
      refine congrArg (G i).map (funext fun j' => ?_)
      exact Function.update_of_ne (fun h' => h (by rw [← j'.2, h'])) _ _
  have hc (f) : (MultiAdditive.groupedComp α F G).map f = F.map (c f) := rfl
  rw [hc, hc, hc, key, key, key]
  exact (congrArg (fun t => F.map (Function.update (c f) (α j) t)) (hG _ _ _ _ j₀ g g')).trans
    (hF _ _ _ _ _ _)

end Composition

section Reindex

variable {J : Type w} {J' : Type w'} [DecidableEq J] [DecidableEq J'] {A : J → Type u}
  [∀ j, Category.{v} (A j)] [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B]
  [Preadditive B]

/-- A multi-additive functor remains multi-additive if its variables are renamed by a bijection. -/
theorem IsMultiAdditive.comap_comp (σ : J' ≃ J) {G : (∀ i, A (σ i)) ⥤ B} (hG : IsMultiAdditive G) :
    IsMultiAdditive (Pi.comap A σ ⋙ G) := by
  intro X Y f i g g'
  obtain ⟨j, rfl⟩ := σ.surjective i
  have h (g'' : X (σ j) ⟶ Y (σ j)) : (Pi.comap A σ).map (Function.update f (σ j) g'') =
      Function.update (β := fun i => X (σ i) ⟶ Y (σ i)) (fun i => f (σ i)) j g'' := by
    funext l
    by_cases hl : l = j
    · subst hl
      exact (Function.update_self (σ l) g'' f).trans
        (Function.update_self (β := fun i => X (σ i) ⟶ Y (σ i)) l g'' _).symm
    · exact (Function.update_of_ne (fun h => hl (σ.injective h)) g'' f).trans
        (Function.update_of_ne (β := fun i => X (σ i) ⟶ Y (σ i)) hl g'' (fun i => f (σ i))).symm
  simp only [Functor.comp_map, h]
  exact hG (fun i => X (σ i)) (fun i => Y (σ i)) (fun i => f (σ i)) j g g'

end Reindex

end HigherAlgebra.MultiAdditive
