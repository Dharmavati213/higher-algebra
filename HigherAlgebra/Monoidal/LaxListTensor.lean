module

public import HigherAlgebra.Monoidal.ListTensorJoin

/-!
# Lax symmetric monoidal functors and ordered tensor products

A lax symmetric monoidal structure on a functor `F` gives a map `laxMap` from the tensor product of
the `F.obj (X i)` along a list to `F.obj` of the tensor product of the `X i`. It is built from the
unit and the multiplication of `F`. The file proves by induction on lists that `laxMap` is
compatible with permutations, concatenation, joining blocks and renaming.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace HigherAlgebra

namespace ListTensor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D] {F : C ⥤ D}

open Functor.LaxMonoidal in
/-- The multiplication of a lax symmetric monoidal functor is compatible with the exchange. -/
lemma μ_exchange [F.LaxBraided] (P Q R : C) :
    exchange (F.obj P) (F.obj Q) (F.obj R) ≫ F.obj Q ◁ μ F P R ≫ μ F Q (P ⊗ R) =
      F.obj P ◁ μ F Q R ≫ μ F P (Q ⊗ R) ≫ F.map (exchange P Q R) := by
  simp only [exchange, Functor.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.associativity F Q P R, ← comp_whiskerRight_assoc,
    ← Functor.LaxBraided.braided, comp_whiskerRight_assoc, μ_natural_left_assoc,
    ← cancel_epi (α_ (F.obj P) (F.obj Q) (F.obj R)).hom, Iso.hom_inv_id_assoc,
    ← associativity_assoc]
  simp only [← F.map_comp, Iso.hom_inv_id_assoc]

omit [SymmetricCategory C] [SymmetricCategory D] in
open Functor.LaxMonoidal in
/-- The associativity of a lax monoidal functor, with inverse associators. -/
lemma μ_associator_inv [F.LaxMonoidal] (P Q R : C) :
    (α_ (F.obj P) (F.obj Q) (F.obj R)).inv ≫ μ F P Q ▷ F.obj R ≫ μ F (P ⊗ Q) R =
      F.obj P ◁ μ F Q R ≫ μ F P (Q ⊗ R) ≫ F.map (α_ P Q R).inv := by
  rw [Iso.inv_comp_eq, ← associativity_assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
    Category.comp_id]

variable (L : F.LaxBraided)

/-- The map from the tensor product of the `F.obj (X i)` to `F.obj` of the tensor product. -/
def laxMap {I : Type w} (X : I → C) (l : List I) : listTensor (fun i ↦ F.obj (X i)) l ⟶ F.obj
    (listTensor X l) :=
  List.rec L.ε (fun i l f ↦ F.obj (X i) ◁ f ≫ L.μ (X i) (listTensor X l)) l

variable {I J A : Type w}

/-- The recursion for `laxMap`. -/
lemma laxMap_cons (X : I → C) (i : I) (l : List I) :
    laxMap L X (i :: l) = F.obj (X i) ◁ laxMap L X l ≫ L.μ (X i) (listTensor X l) := rfl

/-- The multiplication `L.μ` is natural. -/
@[reassoc]
lemma μ_naturality {P P' Q Q' : C} (f : P ⟶ P') (g : Q ⟶ Q') :
    (F.map f ⊗ₘ F.map g) ≫ L.μ P' Q' = L.μ P Q ≫ F.map (f ⊗ₘ g) := by
  let _ := L
  exact Functor.LaxMonoidal.μ_natural F f g

/-- The multiplication `L.μ` is natural in the second variable. -/
@[reassoc]
lemma μ_whiskerLeft {P Q Q' : C} (g : Q ⟶ Q') :
    F.obj P ◁ F.map g ≫ L.μ P Q' = L.μ P Q ≫ F.map (P ◁ g) := by
  let _ := L
  exact Functor.LaxMonoidal.μ_natural_right F P g

/-- `laxMap` is compatible with an exchange of two neighbours. -/
@[reassoc]
lemma laxMap_swap (X : I → C) {l l' : List I} (s : AdjSwap l l') :
    swap (fun i ↦ F.obj (X i)) s ≫ laxMap L X l' = laxMap L X l ≫ F.map (swap X s) := by
  induction s with
  | head x y r =>
    have h := exchange_naturality (𝟙 (F.obj (X x))) (𝟙 (F.obj (X y))) (laxMap L X r)
    simp only [id_tensorHom] at h
    simp only [laxMap_cons, swap, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← reassoc_of% h]
    congr 1
    let _ := L
    exact μ_exchange (F := F) (X x) (X y) (listTensor X r)
  | tail b s ih =>
    simp only [laxMap_cons, swap, Category.assoc]
    rw [← μ_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_comp_assoc]

/-- `laxMap` is compatible with permutations. -/
@[reassoc]
lemma laxMap_permute (X : I → C) {l l' : List I} (h : l.Perm l') (h' : l'.Nodup) :
    permute (fun i ↦ F.obj (X i)) l l' h h' ≫ laxMap L X l' = laxMap L X l ≫ F.map
      (permute X l l' h h') := by
  induction reflTransGen_adjSwap h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [permute_self, permute_self, F.map_id, Category.id_comp, Category.comp_id]
  | head h1 h2 ih =>
    obtain ⟨s⟩ := h1
    have hc := s.perm.symm.trans h
    rw [permute_swap _ h hc h' s, permute_swap _ h hc h' s, Category.assoc, ih hc, F.map_comp,
      laxMap_swap_assoc]

/-- `laxMap` is compatible with concatenation. -/
@[reassoc]
lemma laxMap_split (X : I → C) (l r : List I) :
    split (fun i ↦ F.obj (X i)) l r ≫ (laxMap L X l ⊗ₘ laxMap L X r) ≫ L.μ (listTensor X l)
      (listTensor X r) =
      laxMap L X (l ++ r) ≫ F.map (split X l r) := by
  let _ := L
  induction l with
  | nil =>
    change (λ_ _).inv ≫ (Functor.LaxMonoidal.ε F ⊗ₘ laxMap L X r) ≫ Functor.LaxMonoidal.μ F (𝟙_ C)
      (listTensor X r) =
      laxMap L X r ≫ F.map (λ_ _).inv
    rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
      Functor.LaxMonoidal.left_unitality_inv]
  | cons a l ih =>
    have a1 := μ_associator_inv (F := F) (X a) (listTensor X l) (listTensor X r)
    have a2 : (F.obj (X a) ◁ laxMap L X l ≫ L.μ (X a) (listTensor X l) ⊗ₘ laxMap L X r) =
        (F.obj (X a) ◁ laxMap L X l ⊗ₘ laxMap L X r) ≫ L.μ (X a) (listTensor X l) ▷ F.obj
          (listTensor X r) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [laxMap_cons]
    change (F.obj (X a) ◁ split _ l r ≫ (α_ _ _ _).inv) ≫ (_ ⊗ₘ _) ≫ _ =
      (F.obj (X a) ◁ laxMap L X (l ++ r) ≫ L.μ (X a) (listTensor X (l ++ r))) ≫ F.map
        (X a ◁ split X l r ≫ (α_ _ _ _).inv)
    have a3 : (α_ (F.obj (X a)) (listTensor (fun i ↦ F.obj (X i)) l)
      (listTensor (fun i ↦ F.obj (X i)) r)).inv ≫
        (F.obj (X a) ◁ laxMap L X l ⊗ₘ laxMap L X r) = F.obj (X a) ◁
          (laxMap L X l ⊗ₘ laxMap L X r) ≫
          (α_ _ _ _).inv := by
      rw [← id_tensorHom, ← associator_inv_naturality, id_tensorHom]
    rw [a2, F.map_comp, Category.assoc, Category.assoc, Category.assoc, ← μ_whiskerLeft_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← ih, reassoc_of% a3]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 2

/-- `laxMap` is compatible with joining blocks. -/
@[reassoc]
lemma laxMap_join (X : I → C) {Y : J → C} {p : J → List I} (φ : ∀ j, listTensor X (p j) ⟶ Y j)
    (m : List J) :
    join (fun i ↦ F.obj (X i)) (Y := fun j ↦ F.obj (Y j))
      (fun j ↦ laxMap L X (p j) ≫ F.map (φ j)) m ≫
      laxMap L Y m = laxMap L X (m.flatMap p) ≫ F.map (join X φ m) := by
  induction m with
  | nil =>
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)).symm
  | cons j m ih =>
    rw [join_cons, join_cons, laxMap_cons, F.map_comp]
    have := laxMap_split_assoc L X (p j) (m.flatMap p) (F.map (φ j ⊗ₘ join X φ m))
    refine Eq.trans ?_ this
    rw [Category.assoc, ← μ_naturality]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, ih, Category.comp_id,
      tensorHom_comp_tensorHom_assoc]

/-- `laxMap` is compatible with renaming. -/
@[reassoc]
lemma laxMap_rename (X : I → C) (g : A → I) (l : List A) :
    rename (X := fun i ↦ F.obj (X i)) (g := g) (fun _ ↦ rfl) l ≫ laxMap L (fun a ↦ X (g a)) l =
      laxMap L X (l.map g) ≫ F.map (rename (X := X) (fun _ ↦ rfl) l) := by
  induction l with
  | nil =>
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)).symm
  | cons a l ih =>
    rw [rename_cons, rename_cons]
    simp only [eqToHom_refl, id_tensorHom]
    rw [laxMap_cons]
    change _ = (F.obj (X (g a)) ◁ laxMap L X (l.map g) ≫ L.μ (X (g a)) (listTensor X (l.map g))) ≫ _
    rw [Category.assoc, ← μ_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_comp_assoc]

/-- For one entry, `laxMap` is given by unitors. -/
lemma laxMap_singleton (X : I → C) (i : I) :
    laxMap L X [i] ≫ F.map (ρ_ (X i)).hom = (ρ_ (F.obj (X i))).hom := by
  let _ := L
  have := Functor.LaxMonoidal.right_unitality F (X i)
  rw [this, laxMap_cons, Category.assoc]
  rfl

/-- For one entry, `laxMap` is an isomorphism. -/
lemma isIso_laxMap_singleton (X : I → C) (i : I) : IsIso (laxMap L X [i]) := by
  have : IsIso (laxMap L X [i] ≫ F.map (ρ_ (X i)).hom) := by
    rw [laxMap_singleton]; infer_instance
  exact IsIso.of_isIso_comp_right _ (F.map (ρ_ (X i)).hom)

/-- If the unit and the multiplication are isomorphisms, then `laxMap` is an isomorphism. -/
lemma isIso_laxMap (h : IsIso L.ε) (h' : ∀ X Y : C, IsIso (L.μ X Y)) (X : I → C) (l : List I) :
    IsIso (laxMap L X l) := by
  induction l with
  | nil => exact h
  | cons a l ih => rw [laxMap_cons]; infer_instance

end ListTensor

end HigherAlgebra
