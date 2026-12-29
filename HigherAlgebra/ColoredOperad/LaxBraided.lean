module

public import HigherAlgebra.ColoredOperad.Hom
public import HigherAlgebra.ColoredOperad.OfSymmetricMonoidal
public import HigherAlgebra.Monoidal.LaxListTensor
public import Mathlib.Data.Fintype.Sum

/-!
# Lax symmetric monoidal functors and morphisms of colored operads

Let `E` and `E'` be the colored operads of symmetric monoidal categories `C` and `D`, and let `F` be
a functor from `C` to `D`. A lax symmetric monoidal structure on `F` sends the operation of a map
`f` to the operation of `F.map f`, composed with the map from the tensor product of the `F.obj (X
i)` to `F.obj` of the tensor product. The file proves that this is a morphism of colored operads
that is `F` on colors and on operations with one input (`existsUnique_isHomOver`).

If `F` is an equivalence of categories, this morphism is bijective on operations if and only if the
unit and the multiplication of `F` are isomorphisms (`IsInducedBy.bijective_iff`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v₁ v₂ v₁' v₂' u₁ u₂

namespace HigherAlgebra

open ListTensor

namespace ColoredOperad

namespace IsOfSymmetricMonoidal

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {Mul : ∀ (I : Type w) [Finite I], (I → C) → C → Type v₁'}
  {Mul' : ∀ (I : Type w) [Finite I], (I → D) → D → Type v₂'}
  {E : ColoredOperad C Mul} {E' : ColoredOperad D Mul'}
  {κ : ∀ {I : Type w} [Finite I] (l : List I), IsOrder l → ∀ (X : I → C) (Y : C),
    (listTensor X l ⟶ Y) ≃ Mul I X Y}
  {κ' : ∀ {I : Type w} [Finite I] (l : List I), IsOrder l → ∀ (X : I → D) (Y : D),
    (listTensor X l ⟶ Y) ≃ Mul' I X Y}
  {F : C ⥤ D}

/-! ### The morphism of a lax symmetric monoidal functor -/

variable (κ κ') in
/-- The maps `Φ` of operations are induced by the lax symmetric monoidal structure `L` on `F`. -/
structure IsInducedBy (L : F.LaxBraided) (Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
    Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)) : Prop where
  /-- The operation of `f` goes to the operation of `F.map f`, composed with the map from the tensor
  product of the `F.obj (X i)` to `F.obj` of the tensor product. -/
  apply : ∀ {I : Type w} [Finite I] (l : List I) (h : IsOrder l) (X : I → C) (Y : C)
    (f : listTensor X l ⟶ Y),
    Φ (κ l h X Y f) = κ' l h (fun i ↦ F.obj (X i)) (F.obj Y) (laxMap L.toLaxMonoidal X l ≫ F.map f)

variable (E E' κ κ' F) in
/-- The maps `Φ` of operations form a morphism of colored operads that is `F` on colors and on
operations with one input. -/
structure IsHomOver (Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
    Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)) : Prop where
  /-- The maps form a morphism of colored operads. -/
  isHom : IsHom E E' F.obj Φ
  /-- The morphism is `F` on operations with one input. -/
  unary : ∀ {X Y : C} (f : X ⟶ Y), Φ (unary κ f) = unary κ' (F.map f)

variable (κ κ') in
/-- The maps of operations that are induced by a lax symmetric monoidal structure. -/
noncomputable def ofLaxBraided (L : F.LaxBraided) {I : Type w} [Finite I] {X : I → C} {Y : C}
    (m : Mul I X Y) : Mul' I (fun i ↦ F.obj (X i)) (F.obj Y) :=
  κ' (order I) (isOrder_order I) _ _
    (laxMap L.toLaxMonoidal X (order I) ≫ F.map ((κ (order I) (isOrder_order I) X Y).symm m))

/-- The maps `ofLaxBraided` are induced by the lax symmetric monoidal structure. -/
theorem isInducedBy_ofLaxBraided (H : IsOfSymmetricMonoidal E κ) (H' : IsOfSymmetricMonoidal E' κ')
    (L : F.LaxBraided) : IsInducedBy κ κ' L (fun m ↦ ofLaxBraided κ κ' L m) := by
  refine ⟨fun {I} _ l h X Y f ↦ ?_⟩
  rw [← H.apply_permute (isOrder_order I) h X f]
  change κ' _ _ _ _ (laxMap L.toLaxMonoidal X (order I) ≫
    F.map ((κ (order I) (isOrder_order I) X Y).symm (κ (order I) (isOrder_order I) X Y _))) =
      κ' l h _ _ _
  rw [Equiv.symm_apply_apply, F.map_comp, ← laxMap_permute_assoc]
  exact H'.apply_permute (isOrder_order I) h _ _

namespace IsInducedBy

variable {L : F.LaxBraided} {Φ Φ' : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
  Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)}

/-- The maps induced by a lax symmetric monoidal structure form a morphism of colored operads. -/
theorem isHomOver (h : IsInducedBy κ κ' L Φ) (H : IsOfSymmetricMonoidal E κ)
    (H' : IsOfSymmetricMonoidal E' κ') : IsHomOver E E' κ κ' F Φ := by
  have hu {X Y : C} (f : X ⟶ Y) : Φ (unary κ f) = unary κ' (F.map f) := by
    refine (h.apply _ _ _ _ _).trans ?_
    rw [F.map_comp, ← Category.assoc]
    exact congrArg (fun t ↦ κ' [PUnit.unit] .punit (fun _ ↦ F.obj X) (F.obj Y) (t ≫ F.map f))
      (laxMap_singleton L.toLaxMonoidal (fun _ : PUnit.{w + 1} ↦ X) PUnit.unit)
  refine ⟨⟨fun X ↦ ?_, ?_⟩, hu⟩
  · rw [← H.unary_id X, hu, F.map_id, H'.unary_id]
  · intro I J _ _ G _ e X W Y Z hW φ ψ
    obtain rfl : W = fun j a ↦ X (e ⟨j, a⟩) := funext₂ hW
    have oG := fun j ↦ isOrder_order (G j)
    choose φ' hφ using fun j ↦ exists_eq (κ := κ) (oG j) (φ j)
    obtain ⟨ψ', rfl⟩ := exists_eq (κ := κ) (isOrder_order J) ψ
    obtain rfl : φ = _ := funext hφ
    refine (congrArg Φ (H.comp_apply e X Y Z oG (isOrder_order J) φ' ψ')).trans
      ((h.apply _ _ _ _ _).trans ?_)
    refine Eq.trans ?_ ((H'.comp_apply e (fun i ↦ F.obj (X i)) (fun j ↦ F.obj (Y j)) (F.obj Z) oG
      (isOrder_order J) (fun j ↦
        laxMap L.toLaxMonoidal (fun a ↦ X (e ⟨j, a⟩)) (order (G j)) ≫ F.map (φ' j))
      (laxMap L.toLaxMonoidal Y (order J) ≫ F.map ψ')).symm.trans ?_)
    · rw [F.map_comp, ← laxMap_join_assoc]
      congr 3
      funext j
      rw [F.map_comp, ← laxMap_rename_assoc]
    · exact (congrArg₂ (E'.comp e fun _ _ ↦ rfl) (funext fun j ↦ h.apply _ _ _ _ _)
        (h.apply _ _ _ _ _)).symm

/-- A lax symmetric monoidal structure induces at most one family of maps of operations. -/
theorem unique (h : IsInducedBy κ κ' L Φ) (h' : IsInducedBy κ κ' L Φ') {I : Type w} [Finite I]
    {X : I → C} {Y : C} (m : Mul I X Y) : Φ m = Φ' m := by
  obtain ⟨f, rfl⟩ := exists_eq (κ := κ) (isOrder_order I) m
  exact (h.apply _ _ _ _ _).trans (h'.apply _ _ _ _ _).symm

end IsInducedBy

/-- A lax symmetric monoidal structure induces exactly one family of maps, and it is a morphism of
colored operads. -/
theorem existsUnique_isHomOver (H : IsOfSymmetricMonoidal E κ) (H' : IsOfSymmetricMonoidal E' κ')
    (L : F.LaxBraided) :
    ∃! Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
      Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y),
      IsHomOver E E' κ κ' F Φ ∧ IsInducedBy κ κ' L Φ :=
  have h := isInducedBy_ofLaxBraided H H' L
  ⟨fun m ↦ ofLaxBraided κ κ' L m, ⟨h.isHomOver H H', h⟩, fun Φ hΦ ↦ by
    funext I _ X Y m
    exact hΦ.2.unique h m⟩

/-! ### Isomorphisms -/

/-- Two objects as a family on the standard type with two elements. -/
abbrev pair {A : Type*} (X Y : A) : PUnit.{w + 1} ⊕ PUnit.{w + 1} → A :=
  Sum.elim (fun _ ↦ X) (fun _ ↦ Y)

/-- The order of the standard type with two elements. -/
theorem isOrder_pair : IsOrder [(.inl ⟨⟩ : PUnit.{w + 1} ⊕ PUnit.{w + 1}), .inr ⟨⟩] :=
  ⟨by simp, by rintro (_ | _) <;> simp⟩

/-- The order of the empty type. -/
theorem isOrder_nil : IsOrder ([] : List PEmpty.{w + 1}) := ⟨List.nodup_nil, fun i ↦ i.elim⟩

variable {Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
  Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)}

omit [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D] in
private theorem bijective_comp_map_iff [F.IsEquivalence] {P : D} {Q : C} (g : P ⟶ F.obj Q) :
    (∀ Y : C, Function.Bijective fun f : Q ⟶ Y ↦ g ≫ F.map f) ↔ IsIso g := by
  rw [isIso_iff_coyoneda_map_bijective]
  have e (Y : C) : (fun f : Q ⟶ Y ↦ g ≫ F.map f) =
      (fun f : F.obj Q ⟶ F.obj Y ↦ g ≫ f) ∘ F.map := rfl
  simp only [e, Function.Bijective.of_comp_iff _ ⟨F.map_injective, F.map_surjective⟩]
  refine ⟨fun hb Z ↦ ?_, fun hb Y ↦ hb _⟩
  let i := F.objObjPreimageIso Z
  have : (fun f : F.obj Q ⟶ Z ↦ g ≫ f) =
      i.homToEquiv ∘ (fun f ↦ g ≫ f) ∘ i.homToEquiv.symm := by
    funext f; simp [Iso.homToEquiv]
  rw [this]
  exact i.homToEquiv.bijective.comp ((hb _).comp i.homToEquiv.symm.bijective)

/-- If `F` is an equivalence, the induced morphism is bijective on operations if and only if the
lax symmetric monoidal structure consists of isomorphisms. -/
theorem IsInducedBy.bijective_iff {L : F.LaxBraided} (h : IsInducedBy κ κ' L Φ)
    [F.IsEquivalence] :
    (∀ (I : Type w) [Finite I] (X : I → C) (Y : C), Function.Bijective
      (Φ : Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y))) ↔
      IsIso L.ε ∧ ∀ X Y : C, IsIso (L.μ X Y) := by
  have key {I : Type w} [Finite I] {l : List I} (hl : IsOrder l) (X : I → C) :
      (∀ Y, Function.Bijective (Φ : Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y))) ↔
        IsIso (laxMap L.toLaxMonoidal X l) := by
    rw [← bijective_comp_map_iff]
    refine forall_congr' fun Y ↦ ?_
    have e : (Φ : Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)) ∘ κ l hl X Y =
        κ' l hl (fun i ↦ F.obj (X i)) (F.obj Y) ∘ fun f ↦ laxMap L.toLaxMonoidal X l ≫ F.map f :=
      funext fun f ↦ h.apply l hl X Y f
    rw [← Function.Bijective.of_comp_iff _ (κ l hl X Y).bijective, e,
      Function.Bijective.of_comp_iff' (κ' l hl _ _).bijective]
  constructor
  · refine fun hb ↦ ⟨(key isOrder_nil PEmpty.elim).1 fun Y ↦ hb _ _ _, fun X Y ↦ ?_⟩
    have h₁ : IsIso (F.obj X ◁ laxMap L.toLaxMonoidal (pair.{w} X Y) [.inr ⟨⟩] ≫
        L.μ X (Y ⊗ 𝟙_ C)) :=
      (key isOrder_pair.{w} (pair X Y)).1 fun Z ↦ hb _ _ _
    have h₂ := isIso_laxMap_singleton L.toLaxMonoidal (pair.{w} X Y) (.inr ⟨⟩)
    have h₃ : IsIso (L.μ X (Y ⊗ 𝟙_ C)) :=
      IsIso.of_isIso_comp_left (F.obj X ◁ laxMap L.toLaxMonoidal (pair.{w} X Y) [.inr ⟨⟩]) _
    have h₄ : IsIso (F.obj X ◁ F.map (ρ_ Y).hom ≫ L.μ X Y) := by
      rw [μ_whiskerLeft]; infer_instance
    exact IsIso.of_isIso_comp_left (F.obj X ◁ F.map (ρ_ Y).hom) _
  · rintro ⟨h₁, h₂⟩ I _ X Y
    exact (key (isOrder_order I) X).2 (isIso_laxMap L.toLaxMonoidal h₁ h₂ X _) Y

end IsOfSymmetricMonoidal

end ColoredOperad

end HigherAlgebra
