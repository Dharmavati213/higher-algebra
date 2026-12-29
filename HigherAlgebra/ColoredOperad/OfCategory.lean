module

public import HigherAlgebra.ColoredOperad.Hom
public import Mathlib.CategoryTheory.EqToHom

/-!
# The colored operad of a category

A category `A` gives a colored operad with the objects of `A` as colors. There are no operations
unless the index type has exactly one element `i`. In that case the operations from `X` to `Y` are
the morphisms `X i ⟶ Y`.

`ColoredOperad.IsOfCategory E κ` characterizes this operad. The bijections `κ` identify morphisms
with operations, and they respect identities and composition. `ColoredOperad.ofCategory` is a
construction.

The main result is the universal property `IsOfCategory.existsUnique_isHom`. Functors from `A` to
the underlying category of a colored operad `P` extend uniquely to morphisms from the operad of `A`
to `P`. For the proof, an operation of `E` is a relabelled morphism of `A`. So its image must be the
relabelled image of the morphism, and the rules for relabelling show that this is a morphism.

For the operad `E` of a category `B`, the functors `IsOfCategory.unit` and `IsOfCategory.counit`
identify `B` with the underlying category of `E`. A colored operad `P` that has only unary
operations is the operad of its underlying category. This is `isOfCategory_underlying`.
-/

@[expose] public section

open CategoryTheory

universe u u' v v' w

namespace HigherAlgebra

namespace ColoredOperad

/-! ### Operations of the colored operad of a category -/

/-- The operations of the colored operad of a category. The index type has exactly one element, and
the operation is a morphism from the color of this element. -/
structure UnaryOperation (A : Type u) [Category.{v} A] (I : Type w) (X : I → A) (Y : A) :
    Type v where
  /-- The index type has exactly one element. -/
  exists_forall_eq : ∃ i : I, ∀ i', i' = i
  /-- The morphism from the color of the chosen element. -/
  hom : X exists_forall_eq.choose ⟶ Y

namespace UnaryOperation

variable {A : Type u} [Category.{v} A] {I : Type w} {X : I → A} {Y : A}

/-- The morphism of a unary operation at any index. -/
noncomputable def homAt (m : UnaryOperation A I X Y) (i : I) : X i ⟶ Y :=
  eqToHom (congrArg X (m.exists_forall_eq.choose_spec i)) ≫ m.hom

/-- The unary operation of a morphism from the color of the only index. -/
noncomputable def ofHom (i : I) (hi : ∀ i', i' = i) (f : X i ⟶ Y) : UnaryOperation A I X Y :=
  ⟨⟨i, hi⟩, eqToHom (congrArg X (hi _)) ≫ f⟩

/-- `homAt` recovers the morphism of `ofHom`. -/
@[simp]
theorem homAt_ofHom (i : I) (hi : ∀ i', i' = i) (f : X i ⟶ Y) : (ofHom i hi f).homAt i = f := by
  simp [homAt, ofHom]

/-- Two unary operations are equal if their morphisms agree at every index. -/
theorem ext_homAt {m m' : UnaryOperation A I X Y} (h : ∀ i, m.homAt i = m'.homAt i) : m = m' := by
  obtain ⟨hI, f⟩ := m
  obtain ⟨hI', f'⟩ := m'
  have := h hI.choose
  simp only [homAt, eqToHom_refl, Category.id_comp] at this
  rw [this]

/-- Morphisms from the color of the only index are the same as unary operations. -/
noncomputable def homEquiv (i : I) (hi : ∀ i', i' = i) (X : I → A) (Y : A) :
    (X i ⟶ Y) ≃ UnaryOperation A I X Y where
  toFun f := ofHom i hi f
  invFun m := m.homAt i
  left_inv f := homAt_ofHom i hi f
  right_inv m := ext_homAt fun i' ↦ by rw [hi i', homAt_ofHom]

/-- Composition of unary operations. -/
noncomputable def comp {J : Type w} {F : J → Type w} (e : (Σ j, F j) ≃ I) {W : ∀ j, F j → A}
    {Y : J → A} {Z : A} (hW : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, UnaryOperation A (F j) (W j) (Y j)) (ψ : UnaryOperation A J Y Z) :
    UnaryOperation A I X Z :=
  ofHom (e ⟨ψ.exists_forall_eq.choose, (φ _).exists_forall_eq.choose⟩) (fun i ↦ by
      obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
      obtain rfl := ψ.exists_forall_eq.choose_spec j
      rw [← (φ _).exists_forall_eq.choose_spec a])
    (eqToHom (hW _ _).symm ≫ (φ _).hom ≫ ψ.hom)

/-- The morphism of a composite is the composite of the morphisms. -/
theorem homAt_comp {J : Type w} {F : J → Type w} (e : (Σ j, F j) ≃ I) {W : ∀ j, F j → A}
    {Y : J → A} {Z : A} (hW : ∀ j a, W j a = X (e ⟨j, a⟩))
    (φ : ∀ j, UnaryOperation A (F j) (W j) (Y j)) (ψ : UnaryOperation A J Y Z) (j : J) (a : F j) :
    (comp e hW φ ψ).homAt (e ⟨j, a⟩) = eqToHom (hW j a).symm ≫ (φ j).homAt a ≫ ψ.homAt j := by
  obtain rfl := ψ.exists_forall_eq.choose_spec j
  obtain rfl := (φ _).exists_forall_eq.choose_spec a
  rw [comp, homAt_ofHom]
  simp [homAt]

end UnaryOperation

open UnaryOperation in
/-- The colored operad of a category. -/
noncomputable def ofCategory (A : Type u) [Category.{v} A] :
    ColoredOperad A (fun (I : Type w) _ ↦ UnaryOperation A I) where
  one X := ofHom ⟨⟩ (fun _ ↦ rfl) (𝟙 X)
  comp e _ _ _ _ h φ ψ := UnaryOperation.comp e h φ ψ
  comp_one {I _ X Y} φ := ext_homAt fun i ↦
    (homAt_comp (Equiv.uniqueSigma fun _ : PUnit.{w + 1} ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ)
      _ ⟨⟩ i).trans (by
        rw [homAt_ofHom (X := fun _ ↦ Y)]
        exact (Category.id_comp _).trans (Category.comp_id _))
  one_comp {I _ X Y} φ := ext_homAt fun i ↦
    (homAt_comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) _ φ i ⟨⟩).trans (by
      change 𝟙 (X i) ≫ (ofHom (I := PUnit.{w + 1}) (X := fun _ ↦ X i) ⟨⟩ (fun _ ↦ rfl)
        (𝟙 (X i))).homAt ⟨⟩ ≫ φ.homAt i = _
      rw [homAt_ofHom (X := fun _ ↦ X i)]
      exact (Category.id_comp _).trans (Category.id_comp _))
  assoc g f h r hr W _ _ Z φ ψ χ := ext_homAt fun i ↦ by
    obtain ⟨⟨j, x⟩, rfl⟩ := g.surjective i
    obtain ⟨⟨k, a⟩, rfl⟩ := f.surjective j
    have : ∀ i (hi : i = h ⟨k, r k ⟨a, x⟩⟩) (m : UnaryOperation A _ W Z),
        m.homAt i = eqToHom (congrArg W hi) ≫ m.homAt (h ⟨k, r k ⟨a, x⟩⟩) := by
      rintro i rfl m; simp
    rw [this _ (hr k a x), homAt_comp, homAt_comp, homAt_comp, homAt_comp]
    simp

/-! ### The characterization -/

/-- `E` is the colored operad of the category `A`. There are operations only for index types with
exactly one element `i`, and then `κ` identifies the morphisms `X i ⟶ Y` with the operations. This
is compatible with identities and composition. -/
structure IsOfCategory {A : Type u} [Category.{v} A]
    {Mul : ∀ (I : Type w) [Finite I], (I → A) → A → Type v'} (E : ColoredOperad A Mul)
    (κ : ∀ {I : Type w} [Finite I] (i : I), (∀ i', i' = i) → ∀ (X : I → A) (Y : A),
      (X i ⟶ Y) ≃ Mul I X Y) : Prop where
  /-- There are only unary operations. -/
  isEmpty : ∀ (I : Type w) [Finite I] (X : I → A) (Y : A), (¬ ∃ i : I, ∀ i', i' = i) →
    IsEmpty (Mul I X Y)
  /-- The units are the identities. -/
  one : ∀ X, κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) X (𝟙 X) = E.one X
  /-- The composition is that of `A`. -/
  comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) (j : J) (hj : ∀ j', j' = j) (a : ∀ j, F j) (ha : ∀ j a', a' = a j)
    (hi : ∀ i, i = e ⟨j, a j⟩) (X : I → A) (Y : J → A) (Z : A)
    (f : ∀ j, X (e ⟨j, a j⟩) ⟶ Y j) (g : Y j ⟶ Z),
    E.comp e (fun _ _ ↦ rfl) (fun j ↦ κ (a j) (ha j) (fun a ↦ X (e ⟨j, a⟩)) (Y j) (f j))
      (κ j hj Y Z g) = κ (e ⟨j, a j⟩) hi X Z (f j ≫ g)

open UnaryOperation in
/-- `ofCategory A` is the colored operad of `A`. -/
theorem isOfCategory_ofCategory (A : Type u) [Category.{v} A] :
    IsOfCategory (ofCategory.{u, v, w} A) homEquiv where
  isEmpty _ _ _ _ h := ⟨fun m ↦ h m.exists_forall_eq⟩
  one _ := rfl
  comp e j hj a ha hi X Y Z f g := ext_homAt fun i ↦ by
    obtain rfl := hi i
    refine (homAt_comp e _ _ _ j (a j)).trans ?_
    change 𝟙 (X (e ⟨j, a j⟩)) ≫ (ofHom (X := fun a ↦ X (e ⟨j, a⟩)) (a j) (ha j) (f j)).homAt (a j) ≫
      (ofHom j hj g).homAt j = (ofHom (X := X) _ hi (f j ≫ g)).homAt _
    rw [homAt_ofHom, homAt_ofHom, homAt_ofHom, Category.id_comp]

namespace IsOfCategory

variable {A : Type u} [Category.{v} A] {Mul : ∀ (I : Type w) [Finite I], (I → A) → A → Type v'}
  {E : ColoredOperad A Mul}
  {κ : ∀ {I : Type w} [Finite I] (i : I), (∀ i', i' = i) → ∀ (X : I → A) (Y : A),
    (X i ⟶ Y) ≃ Mul I X Y}

/-- An operation of the colored operad of a category has an index type with exactly one element. -/
theorem exists_forall_eq (hE : IsOfCategory E κ) {I : Type w} [Finite I] {X : I → A} {Y : A}
    (m : Mul I X Y) : ∃ i : I, ∀ i', i' = i := by
  by_contra h
  exact (hE.isEmpty I X Y h).false m

/-- The operation of a morphism is a relabelling of the one with the standard index type. -/
theorem eq_relabel (hE : IsOfCategory E κ) {I : Type w} [Finite I] (i : I) (hi : ∀ i', i' = i)
    {X : I → A} {Y : A} (f : X i ⟶ Y) : κ i hi X Y f =
      E.relabel (pointEquiv i hi).symm (fun i' ↦ by rw [hi i'])
        (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X i) Y f) := by
  have := hE.comp ((Equiv.sigmaPUnit PUnit).trans (pointEquiv i hi)) ⟨⟩ (fun _ ↦ rfl) (fun _ ↦ ⟨⟩)
    (fun _ _ ↦ rfl) hi X (fun _ ↦ X i) Y (fun _ ↦ 𝟙 _) f
  refine (congrArg (κ i hi X Y) (Category.id_comp f)).symm.trans (this.symm.trans ?_)
  exact congrArg (fun α ↦ E.comp ((Equiv.sigmaPUnit PUnit).trans (pointEquiv i hi))
    (fun _ _ ↦ rfl) α (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X i) Y f)) (funext fun _ ↦ hE.one (X i))

/-- The functor from `A` to the underlying category of its colored operad. -/
@[simps]
def unit (hE : IsOfCategory E κ) : A ⥤ E.Underlying where
  obj X := X
  map {X Y} f := κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y f
  map_id X := hE.one X
  map_comp {X Y Z} f g := (hE.comp (Equiv.sigmaPUnit PUnit) ⟨⟩ (fun _ ↦ rfl) (fun _ ↦ ⟨⟩)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ X) (fun _ ↦ Y) Z (fun _ ↦ f) g).symm

/-- The functor from the underlying category of the colored operad of `A` to `A`. It is inverse to
`unit`. -/
@[simps]
def counit (hE : IsOfCategory E κ) : E.Underlying ⥤ A where
  obj X := X
  map {X Y} m := (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y).symm m
  map_id X := (Equiv.symm_apply_eq _).2 (hE.one X).symm
  map_comp {X Y Z} f g := (Equiv.symm_apply_eq _).2 <|
    (congrArg₂ (CategoryStruct.comp (obj := E.Underlying) (X := X) (Y := Y) (Z := Z))
      (Equiv.apply_symm_apply _ f) (Equiv.apply_symm_apply _ g)).symm.trans
      (hE.unit.map_comp _ _).symm

/-- The universal property of the colored operad of a category. A functor from `A` to the underlying
category of `P` extends uniquely to a morphism of colored operads. -/
theorem existsUnique_isHom (hE : IsOfCategory E κ) {O : Type u'}
    {Mul' : ∀ (I : Type w) [Finite I], (I → O) → O → Type*} (P : ColoredOperad O Mul')
    (G : A ⥤ P.Underlying) :
    ∃! Φ : ∀ {I : Type w} [Finite I] {X : I → A} {Y : A},
        Mul I X Y → Mul' I (fun i ↦ G.obj (X i)) (G.obj Y),
      IsHom E P G.obj Φ ∧
        ∀ {X Y : A} (f : X ⟶ Y), Φ (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y f) = G.map f := by
  let Φ : ∀ {I : Type w} [Finite I] {X : I → A} {Y : A},
        Mul I X Y → Mul' I (fun i ↦ G.obj (X i)) (G.obj Y) := fun {I _ X Y} m ↦
    P.relabel (pointEquiv (hE.exists_forall_eq m).choose (hE.exists_forall_eq m).choose_spec).symm
      (fun i ↦ by rw [← (hE.exists_forall_eq m).choose_spec i])
      (G.map ((κ (hE.exists_forall_eq m).choose (hE.exists_forall_eq m).choose_spec X Y).symm m))
  have key : ∀ {I : Type w} [Finite I] (i : I) (hi : ∀ i', i' = i) {X : I → A} {Y : A}
      (f : X i ⟶ Y), Φ (κ i hi X Y f) =
        P.relabel (pointEquiv i hi).symm (fun i' ↦ by rw [hi i']) (G.map f) := by
    intro I _ i hi X Y f
    have : ∀ i' (hi' : ∀ i'', i'' = i') (_ : i = i'), P.relabel (pointEquiv i' hi').symm
        (fun i ↦ congrArg (fun i ↦ G.obj (X i)) (hi' i))
          (G.map ((κ i' hi' X Y).symm (κ i hi X Y f))) =
        P.relabel (pointEquiv i hi).symm (fun i' ↦ by rw [hi i']) (G.map f) := by
      intro i' hi' h; subst h; rw [Equiv.symm_apply_apply]
    exact this _ _ ((hE.exists_forall_eq (κ i hi X Y f)).choose_spec i)
  have hid : ∀ {X Y : A} (f : X ⟶ Y),
      Φ (κ PUnit.unit (fun _ ↦ rfl) (fun _ ↦ X) Y f) = G.map f :=
    fun {X Y} f ↦ (key PUnit.unit (fun _ ↦ rfl) (X := fun _ ↦ X) (Y := Y) f).trans
      (P.relabel_eq_self _ (fun _ ↦ rfl) _ _)
  refine ⟨Φ, ⟨⟨fun X ↦ ?_, ?_⟩, hid⟩, ?_⟩
  · change Φ (E.one X) = _
    rw [← hE.one, hid]
    exact G.map_id X
  · intro I J _ _ G' _ e X W Y Z h φ ψ
    obtain rfl : W = fun j a ↦ X (e ⟨j, a⟩) := by ext; apply h
    obtain ⟨j, hj⟩ := hE.exists_forall_eq ψ
    choose a ha using fun j ↦ hE.exists_forall_eq (φ j)
    have hi : ∀ i, i = e ⟨j, a j⟩ := fun i ↦ by
      obtain ⟨⟨j', a'⟩, rfl⟩ := e.surjective i
      obtain rfl := hj j'
      rw [ha _ a']
    obtain ⟨g, rfl⟩ := (κ j hj Y Z).surjective ψ
    obtain ⟨f, rfl⟩ : ∃ f : ∀ j, X (e ⟨j, a j⟩) ⟶ Y j,
        φ = fun j ↦ κ (a j) (ha j) (fun a ↦ X (e ⟨j, a⟩)) (Y j) (f j) :=
      ⟨fun j ↦ (κ (a j) (ha j) (fun a ↦ X (e ⟨j, a⟩)) (Y j)).symm (φ j), by ext; simp⟩
    refine (congrArg Φ (hE.comp e j hj a ha hi X Y Z f g)).trans ((key _ _ _).trans ?_)
    refine Eq.trans ?_ (congrArg₂ (P.comp e (fun _ _ ↦ rfl)) (funext fun j ↦ (key _ _ _).symm)
      (key _ _ _).symm)
    refine (congrArg _ (G.map_comp (f j) g)).trans ?_
    exact (P.comp_relabel_unary e j hj a ha hi (fun i ↦ G.obj (X i)) (fun j ↦ G.obj (Y j))
      (G.obj Z) (fun j ↦ G.map (f j)) (G.map g)).symm
  · rintro Φ' ⟨h, h'⟩
    funext I _ X Y m
    obtain ⟨i, hi⟩ := hE.exists_forall_eq m
    obtain ⟨f, rfl⟩ := (κ i hi X Y).surjective m
    rw [key, hE.eq_relabel, h.relabel, h']

end IsOfCategory

/-! ### Colored operads with only unary operations -/

section Unary

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  (P : ColoredOperad O Mul)

/-- Morphisms of the underlying category are the operations for any one-element index type. -/
noncomputable def unaryEquiv {I : Type w} [Finite I] (i : I) (hi : ∀ i', i' = i)
    (X : I → P.Underlying) (Y : P.Underlying) : (X i ⟶ Y) ≃ Mul I X Y :=
  Equiv.ofBijective (P.relabel (X := X) (X' := fun _ ↦ X i) (pointEquiv i hi).symm
    fun i' ↦ by rw [hi i']) (P.relabel_bijective _ _)

/-- A colored operad with only unary operations is the colored operad of its underlying category. -/
theorem isOfCategory_underlying (h : ∀ (I : Type w) [Finite I] (X : I → O) (Y : O),
      (¬ ∃ i : I, ∀ i', i' = i) → IsEmpty (Mul I X Y)) :
    IsOfCategory (A := P.Underlying) (Mul := Mul) P P.unaryEquiv where
  isEmpty := h
  one X := P.relabel_eq_self (X := fun _ ↦ X) _ (fun _ ↦ rfl) (fun _ ↦ rfl) (P.one X)
  comp e j hj a ha hi X Y Z f g := P.comp_relabel_unary e j hj a ha hi X Y Z f g

end Unary

end ColoredOperad

end HigherAlgebra
