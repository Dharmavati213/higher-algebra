module

public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal structures from universal morphisms

Let `E` be a symmetric monoidal category and `J : M ⥤ E` a functor. Let `T : M × M ⥤ M` be a functor
and `e` an object of `M`. Suppose there are natural morphisms `J x ⊗ J y ⟶ J (T (x, y))` and a
morphism `𝟙_ E ⟶ J e`, and that these belong to a class of universal morphisms (`UniversalTensor`).
Universal means that two morphisms of the class from one object to `J x` and `J y` differ by a
unique isomorphism from `x` to `y`. The class is closed under composition and tensor products.

Then `M` has a symmetric monoidal structure with tensor product `T` and unit `e`
(`UniversalTensor.exists_symmetricCategory`). Its associators, unitors and braidings are the unique
morphisms that correspond to those of `E` under the universal morphisms. In general `J` is not a
monoidal functor, because the universal morphisms need not be invertible.
-/

public section

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace HigherAlgebra

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {M : Type u₂} [Category.{v₂} M]

/-- A tensor product `T` and a unit `e` on `M` that are given by universal morphisms in `E`. -/
structure UniversalTensor (J : M ⥤ E) (T : M × M ⥤ M) (e : M) where
  /-- The class of universal morphisms. -/
  univ : MorphismProperty E
  isMonoidal : univ.IsMonoidal
  univ_iso {A B : E} (f : A ≅ B) : univ f.hom
  exists_map {A : E} {x y : M} {f : A ⟶ J.obj x} {g : A ⟶ J.obj y} (hf : univ f) (hg : univ g) :
    ∃ m : x ⟶ y, f ≫ J.map m = g
  hom_ext {A : E} {x y : M} {f : A ⟶ J.obj x} (hf : univ f) {m m' : x ⟶ y}
    (h : f ≫ J.map m = f ≫ J.map m') : m = m'
  /-- The universal morphism to the tensor product. -/
  mul (x y : M) : J.obj x ⊗ J.obj y ⟶ J.obj (T.obj (x, y))
  univ_mul (x y : M) : univ (mul x y)
  mul_natural {x y x' y' : M} (f : x ⟶ x') (g : y ⟶ y') :
    mul x y ≫ J.map (T.map (Prod.mkHom f g)) = (J.map f ⊗ₘ J.map g) ≫ mul x' y'
  /-- The universal morphism to the unit. -/
  one : 𝟙_ E ⟶ J.obj e
  univ_one : univ one

/-! ### The laws of a monoidal category -/

/-- Structure maps on `M`, and universal morphisms that relate them to the structure maps of `E`. -/
private structure TensorLaws [MonoidalCategoryStruct M] (J : M ⥤ E) (univ : MorphismProperty E)
    where
  hom_ext {A : E} {x y : M} {f : A ⟶ J.obj x} (hf : univ f) {m m' : x ⟶ y}
    (h : f ≫ J.map m = f ≫ J.map m') : m = m'
  mul (x y : M) : J.obj x ⊗ J.obj y ⟶ J.obj (x ⊗ y)
  one : 𝟙_ E ⟶ J.obj (𝟙_ M)
  univ_mul (x y : M) : univ (mul x y)
  univ_one : univ one
  assoc (x y z : M) : mul x y ▷ J.obj z ≫ mul (x ⊗ y) z ≫ J.map (α_ x y z).hom =
    (α_ _ _ _).hom ≫ J.obj x ◁ mul y z ≫ mul x (y ⊗ z)
  left (x : M) : one ▷ J.obj x ≫ mul (𝟙_ M) x ≫ J.map (λ_ x).hom = (λ_ (J.obj x)).hom
  right (x : M) : J.obj x ◁ one ≫ mul x (𝟙_ M) ≫ J.map (ρ_ x).hom = (ρ_ (J.obj x)).hom
  whiskerLeft (x : M) {y y' : M} (g : y ⟶ y') :
    mul x y ≫ J.map (x ◁ g) = J.obj x ◁ J.map g ≫ mul x y'
  whiskerRight {x x' : M} (f : x ⟶ x') (y : M) :
    mul x y ≫ J.map (f ▷ y) = J.map f ▷ J.obj y ≫ mul x' y
  tensorHom_def {x x' y y' : M} (f : x ⟶ x') (g : y ⟶ y') : f ⊗ₘ g = f ▷ y ≫ x' ◁ g
  id_tensorHom_id (x y : M) : 𝟙 x ⊗ₘ 𝟙 y = 𝟙 (x ⊗ y)
  tensorHom_comp_tensorHom {x x' x'' y y' y'' : M} (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'')
    (g' : y' ⟶ y'') : (f ⊗ₘ g) ≫ (f' ⊗ₘ g') = (f ≫ f') ⊗ₘ (g ≫ g')
  whiskerLeft_id (x y : M) : x ◁ 𝟙 y = 𝟙 (x ⊗ y)
  id_whiskerRight (x y : M) : 𝟙 x ▷ y = 𝟙 (x ⊗ y)

attribute [reassoc] TensorLaws.assoc TensorLaws.left TensorLaws.right TensorLaws.whiskerLeft
  TensorLaws.whiskerRight

namespace TensorLaws

variable {J : M ⥤ E} {univ : MorphismProperty E} [univ.IsMonoidal]

/-- The product of three factors, bracketed to the left, is universal. -/
private theorem univ_mul₃ [MonoidalCategoryStruct M] (L : TensorLaws J univ) (x y z : M) :
    univ (L.mul x y ▷ J.obj z ≫ L.mul (x ⊗ y) z) :=
  univ.comp_mem _ _ (univ.whiskerRight_mem _ (L.univ_mul x y) _) (L.univ_mul _ _)

omit [univ.IsMonoidal] in
/-- The compatibility of the products with a tensor product of two morphisms. -/
@[reassoc]
private theorem tensorHom [MonoidalCategoryStruct M] (L : TensorLaws J univ) {x x' y y' : M}
    (f : x ⟶ x') (g : y ⟶ y') :
    L.mul x y ≫ J.map (f ⊗ₘ g) = (J.map f ⊗ₘ J.map g) ≫ L.mul x' y' := by
  rw [L.tensorHom_def, J.map_comp, L.whiskerRight_assoc, L.whiskerLeft,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- The structure maps satisfy the laws of a monoidal category. Each law holds because it holds in
`E` after composition with a universal morphism. -/
private theorem exists_monoidalCategory [S : MonoidalCategoryStruct M] (L : TensorLaws J univ) :
    ∃ m : MonoidalCategory M, m.toMonoidalCategoryStruct = S := by
  refine ⟨{ S with
    tensorHom_def := L.tensorHom_def
    id_tensorHom_id := L.id_tensorHom_id
    tensorHom_comp_tensorHom := L.tensorHom_comp_tensorHom
    whiskerLeft_id := L.whiskerLeft_id
    id_whiskerRight := L.id_whiskerRight
    associator_naturality := ?_
    leftUnitor_naturality := ?_
    rightUnitor_naturality := ?_
    pentagon := ?_
    triangle := ?_ }, rfl⟩
  · intro x₁ x₂ x₃ y₁ y₂ y₃ f g h
    refine L.hom_ext (L.univ_mul₃ _ _ _) ?_
    simp only [J.map_comp, Category.assoc]
    rw [L.assoc_assoc, L.tensorHom, L.tensorHom_assoc]
    have e₁ : L.mul x₁ x₂ ▷ J.obj x₃ ≫ (J.map (f ⊗ₘ g) ⊗ₘ J.map h) =
        ((J.map f ⊗ₘ J.map g) ⊗ₘ J.map h) ≫ L.mul y₁ y₂ ▷ J.obj y₃ := by
      rw [← tensorHom_id, ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, L.tensorHom, Category.id_comp, Category.comp_id]
    have e₂ : J.obj x₁ ◁ L.mul x₂ x₃ ≫ (J.map f ⊗ₘ J.map (g ⊗ₘ h)) =
        (J.map f ⊗ₘ (J.map g ⊗ₘ J.map h)) ≫ J.obj y₁ ◁ L.mul y₂ y₃ := by
      rw [← id_tensorHom, ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, L.tensorHom, Category.id_comp, Category.comp_id]
    rw [reassoc_of% e₁, L.assoc, reassoc_of% e₂, associator_naturality_assoc]
  · intro x y f
    refine L.hom_ext (univ.comp_mem _ _ (univ.whiskerRight_mem _ L.univ_one _) (L.univ_mul _ _)) ?_
    simp only [J.map_comp, Category.assoc]
    rw [L.whiskerLeft_assoc, L.left_assoc, ← whisker_exchange_assoc, L.left, leftUnitor_naturality]
  · intro x y f
    refine L.hom_ext (univ.comp_mem _ _ (univ.whiskerLeft_mem _ _ L.univ_one) (L.univ_mul _ _)) ?_
    simp only [J.map_comp, Category.assoc]
    rw [L.whiskerRight_assoc, L.right_assoc, whisker_exchange_assoc, L.right,
      rightUnitor_naturality]
  · intro w x y z
    refine L.hom_ext (univ.comp_mem _ _ (univ.whiskerRight_mem _
      (univ.whiskerRight_mem _ (L.univ_mul w x) (J.obj y)) (J.obj z)) (L.univ_mul₃ (w ⊗ x) y z)) ?_
    simp only [J.map_comp, Category.assoc]
    rw [L.whiskerRight_assoc, L.assoc_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, L.assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc, L.assoc_assoc,
      L.whiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, L.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, L.assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, pentagon_assoc,
      associator_naturality_right_assoc]
  · intro x y
    refine L.hom_ext (univ.comp_mem _ _ (univ.whiskerRight_mem _
      (univ.whiskerLeft_mem (J.obj x) _ L.univ_one) (J.obj y)) (L.univ_mul₃ x _ y)) ?_
    simp only [J.map_comp, Category.assoc]
    rw [L.assoc_assoc, L.whiskerLeft, L.whiskerRight, associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, L.right,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Category.assoc, L.left, triangle_assoc]

/-- Isomorphisms that correspond to the braidings of `E` are the braidings of a symmetric monoidal
category. -/
private theorem exists_symmetricCategory [SymmetricCategory E] [MonoidalCategory M]
    (L : TensorLaws J univ) (b : ∀ x y : M, x ⊗ y ≅ y ⊗ x)
    (hb : ∀ x y, L.mul x y ≫ J.map (b x y).hom = (β_ (J.obj x) (J.obj y)).hom ≫ L.mul y x) :
    ∃ _ : SymmetricCategory M, ∀ x y : M, (β_ x y).hom = (b x y).hom := by
  have hb' (x y : M) {Z : E} (h : J.obj (y ⊗ x) ⟶ Z) : L.mul x y ≫ J.map (b x y).hom ≫ h =
      (β_ (J.obj x) (J.obj y)).hom ≫ L.mul y x ≫ h := by
    rw [← Category.assoc, hb, Category.assoc]
  have symm (x y : M) : (b x y).hom ≫ (b y x).hom = 𝟙 _ := by
    refine L.hom_ext (L.univ_mul x y) ?_
    rw [J.map_comp, hb', hb, SymmetricCategory.symmetry_assoc, J.map_id, Category.comp_id]
  have hex (x y z : M) : (α_ x y z).hom ≫ (b x (y ⊗ z)).hom ≫ (α_ y z x).hom =
      (b x y).hom ▷ z ≫ (α_ y x z).hom ≫ y ◁ (b x z).hom := by
    refine L.hom_ext (L.univ_mul₃ x y z) ?_
    simp only [J.map_comp, Category.assoc]
    rw [L.assoc_assoc, hb', BraidedCategory.braiding_naturality_right_assoc, L.assoc,
      L.whiskerRight_assoc, ← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc, L.assoc_assoc,
      L.whiskerLeft, ← MonoidalCategory.whiskerLeft_comp_assoc, hb,
      MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.hexagon_forward_assoc]
  exact ⟨{
    braiding := b
    braiding_naturality_right := fun x {y z} f ↦ by
      refine L.hom_ext (L.univ_mul x y) ?_
      rw [J.map_comp, J.map_comp, L.whiskerLeft_assoc, hb, hb', L.whiskerRight,
        BraidedCategory.braiding_naturality_right_assoc]
    braiding_naturality_left := fun {x y} f z ↦ by
      refine L.hom_ext (L.univ_mul x z) ?_
      rw [J.map_comp, J.map_comp, L.whiskerRight_assoc, hb, hb', L.whiskerLeft,
        BraidedCategory.braiding_naturality_left_assoc]
    hexagon_forward := hex
    hexagon_reverse := fun x y z ↦ by
      have inv (x y : M) : (b x y).inv = (b y x).hom := by
        rw [← Category.comp_id (b x y).inv, Iso.inv_comp_eq, symm]
      have h : α_ z x y ≪≫ b z (x ⊗ y) ≪≫ α_ x y z =
          whiskerRightIso (b z x) y ≪≫ α_ x z y ≪≫ whiskerLeftIso x (b z y) := Iso.ext (hex z x y)
      simpa [inv] using congrArg Iso.inv h
    symmetry := symm }, fun _ _ ↦ rfl⟩

/-- The compatibility of a symmetric monoidal structure on `M` with morphisms `one` and `mul`. -/
private def IsCompatible [SymmetricCategory E] (J : M ⥤ E) {o : M} (one : 𝟙_ E ⟶ J.obj o)
    {t : M → M → M} (mul : ∀ x y, J.obj x ⊗ J.obj y ⟶ J.obj (t x y)) (_ : MonoidalCategory M)
    (_ : SymmetricCategory M) : Prop :=
  ∃ (n : 𝟙_ E ⟶ J.obj (𝟙_ M)) (v : ∀ x y : M, J.obj x ⊗ J.obj y ⟶ J.obj (x ⊗ y)),
    n ≍ one ∧ (∀ x y, v x y ≍ mul x y) ∧
    (∀ x y, v x y ≫ J.map (β_ x y).hom = (β_ (J.obj x) (J.obj y)).hom ≫ v y x) ∧
    (∀ x, n ▷ J.obj x ≫ v (𝟙_ M) x ≫ J.map (λ_ x).hom = (λ_ (J.obj x)).hom) ∧
    (∀ x, J.obj x ◁ n ≫ v x (𝟙_ M) ≫ J.map (ρ_ x).hom = (ρ_ (J.obj x)).hom) ∧
    ∀ x y z, v x y ▷ J.obj z ≫ v (x ⊗ y) z ≫ J.map (α_ x y z).hom =
      (α_ _ _ _).hom ≫ J.obj x ◁ v y z ≫ v x (y ⊗ z)

/-- The symmetric monoidal structure given by structure maps with a tensor product functor `T`. -/
private theorem exists_isCompatible [SymmetricCategory E] [S : MonoidalCategoryStruct M]
    (L : TensorLaws J univ) (b : ∀ x y : M, x ⊗ y ≅ y ⊗ x)
    (hb : ∀ x y, L.mul x y ≫ J.map (b x y).hom = (β_ (J.obj x) (J.obj y)).hom ≫ L.mul y x)
    {T : M × M ⥤ M} (hT : ∀ p : M × M, p.1 ⊗ p.2 = T.obj p)
    (hT' : ∀ (p q : M × M) (f : p ⟶ q), (f.1 ⊗ₘ f.2) ≍ T.map f) {e : M} (he : 𝟙_ M = e) :
    ∃ (m : MonoidalCategory M) (sym : @SymmetricCategory M _ m),
      @tensorUnit M _ m.toMonoidalCategoryStruct = e ∧ @tensor M _ m = T ∧
        IsCompatible J L.one L.mul m sym := by
  obtain ⟨m, rfl⟩ := exists_monoidalCategory L
  obtain ⟨s, hs⟩ := exists_symmetricCategory L b hb
  exact ⟨m, s, he, CategoryTheory.Functor.hext hT hT', L.one, L.mul, HEq.rfl, fun _ _ ↦ HEq.rfl,
    fun x y ↦ by rw [hs]; exact hb x y, L.left, L.right, L.assoc⟩

end TensorLaws

/-! ### The structure given by universal morphisms -/

namespace UniversalTensor

variable {J : M ⥤ E} {T : M × M ⥤ M} {e : M} (R : UniversalTensor J T e)

include R

/-- Two universal morphisms with isomorphic sources have isomorphic targets. -/
private theorem exists_iso {A B : E} {x y : M} (c : A ≅ B) {f : A ⟶ J.obj x} {g : B ⟶ J.obj y}
    (hf : R.univ f) (hg : R.univ g) : ∃ i : x ≅ y, f ≫ J.map i.hom = c.hom ≫ g := by
  have := R.isMonoidal
  obtain ⟨a, ha⟩ := R.exists_map hf (R.univ.comp_mem _ _ (R.univ_iso c) hg)
  obtain ⟨b, hb⟩ := R.exists_map hg (R.univ.comp_mem _ _ (R.univ_iso c.symm) hf)
  refine ⟨⟨a, b, R.hom_ext hf ?_, R.hom_ext hg ?_⟩, ha⟩
  · rw [J.map_comp, ← Category.assoc, ha, Category.assoc, hb, Iso.symm_hom, c.hom_inv_id_assoc,
      J.map_id, Category.comp_id]
  · rw [J.map_comp, ← Category.assoc, hb, Category.assoc, ha, Iso.symm_hom, c.inv_hom_id_assoc,
      J.map_id, Category.comp_id]

/-- The associativity isomorphism. -/
private theorem exists_associator (x y z : M) :
    ∃ i : T.obj (T.obj (x, y), z) ≅ T.obj (x, T.obj (y, z)),
      (R.mul x y ▷ J.obj z ≫ R.mul _ z) ≫ J.map i.hom =
        (α_ _ _ _).hom ≫ J.obj x ◁ R.mul y z ≫ R.mul x _ :=
  have := R.isMonoidal
  R.exists_iso (α_ _ _ _)
    (R.univ.comp_mem _ _ (R.univ.whiskerRight_mem _ (R.univ_mul x y) _) (R.univ_mul _ _))
    (R.univ.comp_mem _ _ (R.univ.whiskerLeft_mem _ _ (R.univ_mul y z)) (R.univ_mul _ _))

/-- The left unit isomorphism. -/
private theorem exists_leftUnitor (x : M) : ∃ i : T.obj (e, x) ≅ x,
    (R.one ▷ J.obj x ≫ R.mul e x) ≫ J.map i.hom = (λ_ (J.obj x)).hom ≫ 𝟙 _ :=
  have := R.isMonoidal
  R.exists_iso (λ_ _)
    (R.univ.comp_mem _ _ (R.univ.whiskerRight_mem _ R.univ_one _) (R.univ_mul _ _))
    (R.univ.id_mem _)

/-- The right unit isomorphism. -/
private theorem exists_rightUnitor (x : M) : ∃ i : T.obj (x, e) ≅ x,
    (J.obj x ◁ R.one ≫ R.mul x e) ≫ J.map i.hom = (ρ_ (J.obj x)).hom ≫ 𝟙 _ :=
  have := R.isMonoidal
  R.exists_iso (ρ_ _)
    (R.univ.comp_mem _ _ (R.univ.whiskerLeft_mem _ _ R.univ_one) (R.univ_mul _ _))
    (R.univ.id_mem _)

/-- The structure maps of the monoidal category. -/
private noncomputable abbrev monoidalCategoryStruct : MonoidalCategoryStruct M where
  tensorObj x y := T.obj (x, y)
  tensorUnit := e
  tensorHom f g := T.map (Prod.mkHom f g)
  whiskerLeft x _ _ g := T.map (Prod.mkHom (𝟙 x) g)
  whiskerRight f y := T.map (Prod.mkHom f (𝟙 y))
  associator x y z := (R.exists_associator x y z).choose
  leftUnitor x := (R.exists_leftUnitor x).choose
  rightUnitor x := (R.exists_rightUnitor x).choose

/-- The tensor product and the unit given by universal morphisms satisfy the laws of a monoidal
category. -/
private noncomputable def tensorLaws :
    letI := R.monoidalCategoryStruct
    TensorLaws J R.univ :=
  letI := R.monoidalCategoryStruct
  { hom_ext := R.hom_ext
    mul := R.mul
    one := R.one
    univ_mul := R.univ_mul
    univ_one := R.univ_one
    assoc := fun x y z ↦ (Category.assoc _ _ _).symm.trans (R.exists_associator x y z).choose_spec
    left := fun x ↦ (Category.assoc _ _ _).symm.trans
      ((R.exists_leftUnitor x).choose_spec.trans (Category.comp_id _))
    right := fun x ↦ (Category.assoc _ _ _).symm.trans
      ((R.exists_rightUnitor x).choose_spec.trans (Category.comp_id _))
    whiskerLeft := fun x {y y'} g ↦ (R.mul_natural (𝟙 x) g).trans (by
      rw [J.map_id, id_tensorHom])
    whiskerRight := fun {x x'} f y ↦ (R.mul_natural f (𝟙 y)).trans (by
      rw [J.map_id, tensorHom_id])
    tensorHom_def := fun {x x' y y'} f g ↦ by
      refine Eq.trans ?_ (T.map_comp (Prod.mkHom f (𝟙 y)) (Prod.mkHom (𝟙 x') g))
      exact congrArg T.map (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)
    id_tensorHom_id := fun x y ↦ T.map_id (x, y)
    tensorHom_comp_tensorHom := fun f g f' g' ↦
      (T.map_comp (Prod.mkHom f g) (Prod.mkHom f' g')).symm
    whiskerLeft_id := fun x y ↦ T.map_id (x, y)
    id_whiskerRight := fun x y ↦ T.map_id (x, y) }

/-- A tensor product `T` and a unit `e` on `M` that are given by universal morphisms in a symmetric
monoidal category `E` are part of a symmetric monoidal structure on `M`. Its structure isomorphisms
correspond to those of `E` under the universal morphisms. These are written as `n` and `v` in the
statement, with the tensor product and the unit of the new structure in their types. -/
theorem exists_symmetricCategory [SymmetricCategory E] :
    ∃ (_ : MonoidalCategory M) (_ : SymmetricCategory M), 𝟙_ M = e ∧ tensor M = T ∧
      ∃ (n : 𝟙_ E ⟶ J.obj (𝟙_ M)) (v : ∀ x y : M, J.obj x ⊗ J.obj y ⟶ J.obj (x ⊗ y)),
        n ≍ R.one ∧ (∀ x y, v x y ≍ R.mul x y) ∧
        (∀ x y, v x y ≫ J.map (β_ x y).hom = (β_ (J.obj x) (J.obj y)).hom ≫ v y x) ∧
        (∀ x, n ▷ J.obj x ≫ v (𝟙_ M) x ≫ J.map (λ_ x).hom = (λ_ (J.obj x)).hom) ∧
        (∀ x, J.obj x ◁ n ≫ v x (𝟙_ M) ≫ J.map (ρ_ x).hom = (ρ_ (J.obj x)).hom) ∧
        ∀ x y z, v x y ▷ J.obj z ≫ v (x ⊗ y) z ≫ J.map (α_ x y z).hom =
          (α_ _ _ _).hom ≫ J.obj x ◁ v y z ≫ v x (y ⊗ z) := by
  have := R.isMonoidal
  choose b hb using fun x y ↦ R.exists_iso (β_ _ _) (R.univ_mul x y) (R.univ_mul y x)
  let _ := R.monoidalCategoryStruct
  exact R.tensorLaws.exists_isCompatible b hb (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl) rfl

end UniversalTensor

end HigherAlgebra
