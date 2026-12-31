module

public import HigherAlgebra.Localization.FiberwiseEquivalences
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter7.GerbeCohomologyClassification

/-!
# Elements of presheaves and of simplicial presheaves

Let `F` be a presheaf of sets on a small category `C`. The objects of the category
`PresheafElement F` are the pairs of an object `X` of `C` and an element of `F` at `X`. A morphism
is a morphism of `C` such that the restriction of the second element is the first one. The nerve of
the projection to `C` is a right fibration. A chain in `PresheafElement F` is the same as a chain in
`C` with an element at its last object.

A simplicial presheaf `F` gives the simplicial object `elementsOver F` in the category of right
fibrations over the nerve of `C`.
-/

@[expose] public section

open CategoryTheory Limits Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra

variable {C : Type u} [SmallCategory C]

/-- An object of `C` with an element of the presheaf `F` at this object. -/
@[ext]
structure PresheafElement (F : Cᵒᵖ ⥤ Type u) where
  /-- The object of `C`. -/
  obj : C
  /-- The element at the object. -/
  val : F.obj (op obj)

namespace PresheafElement

variable {F G H : Cᵒᵖ ⥤ Type u}

/-- A morphism of elements is a morphism of `C` that is compatible with the elements. -/
@[ext]
structure Hom (x y : PresheafElement F) where
  /-- The morphism of `C`. -/
  hom : x.obj ⟶ y.obj
  /-- The first element is the restriction of the second one. -/
  map_val : F.map hom.op y.val = x.val

instance : SmallCategory (PresheafElement F) where
  Hom := Hom
  id x := ⟨𝟙 _, by rw [op_id, F.map_id]; rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [op_comp, F.map_comp, CategoryTheory.comp_apply, g.map_val, f.map_val]⟩

/-- Morphisms are equal if they are equal in `C`. -/
theorem hom_ext {x y : PresheafElement F} {f g : x ⟶ y} (h : f.hom = g.hom) : f = g := Hom.ext h

variable (F) in
/-- The projection to `C`. -/
def π : PresheafElement F ⥤ C where
  obj x := x.obj
  map f := f.hom

/-- A map of presheaves gives a functor between the categories of elements. -/
def map (α : F ⟶ G) : PresheafElement F ⥤ PresheafElement G where
  obj x := ⟨x.obj, α.app _ x.val⟩
  map {x y} f := ⟨f.hom, by
    rw [← f.map_val]
    exact (ConcreteCategory.congr_hom (α.naturality f.hom.op) y.val).symm⟩

/-- The nerve of the projection is a right fibration. -/
theorem rightFibrations_nerveMap_π (F : Cᵒᵖ ⥤ Type u) : rightFibrations (nerveMap (π F)) := by
  rw [← isRightFibration_iff_rightFibrations, ←
    GerbeCohomologyClassification.fiberedInGroupoids_iff_isRightFibration_nerveMap]
  constructor
  · intro x y f
    let x' : PresheafElement F := ⟨y.unop, F.map f.unop.op x.unop.val⟩
    let g : x' ⟶ x.unop := ⟨f.unop, rfl⟩
    exact ⟨op x', g.op, rfl, Category.comp_id f⟩
  · intro x y f z
    constructor
    · intro g h e
      exact Quiver.Hom.unop_inj (hom_ext (congrArg (fun p => p.val.2.unop) e))
    · rintro ⟨⟨g, k⟩, hk⟩
      have hk' : k.unop ≫ f.unop.hom = g.unop.hom := congrArg Quiver.Hom.unop hk
      let l : z.unop ⟶ y.unop := ⟨k.unop, by
        rw [← f.unop.map_val, ← CategoryTheory.comp_apply, ← F.map_comp]
        exact (congrArg (fun k => F.map k.op x.unop.val) hk').trans g.unop.map_val⟩
      exact ⟨l.op, Subtype.ext (Prod.ext (Quiver.Hom.unop_inj (hom_ext hk')) rfl)⟩

/-- The element at a vertex of a chain is the restriction of the element at the last vertex. -/
theorem val_eq {n : ℕ} (c : ComposableArrows (PresheafElement F) n) (i : Fin (n + 1)) :
    (c.obj i).val = F.map (c.map (homOfLE (Fin.le_last i))).hom.op (c.obj (Fin.last n)).val :=
  (c.map (homOfLE (Fin.le_last i))).map_val.symm

/-- The chain of elements that belongs to a chain in `C` and an element at its last object. -/
def chain {n : ℕ} (τ : ComposableArrows C n) (x : F.obj (op (τ.obj (Fin.last n)))) :
    ComposableArrows (PresheafElement F) n where
  obj i := ⟨τ.obj i, F.map (τ.map (homOfLE (Fin.le_last i))).op x⟩
  map {i j} f := ⟨τ.map f, by
    rw [← CategoryTheory.comp_apply, ← F.map_comp, ← op_comp, ← τ.map_comp]; rfl⟩
  map_id i := hom_ext (τ.map_id i)
  map_comp f g := hom_ext (τ.map_comp f g)

/-- The element at the last object of `chain τ x`. -/
theorem chain_last {n : ℕ} (τ : ComposableArrows C n) (x : F.obj (op (τ.obj (Fin.last n)))) :
    ((chain τ x).obj (Fin.last n)).val = x := by
  change F.map (τ.map (𝟙 _)).op x = x
  rw [τ.map_id, op_id, F.map_id]
  rfl

/-- Every chain of elements comes from its image in `C` and its last element. -/
theorem chain_eq {n : ℕ} (c : ComposableArrows (PresheafElement F) n) :
    chain (c ⋙ π F) (c.obj (Fin.last n)).val = c := by
  have ho (i : Fin (n + 1)) : (chain (c ⋙ π F) (c.obj (Fin.last n)).val).obj i = c.obj i :=
    PresheafElement.ext rfl (heq_of_eq (val_eq c i).symm)
  have key {x x' y y' : PresheafElement F} (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y')
      (h : HEq f.hom g.hom) : HEq f g := by
    subst hx hy; exact heq_of_eq (hom_ext (eq_of_heq h))
  exact Functor.hext ho fun i j f => key (ho i) (ho j) _ _ HEq.rfl

/-- The inclusion of an element in the nerve of the category of elements, over the nerve of `C`. -/
def vertexOver (t : PresheafElement F) :
    Over.mk (SSet.const (nerveEquiv.symm t.obj) : (Δ[0] : SSet.{u}) ⟶ nerve C) ⟶
      Over.mk (nerveMap (π F)) :=
  Over.homMk (SSet.const (nerveEquiv.symm t)) (SSet.const_comp _ _)

open HigherAlgebra.Localization in
/-- The inclusion of a terminal object of the category of elements is an equivalence after inverting
any set of morphisms of `C`. -/
theorem isEquivalenceAfterInverting_vertexOver {t : PresheafElement F} (ht : IsTerminal t)
    (W : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)) : IsEquivalenceAfterInverting W (vertexOver t) :=
  isEquivalenceAfterInverting_of_rightAnodyneExtensions _
    (ElementaryToposCartesianClosed.isFinal_nerve_of_isTerminal ht).rightAnodyneExtensions_point

end PresheafElement

/-- The simplicial object in simplicial sets over the nerve of `C` that belongs to a simplicial
presheaf. -/
def elementsOver (F : Cᵒᵖ ⥤ SSet.{u}) : SimplexCategoryᵒᵖ ⥤ Over (nerve C) where
  obj q := Over.mk (nerveMap (PresheafElement.π (F ⋙ (evaluation _ _).obj q)))
  map {p q} α := Over.homMk
    (nerveMap (PresheafElement.map (Functor.whiskerLeft F ((evaluation _ _).map α)))) rfl
  map_id q := by
    ext1
    exact congrArg (fun α => nerveMap (PresheafElement.map α))
      ((congrArg (Functor.whiskerLeft F) ((evaluation _ _).map_id q)).trans
        (Functor.whiskerLeft_id' _))
  map_comp f g := by
    ext1
    exact congrArg (fun α => nerveMap (PresheafElement.map α))
      ((congrArg (Functor.whiskerLeft F) ((evaluation _ _).map_comp f g)).trans
        (Functor.whiskerLeft_comp _ _ _))

/-- The values of `elementsOver F` are right fibrations. -/
theorem rightFibrations_elementsOver_hom (F : Cᵒᵖ ⥤ SSet.{u}) (q : SimplexCategoryᵒᵖ) :
    rightFibrations ((elementsOver F).obj q).hom :=
  PresheafElement.rightFibrations_nerveMap_π _

end HigherAlgebra
