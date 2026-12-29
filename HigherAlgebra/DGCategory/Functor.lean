module

public import HigherAlgebra.DGCategory.HomotopyCategory
public import HigherAlgebra.DGCategory.Pairing

/-!
# Differential graded functors

A functor `F` between differential graded categories `D` and `E` consists of a function on objects
and chain maps from `D.Map X Y` to `E.Map (F.obj X) (F.obj Y)` that preserve identities and
composites. We define the identity functor and the composite of two functors, and show that a
functor induces a functor of the homotopy categories. This functor sends the class of a cycle `f` of
degree `0` to the class of its image.
-/

@[expose] public section

open CategoryTheory

universe w₁ w₂ w₃ w₄ v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k] {C₁ : Type w₁} {C₂ : Type w₂} {C₃ : Type w₃} {C₄ : Type w₄}

/-- A differential graded functor. -/
structure DGFunctor (D : DGCategory.{w₁, v} k C₁) (E : DGCategory.{w₂, v} k C₂) where
  /-- The function on objects. -/
  obj : C₁ → C₂
  /-- The chain maps of the complexes of morphisms. -/
  map : ∀ X Y : C₁, D.Map X Y ⟶ E.Map (obj X) (obj Y)
  /-- Identities are preserved. -/
  map_one : ∀ X : C₁, (map X X).f 0 (D.one X) = E.one (obj X)
  /-- Composites are preserved. -/
  map_comp : ∀ {X Y Z : C₁} {p q n : ℤ} (h : p + q = n) (g : (D.Map Y Z).X p)
    (f : (D.Map X Y).X q),
    (map X Z).f n (D.comp h g f) = E.comp h ((map Y Z).f p g) ((map X Y).f q f)

namespace DGFunctor

variable {D₁ : DGCategory.{w₁, v} k C₁} {D₂ : DGCategory.{w₂, v} k C₂}
  {D₃ : DGCategory.{w₃, v} k C₃} {D₄ : DGCategory.{w₄, v} k C₄}

/-- The identity functor. -/
def id (D : DGCategory.{w₁, v} k C₁) : DGFunctor D D where
  obj X := X
  map _ _ := 𝟙 _
  map_one _ := rfl
  map_comp _ _ _ := rfl

/-- The composite of two functors. The functor `F` is applied first. -/
def comp (F : DGFunctor D₁ D₂) (G : DGFunctor D₂ D₃) : DGFunctor D₁ D₃ where
  obj X := G.obj (F.obj X)
  map X Y := F.map X Y ≫ G.map (F.obj X) (F.obj Y)
  map_one X := (congrArg ((G.map _ _).f 0) (F.map_one X)).trans (G.map_one _)
  map_comp h g f := (congrArg ((G.map _ _).f _) (F.map_comp h g f)).trans (G.map_comp h _ _)

private theorem eq_of_map_eq {obj : C₁ → C₂} {m m' : ∀ X Y, D₁.Map X Y ⟶ D₂.Map (obj X) (obj Y)}
    (h : m = m') (h1 h2 h1' h2') : (⟨obj, m, h1, h2⟩ : DGFunctor D₁ D₂) = ⟨obj, m', h1', h2'⟩ := by
  subst h; rfl

/-- The identity functor is a left unit. -/
theorem id_comp (F : DGFunctor D₁ D₂) : (id D₁).comp F = F :=
  eq_of_map_eq (funext₂ fun _ _ => Category.id_comp _) _ _ _ _

/-- The identity functor is a right unit. -/
theorem comp_id (F : DGFunctor D₁ D₂) : F.comp (id D₂) = F :=
  eq_of_map_eq (funext₂ fun _ _ => Category.comp_id _) _ _ _ _

/-- The composition of functors is associative. -/
theorem comp_assoc (F : DGFunctor D₁ D₂) (G : DGFunctor D₂ D₃) (H : DGFunctor D₃ D₄) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  eq_of_map_eq (funext₂ fun _ _ => Category.assoc _ _ _) _ _ _ _

variable (F : DGFunctor D₁ D₂)

/-- The map on cycles of degree `0`. -/
def mapCycles (X Y : C₁) : D₁.zeroCycles X Y →ₗ[k] D₂.zeroCycles (F.obj X) (F.obj Y) :=
  ((F.map X Y).f 0).hom.restrict fun f hf =>
    (ComplexPairing.d_hom_apply (F.map X Y) 0 (-1) f).trans
      ((congrArg ((F.map X Y).f (-1)) hf).trans (map_zero _))

/-- The map on cycles modulo boundaries. -/
def mapHomotopyHom (X Y : C₁) :
    D₁.HomotopyHom X Y →ₗ[k] D₂.HomotopyHom (F.obj X) (F.obj Y) :=
  Submodule.mapQ _ _ (F.mapCycles X Y) fun _ ⟨z, hz⟩ =>
    ⟨(F.map X Y).f 1 z, (ComplexPairing.d_hom_apply (F.map X Y) 1 0 z).trans
      (congrArg ((F.map X Y).f 0) hz)⟩

/-- The functor of homotopy categories that is induced by a differential graded functor. -/
def mapHomotopyCategory :
    @Functor C₁ D₁.homotopyCategory C₂ D₂.homotopyCategory :=
  letI := D₁.homotopyCategory
  letI := D₂.homotopyCategory
  { obj := F.obj
    map := fun {X Y} f => F.mapHomotopyHom X Y f
    map_id := fun X => congrArg Submodule.Quotient.mk (Subtype.ext (F.map_one X))
    map_comp := fun {X Y Z} f g => by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ g
      exact congrArg Submodule.Quotient.mk (Subtype.ext (F.map_comp (add_zero 0) g.1 f.1)) }

/-- The functor of homotopy categories sends the class of a cycle to the class of its image. -/
theorem mapHomotopyCategory_map_mk {X Y : C₁} (f : D₁.zeroCycles X Y) :
    @CategoryTheory.Functor.map _ D₁.homotopyCategory _ D₂.homotopyCategory
        F.mapHomotopyCategory X Y (Submodule.Quotient.mk f) =
      (Submodule.Quotient.mk (F.mapCycles X Y f) : D₂.HomotopyHom (F.obj X) (F.obj Y)) :=
  rfl

end DGFunctor

end HigherAlgebra
