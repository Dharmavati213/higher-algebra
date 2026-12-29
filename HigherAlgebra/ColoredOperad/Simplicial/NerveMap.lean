module

public import HigherAlgebra.ColoredOperad.Simplicial.Nerve
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Functoriality of the operadic nerve

A morphism of simplicial colored operads is a map of colors with simplicial maps of operations that
preserve units and composition. It gives a simplicial functor `Hom.operatorsMap` between the
categories of operators, which does not change the underlying maps of finite pointed sets. So its
nerve `Hom.nerveMap` is a map of operadic nerves over the nerve of finite pointed sets. These
constructions preserve identities and composites.
-/

@[expose] public section

open CategoryTheory HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v

namespace HigherAlgebra

namespace SimplicialColoredOperad

variable {O O' O'' : Type u} {Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v}}
  {Mul' : ∀ (I : Type (max u v)) [Finite I], (I → O') → O' → SSet.{v}}
  {Mul'' : ∀ (I : Type (max u v)) [Finite I], (I → O'') → O'' → SSet.{v}}

/-- A morphism of simplicial colored operads. -/
structure Hom (S : SimplicialColoredOperad O Mul) (S' : SimplicialColoredOperad O' Mul') where
  /-- The map of colors. -/
  color : O → O'
  /-- The simplicial maps of operations. -/
  map (I : Type (max u v)) [Finite I] (X : I → O) (Y : O) :
    Mul I X Y ⟶ Mul' I (fun i ↦ color (X i)) (color Y)
  /-- Units go to units. -/
  map_one (X : O) : (map _ _ _).app _ (S.one X) = S'.one (color X)
  /-- Composites go to composites. -/
  map_comp {n : SimplexCategoryᵒᵖ} {I J : Type (max u v)} [Finite I] [Finite J]
    {F : J → Type (max u v)} [∀ j, Finite (F j)] (e : (Σ j, F j) ≃ I) {X : I → O}
    {W : ∀ j, F j → O} {Y : J → O} {Z : O} (h : ∀ j x, W j x = X (e ⟨j, x⟩))
    (φ : ∀ j, (Mul (F j) (W j) (Y j)).obj n) (ψ : (Mul J Y Z).obj n) :
    (map _ _ _).app n (S.comp e h φ ψ) = S'.comp e (fun j x ↦ congrArg color (h j x))
      (fun j ↦ (map _ _ _).app n (φ j)) ((map _ _ _).app n ψ)

namespace Hom

variable {S : SimplicialColoredOperad O Mul} {S' : SimplicialColoredOperad O' Mul'}
  {S'' : SimplicialColoredOperad O'' Mul''}

variable (S) in
/-- The identity morphism. -/
@[simps]
def id : Hom S S where
  color X := X
  map _ _ _ _ := 𝟙 _
  map_one _ := rfl
  map_comp := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl

/-- The composite of two morphisms. -/
@[simps]
def comp (F : Hom S S') (G : Hom S' S'') : Hom S S'' where
  color X := G.color (F.color X)
  map _ _ _ _ := F.map _ _ _ ≫ G.map _ _ _
  map_one X := (congrArg ((G.map _ _ _).app _) (F.map_one X)).trans (G.map_one _)
  map_comp := @fun _ _ _ _ _ _ _ e _ _ _ _ h φ ψ ↦
    (congrArg ((G.map _ _ _).app _) (F.map_comp e h φ ψ)).trans (G.map_comp e _ _ _)

/-- A morphism preserves the units in each degree. -/
theorem map_degree_one (F : Hom S S') (n : SimplexCategoryᵒᵖ) (X : O) :
    (F.map _ _ _).app n ((S.degree n).one X) = (S'.degree n).one (F.color X) :=
  (NatTrans.naturality_apply (F.map _ _ _) _ _).trans (congrArg _ (F.map_one X))

private theorem mk_eq {A B : S.Operators} {n : SimplexCategoryᵒᵖ} (α : A.1 ⟶ B.1)
    {φ ψ : ∀ j, (Mul (FinitePointed.Fiber α j) (fun i ↦ A.2 i.1) (B.2 j)).obj n}
    (h : ∀ j, φ j = ψ j) : (⟨α, φ⟩ : (Operators.Map A B).obj n) = ⟨α, ψ⟩ :=
  Sigma.ext rfl (heq_of_eq (funext h))

/-- The map on objects of the categories of operators. It applies the morphism to each color. -/
abbrev operatorsMapObj (F : Hom S S') (A : S.Operators) : S'.Operators :=
  ⟨A.1, fun i ↦ F.color (A.2 i)⟩

/-- The map on mapping simplicial sets of the categories of operators. -/
def operatorsMapHom (F : Hom S S') (A B : S.Operators) :
    Operators.Map A B ⟶ Operators.Map (F.operatorsMapObj A) (F.operatorsMapObj B) where
  app n := ↾fun s ↦ ⟨s.1, fun j ↦ (F.map _ _ _).app n (s.2 j)⟩
  naturality _ _ s := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact mk_eq (A := F.operatorsMapObj A) (B := F.operatorsMapObj B) x.1 fun j ↦
      NatTrans.naturality_apply (F.map _ _ _) s (x.2 j)

/-- The simplicial functor between the categories of operators. -/
noncomputable def operatorsMap (F : Hom S S') : S.operators ⟶ S'.operators where
  obj := F.operatorsMapObj
  map := F.operatorsMapHom
  map_id A := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine (congrArg ((F.operatorsMapHom A A).app n) (Operators.id_app A n x)).trans
      (Eq.trans ?_ (Operators.id_app (F.operatorsMapObj A) n x).symm)
    refine mk_eq (A := F.operatorsMapObj A) (B := F.operatorsMapObj A) (𝟙 A.1) fun j ↦
      (F.map_comp _ _ _ _).trans ?_
    exact congrArg₂ (S'.comp _ _) (funext fun _ ↦ F.map_degree_one n (A.2 j))
      (F.map_degree_one n (A.2 j))
  map_comp A B D := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact mk_eq (A := F.operatorsMapObj A) (B := F.operatorsMapObj D) (x.1.1 ≫ x.2.1) fun j ↦
      F.map_comp (FinitePointed.sigmaFiberComp x.1.1 x.2.1 j) (X := fun i ↦ A.2 i.1)
        (fun _ _ ↦ rfl) (fun i ↦ x.1.2 i.1) (x.2.2 j)

variable (S) in
/-- The identity morphism gives the identity functor. -/
theorem operatorsMap_id : (Hom.id S).operatorsMap = 𝟙 S.operators := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans ?_
  rfl

/-- A composite of morphisms gives the composite of the functors. -/
theorem operatorsMap_comp (F : Hom S S') (G : Hom S' S'') :
    (F.comp G).operatorsMap = F.operatorsMap ≫ G.operatorsMap := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans ?_
  rfl

/-- The map of operadic nerves over the nerve of finite pointed sets. -/
noncomputable def nerveMap (F : Hom S S') :
    Over.mk S.operadicNerveProjection ⟶ Over.mk S'.operadicNerveProjection :=
  Over.homMk (simplicialNerveFunctor.map F.operatorsMap) (by
    refine nerve_hom_ext_of_edges fun s ↦ ?_
    exact (S'.operadicNerveProjection_app_one _).trans (S.operadicNerveProjection_app_one s).symm)

variable (S) in
/-- The identity morphism gives the identity of the operadic nerve. -/
theorem nerveMap_id : (Hom.id S).nerveMap = 𝟙 _ :=
  Over.OverMorphism.ext ((congrArg simplicialNerveFunctor.map (operatorsMap_id S)).trans
    (simplicialNerveFunctor.map_id _))

/-- A composite of morphisms gives the composite of the maps of operadic nerves. -/
theorem nerveMap_comp (F : Hom S S') (G : Hom S' S'') :
    (F.comp G).nerveMap = F.nerveMap ≫ G.nerveMap :=
  Over.OverMorphism.ext ((congrArg simplicialNerveFunctor.map (operatorsMap_comp F G)).trans
    (simplicialNerveFunctor.map_comp _ _))

end Hom

end SimplicialColoredOperad

end HigherAlgebra
