module

public import HigherAlgebra.ColoredOperad.Simplicial.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import HigherAlgebra.SimplicialSet.ProductSimplices

/-!
# Simplicial colored operads by composition maps

The composition of a simplicial colored operad can also be given by simplicial maps. For a map
`I → J` with fibers `F j` this is a map out of the product of the simplicial sets of operations over
the `F j` and the simplicial set of operations over `J`. The unit laws and associativity are then
equations between simplicial maps. This is `SimplicialColoredOperad.IsAssociativeUnital`.

The file shows that this is the same as a composition in each degree that commutes with the
simplicial operators. The result is the bijection `SimplicialColoredOperad.compositionMapsEquiv`.
A simplex of a product is a family of simplices. So a simplicial map out of the product is the same
as a compatible family of maps of sets, and each law can be checked on simplices.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst lift snd)
open scoped Simplicial

universe u v w

namespace HigherAlgebra

namespace SimplicialColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}}

/-- Composition by simplicial maps, along each map whose fibers are given up to bijection. -/
@[expose] def CompositionMaps (O : Type u)
    (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}) : Type _ :=
  ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
    (∀ j a, W j a = X (e ⟨j, a⟩)) →
      ((∏ᶜ fun j ↦ Mul (F j) (W j) (Y j)) ⊗ Mul J Y Z ⟶ Mul I X Z)

/-- The unit laws and associativity for composition by simplicial maps. -/
structure IsAssociativeUnital (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌)
    (comp : CompositionMaps O Mul) : Prop where
  /-- The unit law for a unit on the outside. -/
  comp_one : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
    lift (Pi.lift fun _ ↦ 𝟙 (Mul I X Y)) (SSet.const (one Y)) ≫
      comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) = 𝟙 _
  /-- The unit law for units on the inside. -/
  one_comp : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
    lift (Pi.lift fun i ↦ SSet.const (one (X i))) (𝟙 (Mul I X Y)) ≫
      comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) = 𝟙 _
  /-- Associativity for `I → J → K`. -/
  assoc : ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] {G : J → Type w} {F H : K → Type w}
    [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
    (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
    (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
    (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
    {W : I → O} {X : J → O} {Y : K → O} {Z : O},
    let P := ∏ᶜ fun j ↦ Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j)
    let Q := ∏ᶜ fun k ↦ Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)
    lift (Pi.lift fun k ↦
        lift (Pi.lift fun a ↦ fst P (Q ⊗ Mul K Y Z) ≫ Pi.π _ (f ⟨k, a⟩))
          (snd P (Q ⊗ Mul K Y Z) ≫ fst Q (Mul K Y Z) ≫ Pi.π _ k) ≫
        comp (r k) (fun a x ↦ congrArg W (hr k a x)))
      (snd P (Q ⊗ Mul K Y Z) ≫ snd Q (Mul K Y Z)) ≫ comp h (fun _ _ ↦ rfl) =
    P ◁ comp f (fun _ _ ↦ rfl) ≫ comp g (fun _ _ ↦ rfl)

/-- The simplicial colored operad of an associative and unital composition by simplicial maps. -/
noncomputable def ofCompositionMaps (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌)
    (c : CompositionMaps O Mul) (hc : IsAssociativeUnital one c) :
    SimplicialColoredOperad O Mul where
  one := one
  comp e _ _ _ _ h φ ψ := (c e h).app _ (SSet.piTensorMk φ ψ)
  map_comp {m n} s I J _ _ F _ e X W Y Z h φ ψ := by
    let p : ((∏ᶜ fun j ↦ Mul (F j) (W j) (Y j)) ⊗ Mul J Y Z).obj m := SSet.piTensorMk φ ψ
    exact (NatTrans.naturality_apply (c e h) s p).symm.trans
      (congrArg ((c e h).app n) (SSet.map_piTensorMk s φ ψ))
  comp_one n I _ X Y φ := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hc.comp_one n) φ)
    exact congrArg ((c _ _).app n)
      (SSet.lift_piLift_app (fun _ ↦ 𝟙 _) (SSet.const (one Y)) φ).symm
  one_comp n I _ X Y φ := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hc.one_comp n) φ)
    exact congrArg ((c _ _).app n)
      (SSet.lift_piLift_app (fun i ↦ SSet.const (one (X i))) (𝟙 _) φ).symm
  assoc n {I J K} _ _ _ {G F H} _ _ _ g f h r hr {W X Y Z} φ ψ χ := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hc.assoc g f h r hr) n)
      ((SSet.piMk φ, SSet.piTensorMk ψ χ) : (_ ⊗ (_ ⊗ _) : SSet.{v}).obj n))
    refine congrArg ((c _ _).app n) (Eq.trans ?_ (SSet.lift_piLift_app _ _ _).symm)
    refine congrArg (SSet.piTensorMk · χ) (funext fun k ↦ ?_)
    refine congrArg ((c _ _).app n) (Eq.trans ?_ (SSet.lift_piLift_app _ _ _).symm)
    exact congrArg₂ SSet.piTensorMk (funext fun a ↦ (SSet.π_app_piMk φ _).symm)
      (SSet.π_app_piMk ψ k).symm

variable (S : SimplicialColoredOperad O Mul)

/-- The composition of a simplicial colored operad as a simplicial map. -/
noncomputable def compositionMaps : CompositionMaps O Mul := fun {_ _} _ _ {F} _ e {_ W Y _} h ↦
  { app n := ↾fun s ↦ S.comp e h (fun j ↦ (Pi.π (fun j ↦ Mul (F j) (W j) (Y j)) j).app n s.1) s.2
    naturality m n s := by
      refine ConcreteCategory.hom_ext _ _ fun s' ↦ ?_
      refine Eq.trans ?_ (S.map_comp s e h _ _).symm
      exact congrArg (S.comp e h · _) (funext fun j ↦
        NatTrans.naturality_apply (Pi.π (fun j ↦ Mul (F j) (W j) (Y j)) j) s s'.1) }

/-- The composition maps satisfy the unit laws and associativity. -/
theorem isAssociativeUnital_compositionMaps : IsAssociativeUnital S.one S.compositionMaps where
  comp_one {I _ X Y} := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)
    refine Eq.trans ?_ (S.comp_one n φ)
    refine congrArg (S.comp _ _ · _) (funext fun j ↦ ?_)
    exact (congrArg _ (SSet.piLift_app.{v, w} (fun _ ↦ 𝟙 _) φ)).trans (SSet.π_app_piMk.{v, w} _ j)
  one_comp {I _ X Y} := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)
    refine Eq.trans ?_ (S.one_comp n φ)
    refine congrArg (S.comp _ _ · _) (funext fun j ↦ ?_)
    exact (congrArg _ (SSet.piLift_app.{v, w} (fun i ↦ SSet.const (S.one (X i))) φ)).trans
      (SSet.π_app_piMk.{v, w} _ j)
  assoc {I J K} _ _ _ {G F H} _ _ _ g f h r hr {W X Y Z} := by
    intro P Q
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    refine Eq.trans ?_ (S.assoc n g f h r hr _ _ _)
    refine congrArg (S.comp _ _ · _) (funext fun k ↦ ?_)
    refine (congrArg _ (SSet.piLift_app.{v, w} _ s)).trans ((SSet.π_app_piMk.{v, w} _ k).trans ?_)
    refine congrArg (S.comp _ _ · _) (funext fun a ↦ ?_)
    exact (congrArg _ (SSet.piLift_app.{v, w} _ s)).trans (SSet.π_app_piMk.{v, w} _ a)

/-- Composition by simplicial maps is the same as composition in each degree. For fixed units, the
associative and unital composition maps correspond to the simplicial colored operads. -/
noncomputable def compositionMapsEquiv (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌) :
    {c : CompositionMaps O Mul // IsAssociativeUnital one c} ≃
      {S : SimplicialColoredOperad O Mul // S.one = one} where
  toFun c := ⟨ofCompositionMaps one c.1 c.2, rfl⟩
  invFun S := ⟨S.1.compositionMaps, by
    obtain ⟨S, rfl⟩ := S
    exact S.isAssociativeUnital_compositionMaps⟩
  left_inv c := by
    refine Subtype.ext ?_
    funext I J _ _ F _ e X W Y Z h
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    exact congrArg ((c.1 e h).app n) (SSet.piTensorMk_π_app s)
  right_inv S := by
    obtain ⟨S, rfl⟩ := S
    refine Subtype.ext (SimplicialColoredOperad.ext rfl ?_)
    funext n I J _ _ F _ e X W Y Z h φ ψ
    exact congrArg (S.comp e h · _) (funext fun j ↦ SSet.π_app_piMk φ j)

/-- The bijection `compositionMapsEquiv` does not change the composites of simplices. The
composition map `c` sends a simplex of the product to the composite of its components in the
corresponding simplicial colored operad. -/
theorem compositionMapsEquiv_comp (one : ∀ X : O, (Mul PUnit (fun _ ↦ X) X) _⦋0⦌)
    (c : {c : CompositionMaps O Mul // IsAssociativeUnital one c}) {n : SimplexCategoryᵒᵖ}
    {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
    (h : ∀ j a, W j a = X (e ⟨j, a⟩))
    (s : ((∏ᶜ fun j ↦ Mul (F j) (W j) (Y j)) ⊗ Mul J Y Z).obj n) :
    (compositionMapsEquiv one c).1.comp e h
        (fun j ↦ (Pi.π (fun j ↦ Mul (F j) (W j) (Y j)) j).app n s.1) s.2 = (c.1 e h).app n s :=
  congrArg ((c.1 e h).app n) (SSet.piTensorMk_π_app s)

end SimplicialColoredOperad

end HigherAlgebra
