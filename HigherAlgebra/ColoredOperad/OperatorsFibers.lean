module

public import HigherAlgebra.ColoredOperad.Category
public import HigherAlgebra.ColoredOperad.Operators
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Pi.Basic

/-!
# Fibers of the category of operators

Let `C` be a colored operad. The functor `C.projection` goes from its category of operators to
finite pointed sets.

The fiber of `C.projection` over `S` is equivalent to the category of families of colors indexed by
the ordinary elements of `S`. The equivalence is `Operators.fiberFunctor`. It takes a family of
operations with one input to a morphism over the identity. Every morphism over the identity has
this form for exactly one family, because relabelling along a bijection is bijective. For `⟨1⟩` this
gives an equivalence with the underlying category of `C`.

Let `f : S ⟶ N` be a map such that every fiber of `f` has exactly one element. The maps from `⟨n⟩`
to `⟨1⟩` that keep one element and send the others to the basepoint are of this kind. Then `f` has
a coCartesian lift from every object `A` over `S`. The components of `Operators.lift` are units.
Composition with this lift is relabelling along the bijections of fibers. This gives the universal
property.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor (Fiber IsStronglyCocartesian)

universe u v w

namespace HigherAlgebra

namespace ColoredOperad

namespace Operators

open FinitePointed hiding Fiber

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  {C : ColoredOperad O Mul}

/-! ### Morphisms over an identity -/

section Vertical

variable {S : FinitePointed.{w}} {X Y Z : ULift.{w} (Fin S.arity) → C.Underlying}

/-- `vertical` takes composition in the underlying category to composition of morphisms. -/
theorem vertical_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    vertical C (φ ≫ ψ) = comp (vertical C φ) (vertical C ψ) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ Eq.symm ?_))
  exact C.comp_relabel_unary (sigmaFiberComp (𝟙 S) (𝟙 S) k) ⟨k, rfl⟩ (fiber_id_eq k)
    (fun j ↦ ⟨j.1, rfl⟩) (fun j ↦ fiber_id_eq j.1) (fiber_id_eq (S := S) k) (fun i ↦ X i.1)
    (fun j ↦ Y j.1) (Z k) (fun j ↦ φ j.1) (ψ k)

/-- A family of operations with one input is determined by the corresponding morphism. -/
theorem vertical_injective :
    Function.Injective fun φ : X ⟶ Y ↦ (vertical C φ : Hom (of C S X) (of C S Y)) := by
  intro φ ψ h
  funext i
  exact (C.relabel_bijective _ _).1 (congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h).2) i)

/-- Every morphism over an identity comes from a family of operations with one input. -/
theorem exists_vertical_eq (f : Hom (of C S X) (of C S Y)) (hf : f.1 = 𝟙 S) :
    ∃ φ : X ⟶ Y, vertical C φ = f := by
  obtain ⟨α, m⟩ := f
  obtain rfl : α = 𝟙 S := hf
  choose φ hφ using fun i ↦ (C.relabel_bijective (fiberIdEquiv i) (X := fun i' ↦ X i'.1)
    (X' := fun _ ↦ X i) (fun i' ↦ congrArg X (congrArg Subtype.val (fiber_id_eq i i')))).2 (m i)
  exact ⟨φ, Sigma.ext rfl (heq_of_eq (funext hφ))⟩

end Vertical

/-! ### Lifts of maps whose fibers have one element -/

section Lift

variable (A : C.Operators) {N : FinitePointed.{w}} (f : A.1 ⟶ N) (s : ∀ j, FinitePointed.Fiber f j)
  (hs : ∀ j i, i = s j)

/-- The lift of a map `f` whose fibers have exactly one element. Its components are units. -/
def lift : Hom A (of C N fun j ↦ A.2 (s j).1) :=
  ⟨f, fun j ↦ C.relabel (pointEquiv (s j) (hs j)).symm
    (fun i ↦ congrArg A.2 (congrArg Subtype.val (hs j i))) (C.one (A.2 (s j).1))⟩

/-- Composition with `lift` is relabelling. -/
theorem lift_comp_snd {D : C.Operators} (g : Hom (of C N fun j ↦ A.2 (s j).1) D)
    (k : ULift.{w} (Fin D.1.arity)) : (comp (lift A f s hs) g).2 k =
      C.relabel (fiberCompEquiv f s hs g.1 k)
        (fun i ↦ congrArg A.2 (eq_fiberCompEquiv f s hs g.1 k i)) (g.2 k) :=
  C.comp_relabel_one (sigmaFiberComp f g.1 k) (fiberCompEquiv f s hs g.1 k)
    (fiberCompEquiv_sigmaFiberComp f s hs g.1 k) (fun j ↦ (pointEquiv _ (hs j.1)).symm)
    (fun _ _ ↦ rfl) (fun j a ↦ congrArg A.2 (congrArg Subtype.val (hs j.1 a))) _ (g.2 k)

/-- The universal property of `lift`. -/
theorem existsUnique_lift_comp_eq {D : C.Operators} (g : N ⟶ D.1) (ψ : Hom A D)
    (h : ψ.1 = f ≫ g) : ∃! χ : Hom (of C N fun j ↦ A.2 (s j).1) D,
      χ.1 = g ∧ comp (lift A f s hs) χ = ψ := by
  obtain ⟨α, φ⟩ := ψ
  obtain rfl : α = f ≫ g := h
  choose χ hχ using fun k ↦ (C.relabel_bijective (Y := D.2 k) (fiberCompEquiv f s hs g k)
    (X := fun i ↦ A.2 i.1) (X' := fun j ↦ A.2 (s j.1).1)
    (fun i ↦ congrArg A.2 (eq_fiberCompEquiv f s hs g k i))).2 (φ k)
  refine ⟨⟨g, χ⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact Sigma.ext rfl (heq_of_eq (funext fun k ↦
      (lift_comp_snd A f s hs ⟨g, χ⟩ k).trans (hχ k)))
  · rintro ⟨g', χ'⟩ ⟨h1, h2⟩
    obtain rfl : g' = g := h1
    refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
    apply (C.relabel_bijective (Y := D.2 k) (fiberCompEquiv f s hs g' k)
      (X := fun i ↦ A.2 i.1) (X' := fun j ↦ A.2 (s j.1).1)
      (fun i ↦ congrArg A.2 (eq_fiberCompEquiv f s hs g' k i))).1
    refine ((lift_comp_snd A f s hs ⟨g', χ'⟩ k).symm.trans ?_).trans (hχ k).symm
    exact congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h2).2) k

/-- The lift of a map whose fibers have exactly one element is coCartesian. -/
theorem isStronglyCocartesian_lift :
    IsStronglyCocartesian C.projection f (a := A) (b := of C N fun j ↦ A.2 (s j).1)
      (lift A f s hs) := by
  have hl : C.projection.IsHomLift f (a := A) (b := of C N fun j ↦ A.2 (s j).1) (lift A f s hs) :=
    Functor.IsHomLift.map (p := C.projection) (a := A) (b := of C N fun j ↦ A.2 (s j).1)
      (lift A f s hs)
  refine { toIsHomLift := hl, universal_property' := ?_ }
  intro D g ψ hψ
  have h : f ≫ g = Sigma.fst (β := fun α : A.1 ⟶ D.1 ↦ ∀ j,
      Mul (FinitePointed.Fiber α j) (fun i ↦ A.2 i.1) (D.2 j)) ψ :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ C.projection A D (f ≫ g) ψ hψ
  obtain ⟨χ, ⟨h1, h2⟩, h3⟩ := existsUnique_lift_comp_eq A f s hs g ψ h.symm
  refine ⟨χ, ⟨?_, h2⟩, fun χ' ⟨h4, h5⟩ ↦ h3 χ' ⟨?_, h5⟩⟩
  · subst h1
    exact Functor.IsHomLift.map (p := C.projection) (a := of C N fun j ↦ A.2 (s j).1) (b := D) χ
  · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ C.projection (of C N fun j ↦ A.2 (s j).1) D
      g χ' h4).symm

/-- `lift` is natural in the family of colors. -/
theorem vertical_comp_lift {S : FinitePointed.{w}} (f : S ⟶ N)
    (s : ∀ j, FinitePointed.Fiber f j) (hs : ∀ j i, i = s j)
    {X Y : ULift.{w} (Fin S.arity) → C.Underlying} (φ : X ⟶ Y) :
    comp (vertical C φ) (lift (of C S Y) f s hs) = comp (lift (of C S X) f s hs)
      (vertical C (X := fun j ↦ X (s j).1) (Y := fun j ↦ Y (s j).1) fun j ↦ φ (s j).1) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun k ↦ ?_))
  refine Eq.trans ?_ (lift_comp_snd (of C S X) f s hs (vertical C (X := fun j ↦ X (s j).1)
    (Y := fun j ↦ Y (s j).1) fun j ↦ φ (s j).1) k).symm
  refine (C.comp_relabel_unary (sigmaFiberComp (𝟙 S) f k) (s k) (hs k) (fun j ↦ ⟨j.1, rfl⟩)
    (fun j ↦ fiber_id_eq j.1) (hs k) (fun i ↦ X i.1) (fun j ↦ Y j.1) (Y (s k).1)
    (fun j ↦ φ j.1) (C.one (Y (s k).1))).trans ?_
  refine (congrArg (C.relabel (X := fun i : FinitePointed.Fiber f k ↦ X i.1)
    (X' := fun _ ↦ X (s k).1) (pointEquiv (s k) (hs k)).symm
    fun i ↦ congrArg X (congrArg Subtype.val (hs k i)))
    (Category.comp_id (φ (s k).1))).trans ?_
  change _ = C.relabel (X' := fun i : FinitePointed.Fiber (𝟙 N) k ↦ X (s i.1).1)
    (fiberCompEquiv f s hs (𝟙 N) k) _ (C.relabel (fiberIdEquiv k)
      (fun i ↦ congrArg (fun j ↦ X (s j).1) (congrArg Subtype.val (fiber_id_eq k i))) (φ (s k).1))
  exact (C.relabel_relabel (X := fun i : FinitePointed.Fiber f k ↦ X i.1)
    (X' := fun i : FinitePointed.Fiber (𝟙 N) k ↦ X (s i.1).1) (X'' := fun _ ↦ X (s k).1)
    (fiberCompEquiv f s hs (𝟙 N) k) (fiberIdEquiv k) (pointEquiv (s k) (hs k)).symm
    (fun _ ↦ rfl) _ _ _ (φ (s k).1)).symm

end Lift

/-! ### The fibers of the projection -/

variable (C) in
/-- The functor from families of colors to the fiber of the projection over `S`. -/
noncomputable def fiberFunctor (S : FinitePointed.{w}) :
    (ULift.{w} (Fin S.arity) → C.Underlying) ⥤ Fiber C.projection S where
  obj X := ⟨of C S X, rfl⟩
  map {X Y} φ := ⟨(vertical C φ : Hom (of C S X) (of C S Y)),
    Functor.IsHomLift.map (p := C.projection) (a := of C S X) (b := of C S Y)
      (vertical C φ : Hom (of C S X) (of C S Y))⟩
  map_id _ := Subtype.ext rfl
  map_comp φ ψ := Subtype.ext (vertical_comp φ ψ)

/-- The fiber of the projection over `S` is equivalent to the category of families of colors. -/
instance isEquivalence_fiberFunctor (S : FinitePointed.{w}) :
    (fiberFunctor C S).IsEquivalence where
  faithful := ⟨fun h ↦ vertical_injective (congrArg Subtype.val h)⟩
  full := ⟨fun {X Y} f ↦ by
    obtain ⟨f, hf⟩ := f
    have h : 𝟙 S = C.projection.map f :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ C.projection (of C S X) (of C S Y) (𝟙 S) f hf
    obtain ⟨φ, hφ⟩ := exists_vertical_eq f h.symm
    exact ⟨φ, Subtype.ext hφ⟩⟩
  essSurj := ⟨by
    rintro ⟨⟨T, X⟩, h⟩
    obtain rfl : T = S := h
    exact ⟨X, ⟨Iso.refl _⟩⟩⟩

variable (C) in
/-- The functor from the underlying category to the fiber of the projection over `⟨1⟩`. -/
noncomputable def singleFunctor : C.Underlying ⥤ Fiber C.projection (FinitePointed.obj.{w} 1) :=
  Functor.pi' (fun _ ↦ 𝟭 _) ⋙ fiberFunctor C (FinitePointed.obj 1)

private theorem isEquivalence_const :
    (Functor.pi' fun _ : ULift.{w} (Fin 1) ↦ 𝟭 C.Underlying).IsEquivalence where
  faithful := ⟨fun h ↦ congrFun h ⟨0⟩⟩
  full := ⟨fun f ↦ ⟨f ⟨0⟩, funext fun j ↦ by obtain rfl := eq_up_zero j; rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨X ⟨0⟩, ⟨Pi.isoMk fun j ↦ eqToIso (congrArg X (eq_up_zero j).symm)⟩⟩⟩

/-- The fiber of the projection over `⟨1⟩` is equivalent to the underlying category. -/
instance isEquivalence_singleFunctor : (singleFunctor C).IsEquivalence := by
  have := isEquivalence_const (C := C)
  have := isEquivalence_fiberFunctor (C := C) (FinitePointed.obj 1)
  exact Functor.isEquivalence_trans _ (fiberFunctor C (FinitePointed.obj 1))

end Operators

end ColoredOperad

end HigherAlgebra
