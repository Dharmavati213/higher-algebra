module

public import HigherAlgebra.ColoredOperad.Category
public import HigherAlgebra.ColoredOperad.Simplicial.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import HigherAlgebra.ColoredOperad.OperatorsFibers
import HigherAlgebra.SimplicialCategory.NerveInjective

/-!
# The fiber of the operadic nerve over one point

The operations with one input of a simplicial colored operad `S` form a simplicial category
`S.Underlying`. A color gives the family with this color, indexed by the ordinary element of `⟨1⟩`.
This defines a simplicial functor `S.inclusion` from `S.Underlying` to the category of operators.

The nerve of `S.Underlying` is the fiber of the operadic nerve over `⟨1⟩`. The functor
`S.inclusion` is injective on objects and on the simplices of mapping spaces. A map between two
such families comes from an operation with one input if and only if it lies over the identity of
`⟨1⟩`. So a simplex of the operadic nerve comes from `S.Underlying` if and only if the projection
sends it to the constant simplex on `⟨1⟩`.
-/

@[expose] public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u v

namespace HigherAlgebra

namespace SimplicialColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v}}

/-- The colors of a simplicial colored operad as the objects of its underlying simplicial category.
They are copied to the universe of the operadic nerve. -/
@[nolint unusedArguments]
def Underlying (_ : SimplicialColoredOperad O Mul) : Type (max u v) := ULift.{v} O

variable (S : SimplicialColoredOperad O Mul)

/-- The simplicial set of operations with one input. -/
abbrev Underlying.Hom {S : SimplicialColoredOperad O Mul} (X Y : S.Underlying) : SSet.{max u v} :=
  SSet.uliftFunctor.{u, v}.obj (Mul PUnit (fun _ ↦ X.down) Y.down)

/-- The operations with one input form a simplicial category. -/
noncomputable instance underlyingEnrichedCategory :
    EnrichedCategory SSet.{max u v} S.Underlying where
  Hom X Y := Underlying.Hom X Y
  id X := (Underlying.Hom X X).unitHomEquiv.symm ⟨S.one X.down⟩
  comp X Y Z :=
    { app n := ↾fun p ↦
        ⟨S.comp (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ p.1.down) p.2.down⟩
      naturality _ _ s := by
        refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        exact congrArg ULift.up (S.map_comp s _ _ _ _).symm }
  id_comp X Y := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_)
    exact congrArg ULift.up ((S.degree n).category.id_comp f.down)
  comp_id X Y := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_)
    exact congrArg ULift.up ((S.degree n).category.comp_id f.down)
  assoc W X Y Z := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_)
    exact congrArg ULift.up ((S.degree n).category.assoc f.1.down f.2.1.down f.2.2.down)

/-- The map on mapping simplicial sets of `inclusion`. -/
noncomputable def inclusionHom (X Y : S.Underlying) :
    Underlying.Hom X Y ⟶ Operators.Map (.single S X.down) (.single S Y.down) where
  app n := ↾fun φ ↦ ColoredOperad.Operators.vertical (S.degree n) fun _ ↦ φ.down
  naturality _ _ s := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ (S.map_degree_relabel s _ (fun _ ↦ rfl) _).symm))

/-- The inclusion of the underlying simplicial category into the category of operators. It sends a
color to the family with this color. -/
noncomputable def inclusion : EnrichedCat.of SSet S.Underlying ⟶ S.operators where
  obj X := Operators.single S X.down
  map := S.inclusionHom
  map_id X := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact (Operators.id_app (Operators.single S X.down) n x).symm
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact ColoredOperad.Operators.vertical_comp (C := S.degree n) (S := FinitePointed.obj 1)
      (X := fun _ ↦ X.down) (Y := fun _ ↦ Y.down) (Z := fun _ ↦ Z.down)
      (fun _ ↦ x.1.down) (fun _ ↦ x.2.down)

private theorem inclusion_obj_injective : Function.Injective S.inclusion.obj := by
  intro X Y h
  change Operators.single S X.down = Operators.single S Y.down at h
  exact congrArg ULift.up (congrFun (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    (⟨0⟩ : ULift.{max u v} (Fin (FinitePointed.obj.{max u v} 1).arity)))

private theorem inclusion_map_injective (X Y : S.Underlying) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((S.inclusion.map X Y).app n) := by
  intro φ ψ h
  have h' := ColoredOperad.Operators.vertical_injective (C := S.degree n)
    (S := FinitePointed.obj 1) (X := fun _ ↦ X.down) (Y := fun _ ↦ Y.down)
    (a₁ := fun _ ↦ φ.down) (a₂ := fun _ ↦ ψ.down) h
  exact congrArg ULift.up (congrFun h' ⟨0⟩)

private theorem exists_inclusion_eq {A B : S.Operators} {n : SimplexCategoryᵒᵖ}
    (f : (Operators.Map A B).obj n) (hA : A.1 = FinitePointed.obj 1)
    (hB : B.1 = FinitePointed.obj 1) (hf : f.1 ≍ 𝟙 (FinitePointed.obj.{max u v} 1)) :
    ∃ (X Y : S.Underlying) (φ : (Underlying.Hom X Y).obj n),
      (⟨S.inclusion.obj X, S.inclusion.obj Y, (S.inclusionHom X Y).app n φ⟩ :
        Σ A B : S.Operators, (Operators.Map A B).obj n) = ⟨A, B, f⟩ := by
  obtain ⟨A, a⟩ := A
  obtain ⟨B, b⟩ := B
  obtain rfl : A = _ := hA
  obtain rfl : B = _ := hB
  obtain ⟨X, rfl⟩ : ∃ X : O, (fun _ ↦ X) = a :=
    ⟨a ⟨0⟩, funext fun j ↦ by rw [FinitePointed.eq_up_zero j]⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : O, (fun _ ↦ Y) = b :=
    ⟨b ⟨0⟩, funext fun j ↦ by rw [FinitePointed.eq_up_zero j]⟩
  obtain ⟨φ, rfl⟩ := ColoredOperad.Operators.exists_vertical_eq (C := S.degree n)
    (S := FinitePointed.obj 1) (X := fun _ ↦ X) (Y := fun _ ↦ Y) f (eq_of_heq hf)
  refine ⟨⟨X⟩, ⟨Y⟩, ⟨φ ⟨0⟩⟩, ?_⟩
  have : (fun _ ↦ φ ⟨0⟩) = φ := funext fun j ↦ by rw [FinitePointed.eq_up_zero j]
  exact congrArg (fun φ ↦ (⟨Operators.single S X, Operators.single S Y,
    ColoredOperad.Operators.vertical (S.degree n) φ⟩ :
      Σ A B : S.Operators, (Operators.Map A B).obj n)) this

/-- The nerve of the underlying simplicial category is the fiber of the operadic nerve over
`⟨1⟩`. -/
theorem isPullback_inclusion (q : simplicialNerveFunctor.obj (.of SSet S.Underlying) ⟶ Δ[0]) :
    IsPullback (simplicialNerveFunctor.map S.inclusion) q S.operadicNerveProjection
      (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{max u v} 1))) := by
  have w : simplicialNerveFunctor.map S.inclusion ≫ S.operadicNerveProjection = q ≫
      SSet.const (ComposableArrows.mk₀ (FinitePointed.obj.{max u v} 1)) := by
    refine nerve_hom_ext_of_edges fun s ↦ ?_
    refine (S.operadicNerveProjection_app_one _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  refine IsPullback.of_forall_isPullback_app fun ⟨n⟩ ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w _, fun s t h ↦ ?_, fun s d h ↦ ?_⟩
  all_goals induction n using SimplexCategory.rec with | _ n
  · exact CoherentNerve.injective_map_app S.inclusion S.inclusion_obj_injective
      S.inclusion_map_injective n h.1
  let c : ComposableArrows FinitePointed.{max u v} n := (SSet.const (X := Δ[0])
    (Y := FinitePointed.nerve.{max u v})
      (ComposableArrows.mk₀ (FinitePointed.obj.{max u v} 1))).app (op ⦋n⦌) d
  have key : (simplicialNerveFunctor.map S.forget).app (op ⦋n⦌) s = discreteNerveChain c := by
    have h2 := congrArg
      ((discreteSimplicialNerveIso FinitePointed.{max u v}).hom.app (op ⦋n⦌)) h
    refine Eq.trans ?_ (h2.trans ?_)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (discreteSimplicialNerveIso FinitePointed.{max u v}).inv_hom_id (op ⦋n⦌))
        ((simplicialNerveFunctor.map S.forget).app (op ⦋n⦌) s)).symm
    · rw [discreteSimplicialNerveIso_hom]
      rfl
  obtain ⟨t, ht⟩ := CoherentNerve.exists_map_app_eq S.inclusion S.inclusion_obj_injective
    S.inclusion_map_injective s fun x y k p ↦ S.exists_inclusion_eq _
      (congrFun (congrArg EnrichedFunctor.obj key) x)
      (congrFun (congrArg EnrichedFunctor.obj key) y) (CoherentNerve.map_app_heq_of_eq key x y k p)
  refine ⟨t, ht, ?_⟩
  apply (SSet.yonedaEquiv (X := (Δ[0] : SSet.{max u v}))).symm.injective
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end SimplicialColoredOperad

end HigherAlgebra
