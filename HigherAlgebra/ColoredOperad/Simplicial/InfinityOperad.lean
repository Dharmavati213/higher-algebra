module

public import HigherAlgebra.ColoredOperad.Simplicial.Nerve
public import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.ColoredOperad.OperatorsProducts
import HigherAlgebra.ColoredOperad.Simplicial.Fibrant
import HigherAlgebra.FinitePointed.InertFiberCard
import HigherAlgebra.Operad.SimplicialNerveCriterion
import HigherToposTheory.Chapter1.FibrantSimplicialCategories

/-!
# The operadic nerve is an ∞-operad

Let `S` be a fibrant simplicial colored operad. Then the operadic nerve of `S` is a quasicategory,
and its projection to the nerve of finite pointed sets is an ∞-operad
(`SimplicialColoredOperad.IsFibrant.isInfinityOperad_operadicNerveProjection`).

We verify the conditions of the criterion `Operad.isInfinityOperad_toNerve`. They concern the
simplices of each degree `n` of the mapping spaces, which are the morphisms of the category of
operators of the colored operad `S.degree n`. The lifts of inert morphisms have units as components.
The simplicial operators preserve units, so a lift in degree `0` gives the lifts in all degrees. The
universal properties are those of `ColoredOperad.Operators.lift` and
`ColoredOperad.Operators.toSingle`.
-/

public section

open CategoryTheory HigherToposTheory Opposite
open HigherAlgebra.CoherentNerve (IsDegreewiseCocartesian IsDegreewiseProduct)
open HigherAlgebra.FinitePointed (ρ)
open HigherAlgebra.ColoredOperad.Operators (lift toSingle)
open scoped Simplicial

universe u v

namespace HigherAlgebra

namespace SimplicialColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type (max u v)) [Finite I], (I → O) → O → SSet.{v}}

section

variable {S : SimplicialColoredOperad O Mul}

section

variable (A : S.Operators) {N : FinitePointed.{max u v}} (f : A.1 ⟶ N)
  (s : ∀ j, FinitePointed.Fiber f j) (hs : ∀ j i, i = s j)

/-- The lifts with units as components are preserved by the simplicial operators. -/
private theorem map_lift {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    (Operators.Map A (.of S N fun j ↦ A.2 (s j).1)).map a (lift (C := S.degree m) A f s hs) =
      lift (C := S.degree n) A f s hs := by
  refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  refine (S.map_degree_relabel a (ColoredOperad.pointEquiv (s j) (hs j)).symm (X := fun i ↦ A.2 i.1)
    (X' := fun _ ↦ A.2 (s j).1) (fun i ↦ congrArg A.2 (congrArg Subtype.val (hs j i))) _).trans ?_
  exact congrArg _ (S.map_degree_one a _)

private theorem isDegreewiseCocartesian_lift :
    IsDegreewiseCocartesian S.forget (A := A) (B := Operators.of S N fun j ↦ A.2 (s j).1)
      (lift (C := S.degree (op ⦋0⦌)) A f s hs) := by
  intro D n g ψ h
  have := ColoredOperad.Operators.existsUnique_lift_comp_eq (C := S.degree n) A f s hs (D := D)
    g ψ h
  rwa [← map_lift A f s hs (n.unop.const ⦋0⦌ 0).op] at this

end

variable {N : FinitePointed.{max u v}} (X : ULift.{max u v} (Fin N.arity) → O)

private theorem isDegreewiseCocartesian_toSingle (i : ULift.{max u v} (Fin N.arity)) :
    IsDegreewiseCocartesian S.forget (A := Operators.of S N X) (B := Operators.single S (X i))
      (toSingle (C := S.degree (op ⦋0⦌)) X i) :=
  isDegreewiseCocartesian_lift (Operators.of S N X) _ _ _

private theorem isDegreewiseProduct_toSingle :
    IsDegreewiseProduct S.forget (B := Operators.of S N X) (D := fun i ↦ Operators.single S (X i))
      fun i ↦ toSingle (C := S.degree (op ⦋0⦌)) X i := by
  intro A n f g h
  have := ColoredOperad.Operators.existsUnique_comp_toSingle_eq (C := S.degree n) (A := A) (X := X)
    f g h
  refine (existsUnique_congr fun k ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_).2 this
  exact iff_of_eq (congrArg (ColoredOperad.Operators.comp (C := S.degree n) k · = g i)
    (map_lift (Operators.of S N X) (ρ N i) _ (FinitePointed.fiberρ_eq i) (n.unop.const ⦋0⦌ 0).op))

end

variable {S : SimplicialColoredOperad O Mul}

/-- The operadic nerve of a fibrant simplicial colored operad is a quasicategory. -/
theorem IsFibrant.quasicategory_operadicNerve (hS : S.IsFibrant) : S.operadicNerve.Quasicategory :=
  simplicialNerve_quasicategory_of_isFibrant S.operators hS.kanComplex_map

/-- The operadic nerve of a fibrant simplicial colored operad is an ∞-operad. -/
theorem IsFibrant.isInfinityOperad_operadicNerveProjection (hS : S.IsFibrant)
    [S.operadicNerve.Quasicategory] : Operad.IsInfinityOperad S.operadicNerveProjection := by
  refine Operad.isInfinityOperad_toNerve S.forget hS.kanComplex_map (fun A N f hf ↦ ?_)
    (fun ⟨N, X⟩ ↦ ?_) (fun N D hD ↦ ?_)
  · choose s hs using fun j ↦
      Nat.card_eq_one_iff_exists.1 ((FinitePointed.isInert_iff_card_fiber f).1 hf j)
    exact ⟨_, _, rfl, isDegreewiseCocartesian_lift A f s hs⟩
  · exact ⟨fun i ↦ Operators.single S (X i), _,
      fun i ↦ ⟨rfl, isDegreewiseCocartesian_toSingle X i⟩, isDegreewiseProduct_toSingle X⟩
  · choose X hX using fun i ↦
      ColoredOperad.Operators.exists_eq_single (C := S.degree (op ⦋0⦌)) (A := D i) (hD i)
    obtain rfl : (fun i ↦ Operators.single S (X i)) = D := funext hX
    exact ⟨Operators.of S N X, _, rfl, fun i ↦ ⟨rfl, isDegreewiseCocartesian_toSingle X i⟩⟩

end SimplicialColoredOperad

end HigherAlgebra
