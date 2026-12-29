module

public import HigherAlgebra.ColoredOperad.Operators
public import HigherAlgebra.ColoredOperad.Simplicial.Basic
public import HigherAlgebra.SimplicialSet.KanSigmaPi
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# The simplicial category of operators

The category of operators of a simplicial colored operad `S` is a simplicial category. Its objects
are finite families of colors, as for a colored operad. The mapping simplicial set
`Operators.Map A B` is the disjoint union, over the maps `α` of finite pointed sets, of the products
of the simplicial sets of operations over the ordinary elements of the target.

The `n`-simplices of `Operators.Map A B` are the morphisms from `A` to `B` in the category of
operators of the colored operad `S.degree n`. The composition is the one of these categories, and it
commutes with the simplicial operators because the composition of `S` does. So the category laws
follow from those in each degree.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v w

namespace HigherAlgebra

namespace SimplicialColoredOperad

open FinitePointed

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}}

/-- The objects of the simplicial category of operators. These are finite families of colors,
indexed by the ordinary elements of a finite pointed set. -/
@[nolint unusedArguments]
def Operators (_ : SimplicialColoredOperad O Mul) : Type (max u w) :=
  Σ S : FinitePointed.{w}, ULift.{w} (Fin S.arity) → O

namespace Operators

variable {S : SimplicialColoredOperad O Mul}

variable (S) in
/-- The family `X` of colors as an object of the simplicial category of operators. -/
abbrev of (T : FinitePointed.{w}) (X : ULift.{w} (Fin T.arity) → O) : S.Operators := ⟨T, X⟩

variable (S) in
/-- The family with one color. -/
abbrev single (X : O) : S.Operators := of S (FinitePointed.obj 1) fun _ ↦ X

/-- The simplicial set of maps between two families of colors. An `n`-simplex is a map of finite
pointed sets with an `n`-simplex of operations for each ordinary element of the target. -/
def Map (A B : S.Operators) : SSet.{max v w} :=
  SSet.sigmaFamily fun α : A.1 ⟶ B.1 ↦
    SSet.piFamily fun j ↦ Mul (Fiber α j) (fun i ↦ A.2 i.1) (B.2 j)

/-- The simplicial operators commute with the composition of the categories of operators. -/
theorem map_comp {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) {A B D : S.Operators}
    (f : (Map A B).obj m) (g : (Map B D).obj m) :
    (Map A D).map s (ColoredOperad.Operators.comp (C := S.degree m) f g) =
      ColoredOperad.Operators.comp (C := S.degree n) ((Map A B).map s f) ((Map B D).map s g) :=
  Sigma.ext rfl (heq_of_eq (funext fun _ ↦ S.map_comp s _ _ _ _))

/-- The identity as a map from the unit. The components of its vertex are the units of `S`, up to
relabelling. -/
def id (A : S.Operators) : 𝟙_ SSet ⟶ Map A A :=
  (Map A A).unitHomEquiv.symm ⟨𝟙 A.1, fun j ↦ S.comp ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ ⟨⟨⟩, ⟨⟩⟩,
    fun _ ↦ rfl, fun i ↦ Subtype.ext (Option.some.inj i.2).symm⟩ (fun _ _ ↦ rfl)
    (fun _ : PUnit ↦ S.one (A.2 j)) (S.one (A.2 j))⟩

/-- In each degree, `Operators.id` is the identity of the category of operators. -/
theorem id_app (A : S.Operators) (n : SimplexCategoryᵒᵖ) (x : (𝟙_ SSet.{max v w}).obj n) :
    (id A).app n x = ColoredOperad.Operators.id (C := S.degree n) A :=
  Sigma.ext rfl (heq_of_eq (funext fun _ ↦ S.map_comp _ _ _ _ _))

/-- Composition as a simplicial map. In each degree it is the composition of the category of
operators. -/
noncomputable def comp (A B D : S.Operators) : Map A B ⊗ Map B D ⟶ Map A D where
  app n := ↾fun p ↦ ColoredOperad.Operators.comp (C := S.degree n) p.1 p.2
  naturality _ _ s := ConcreteCategory.hom_ext _ _ fun p ↦ (map_comp s p.1 p.2).symm

/-- The simplicial category of operators of a simplicial colored operad. -/
noncomputable instance enrichedCategory : EnrichedCategory SSet.{max v w} S.Operators where
  Hom := Map
  id := id
  comp := comp
  id_comp A B := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_)
    let C := S.degree n
    exact (congrArg (ColoredOperad.Operators.comp (C := C) · f) (id_app A n PUnit.unit)).trans
      (Category.id_comp (obj := C.Operators) (X := A) (Y := B) f)
  comp_id A B := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_)
    let C := S.degree n
    exact (congrArg (ColoredOperad.Operators.comp (C := C) f ·) (id_app B n PUnit.unit)).trans
      (Category.comp_id (obj := C.Operators) (X := A) (Y := B) f)
  assoc A B D E := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun f ↦ ?_)
    exact Category.assoc (obj := (S.degree n).Operators) (W := A) (X := B) (Y := D) (Z := E)
      f.1 f.2.1 f.2.2

variable (S) in
/-- The mapping simplicial sets `Map`, the identities `id` and the composition `comp` are the data
of exactly one simplicial category. -/
theorem existsUnique_enrichedCategory :
    ∃! C : EnrichedCategory SSet.{max v w} S.Operators, ∃ id_comp comp_id assoc,
      C = { Hom := Map, id, comp, id_comp, comp_id, assoc } :=
  let C := enrichedCategory (S := S)
  ⟨C, ⟨C.id_comp, C.comp_id, C.assoc, rfl⟩, fun _ ⟨_, _, _, h⟩ ↦ h⟩

end Operators

end SimplicialColoredOperad

end HigherAlgebra
