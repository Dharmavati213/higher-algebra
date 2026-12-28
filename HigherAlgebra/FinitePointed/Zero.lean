module

public import HigherAlgebra.FinitePointed.Defs
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import HigherToposTheory.Chapter2.InitialFinalObjects

/-!
# Zero and nonzero vertices of the nerve of finite pointed sets
-/

@[expose] public section

open CategoryTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.FinitePointed

/-- The vertex corresponding to the singleton pointed set. -/
noncomputable abbrev zeroVertex : nerve.{u} _⦋0⦌ := nerveEquiv.symm (obj 0)

/-- The vertex corresponding to the pointed set with one ordinary element. -/
noncomputable abbrev oneVertex : nerve.{u} _⦋0⦌ := nerveEquiv.symm (obj 1)

/-- Every map from or to the singleton pointed set is uniquely determined. -/
theorem zero_isZero_obj : Limits.IsZero (obj.{u} 0) := by
  constructor
  · intro X
    refine ⟨⟨⟨⟨fun _ => none, rfl⟩⟩, ?_⟩⟩
    intro f
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact f.2
    | some i => exact Fin.elim0 i.down
  · intro X
    refine ⟨⟨⟨⟨fun _ => none, rfl⟩⟩, ?_⟩⟩
    intro f
    apply Pointed.Hom.ext
    funext x
    exact Subsingleton.elim _ _

/-- The identity preserves the ordinary element, whereas the collapse kills it. -/
theorem one_id_ne_collapse : 𝟙 (obj.{u} 1) ≠ ⟨fun _ => none, rfl⟩ := by
  intro h
  have e := congrArg (fun f : obj.{u} 1 ⟶ obj 1 => f.1 (some ⟨0⟩)) h
  change some (ULift.up.{u} (0 : Fin 1)) = none at e
  contradiction

/-- The singleton pointed set is both initial and final in the nerve. -/
theorem zero_isZero : IsZero nerve zeroVertex.{u} :=
  ⟨(HigherToposTheory.isInitial_nerve_iff_nonempty_isInitial (obj 0)).2
      ⟨zero_isZero_obj.isInitial⟩,
    (HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal (obj 0)).2
      ⟨zero_isZero_obj.isTerminal⟩⟩

/-- The two endomorphisms of the pointed pair rule out finality in the nerve. -/
theorem one_not_isZero : ¬ IsZero nerve oneVertex.{u} := by
  intro h
  obtain ⟨t⟩ := (HigherToposTheory.isFinal_nerve_iff_nonempty_isTerminal (obj.{u} 1)).1 h.2
  exact one_id_ne_collapse (t.hom_ext _ _)

end HigherAlgebra.FinitePointed
