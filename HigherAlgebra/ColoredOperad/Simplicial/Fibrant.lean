module

public import HigherAlgebra.ColoredOperad.Simplicial.Operators
public import HigherToposTheory.Chapter1.FibrantSimplicialCategories

/-!
# Fibrant simplicial colored operads

A simplicial colored operad is fibrant if its simplicial sets of operations are Kan complexes. The
file proves that this holds if and only if its simplicial category of operators is fibrant, which
means that all mapping simplicial sets are Kan complexes.

The mapping simplicial sets are disjoint unions of products of simplicial sets of operations. So
they are Kan complexes if the operad is fibrant. Conversely, each simplicial set of operations is,
up to relabelling the inputs, a summand of the maps to a family with one color.
-/

public section

open CategoryTheory HigherToposTheory Opposite

universe u v w

namespace HigherAlgebra

namespace SimplicialColoredOperad

open FinitePointed

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → SSet.{v}}
  {S : SimplicialColoredOperad O Mul}

/-- The mapping simplicial sets of the category of operators are Kan complexes if `S` is fibrant. -/
theorem IsFibrant.kanComplex_map (h : S.IsFibrant) (A B : S.Operators) :
    (Operators.Map A B).KanComplex :=
  SSet.kanComplex_sigmaFamily_iff.2 fun _ ↦ SSet.kanComplex_piFamily fun _ ↦ h _ _ _

/-- A simplicial colored operad is fibrant if and only if its simplicial category of operators is
fibrant. -/
theorem isFibrant_iff_isFibrantSimplicialCategory :
    S.IsFibrant ↔ IsFibrantSimplicialCategory S.Operators := by
  refine ⟨fun h A B ↦ h.kanComplex_map A B, fun h I _ X Y ↦ ?_⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let A : S.Operators := ⟨FinitePointed.obj m, fun i ↦ X (e.symm i.down)⟩
  let σ : Fiber (toOne A.1) ⟨0⟩ ≃ I :=
    (Equiv.subtypeUnivEquiv fun _ ↦ rfl).trans (Equiv.ulift.trans e.symm)
  have h₁ := SSet.kanComplex_sigmaFamily_iff.1 (h A (Operators.single S Y)) (toOne A.1)
  have h₂ : (Mul (Fiber (toOne A.1) ⟨0⟩) (fun i ↦ A.2 i.1) Y).KanComplex := by
    let K (j) := Mul (Fiber (toOne A.1) j) (fun i ↦ A.2 i.1) Y
    refine SSet.KanComplex.of_bijective (K := SSet.piFamily K) (L := K ⟨0⟩) (fun _ x ↦ x ⟨0⟩)
      (fun n ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩) (fun _ _ ↦ rfl) h₁
    · funext j
      obtain rfl := eq_up_zero j
      exact hxy
    · exact ⟨fun j ↦ (eq_up_zero j).symm ▸ x, rfl⟩
  have hX (i : I) : X i = A.2 (σ.symm i).1 := congrArg X (e.symm_apply_apply i).symm
  exact h₂.of_bijective (fun n ↦ (S.degree n).relabel σ.symm hX)
    (fun n ↦ (S.degree n).relabel_bijective σ.symm hX)
    fun s φ ↦ (S.map_degree_relabel s σ.symm hX φ).symm

end SimplicialColoredOperad

end HigherAlgebra
