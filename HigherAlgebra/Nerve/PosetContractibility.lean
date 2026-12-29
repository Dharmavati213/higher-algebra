module

public import HigherToposTheory.Chapter1.WeakContractibility
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FiniteNonsingularCofinalPoset
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Contractible nerves of partially ordered sets

Let `S ⊆ T` be subsets of a partially ordered set. If for every `t` in `T` the elements of `S`
above `t` have a weakly contractible nerve, then the nerve of `S` is weakly contractible if and
only if the nerve of `T` is. The same holds with the elements of `S` below `t`. Both statements
are Quillen's Theorem A for the inclusion of `S` into `T`.

If a nonsingular simplicial set is weakly contractible, then so is the nerve of the partially
ordered set of its nondegenerate simplices. This follows from the cofinality of the last vertex
map.
-/

public section

open CategoryTheory HigherToposTheory

universe u

namespace HigherAlgebra.Nerve

variable {P : Type u} [PartialOrder P] {S T : Set P}

private def inclusion (h : S ⊆ T) : S ⥤ T :=
  Monotone.functor (f := Set.inclusion h) fun _ _ hab ↦ hab

private theorem isWeaklyContractible_nerve_iff_of_isEquivalence {A B : Type u} [Category.{u} A]
    [Category.{u} B] (F : A ⥤ B) [F.IsEquivalence] :
    IsWeaklyContractible (nerve A) ↔ IsWeaklyContractible (nerve B) :=
  isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence F)

/-- Let `S ⊆ T` be subsets of a partially ordered set. If for every `t` in `T` the elements of `S`
above `t` have a weakly contractible nerve, then `S` has a weakly contractible nerve if and only
if `T` has. -/
theorem isWeaklyContractible_nerve_iff_of_forall_ge (hST : S ⊆ T)
    (h : ∀ t ∈ T, IsWeaklyContractible (nerve {p : P | p ∈ S ∧ t ≤ p})) :
    IsWeaklyContractible (nerve S) ↔ IsWeaklyContractible (nerve T) := by
  refine isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences (f := nerveMap
    (inclusion hST))
    (simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_structuredArrow
      _ fun t ↦ ?_)
  let E : StructuredArrow t (inclusion hST) ⥤ {p : P | p ∈ S ∧ t.1 ≤ p} :=
    { obj x := ⟨x.right.1, x.right.2, leOfHom x.hom⟩
      map f := homOfLE (leOfHom f.right) }
  have : E.Faithful := ⟨fun _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
  have : E.Full := ⟨fun f ↦ ⟨StructuredArrow.homMk (homOfLE (leOfHom f))
    (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩
  have : E.EssSurj := ⟨fun p ↦ ⟨StructuredArrow.mk (Y := (⟨p.1, p.2.1⟩ : S)) (homOfLE p.2.2),
    ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := {}
  exact (isWeaklyContractible_nerve_iff_of_isEquivalence E).2 (h t.1 t.2)

/-- Let `S ⊆ T` be subsets of a partially ordered set. If for every `t` in `T` the elements of `S`
below `t` have a weakly contractible nerve, then `S` has a weakly contractible nerve if and only
if `T` has. -/
theorem isWeaklyContractible_nerve_iff_of_forall_le (hST : S ⊆ T)
    (h : ∀ t ∈ T, IsWeaklyContractible (nerve {p : P | p ∈ S ∧ p ≤ t})) :
    IsWeaklyContractible (nerve S) ↔ IsWeaklyContractible (nerve T) := by
  refine isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences (f := nerveMap
    (inclusion hST))
    (simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible_nerve_costructuredArrow
      _ fun t ↦ ?_)
  let E : CostructuredArrow (inclusion hST) t ⥤ {p : P | p ∈ S ∧ p ≤ t.1} :=
    { obj x := ⟨x.left.1, x.left.2, leOfHom x.hom⟩
      map f := homOfLE (leOfHom f.left) }
  have : E.Faithful := ⟨fun _ ↦ CostructuredArrow.ext _ _ (Subsingleton.elim _ _)⟩
  have : E.Full := ⟨fun f ↦ ⟨CostructuredArrow.homMk (homOfLE (leOfHom f))
    (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩
  have : E.EssSurj := ⟨fun p ↦ ⟨CostructuredArrow.mk (Y := (⟨p.1, p.2.1⟩ : S)) (homOfLE p.2.2),
    ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := {}
  exact (isWeaklyContractible_nerve_iff_of_isEquivalence E).2 (h t.1 t.2)

/-- A partially ordered set with a least element has a weakly contractible nerve. -/
theorem isWeaklyContractible_nerve_of_isLeast {p : P} (h : IsLeast S p) :
    IsWeaklyContractible (nerve S) :=
  isWeaklyContractible_nerve_of_isInitial (c := (⟨p, h.1⟩ : S))
    (Limits.IsInitial.ofUniqueHom (fun x ↦ homOfLE (h.2 x.2)) fun _ _ ↦ Subsingleton.elim _ _)

/-- A partially ordered set with a greatest element has a weakly contractible nerve. -/
theorem isWeaklyContractible_nerve_of_isGreatest {p : P} (h : IsGreatest S p) :
    IsWeaklyContractible (nerve S) :=
  isWeaklyContractible_nerve_of_isTerminal (c := (⟨p, h.1⟩ : S))
    (Limits.IsTerminal.ofUniqueHom (fun x ↦ homOfLE (h.2 x.2)) fun _ _ ↦ Subsingleton.elim _ _)

/-- The nerve of the partially ordered set of nondegenerate simplices of a weakly contractible
nonsingular simplicial set is weakly contractible. -/
theorem isWeaklyContractible_nerve_nonDegenerate {K : SSet.{u}} [K.Nonsingular]
    (h : IsWeaklyContractible K) : IsWeaklyContractible (nerve K.N) := by
  rw [← isCofinal_terminal_iff_isWeaklyContractible] at h ⊢
  have := (isCofinal_nonsingularFaceLastVertex K).comp h
  rwa [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _)] at this

end HigherAlgebra.Nerve
