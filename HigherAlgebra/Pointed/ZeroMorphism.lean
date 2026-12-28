module

public import LeanFormalizations.Quasicategories.WeakContractibility
public import LeanFormalizations.Quasicategories.ZeroEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# The zero morphism

Mapping spaces into a final vertex and out of an initial vertex of a simplicial set are weakly
contractible. For a zero vertex the product of the two is weakly contractible as well. In a
quasicategory all edges that factor through a given zero vertex represent one morphism of the
homotopy category.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories SSet.HomotopyCategory
open HigherToposTheory.SimplicialMap (isHInitial_iff_isInitial isHFinal_iff_isFinal)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.Pointed

private theorem isWeaklyContractible_of_rlp {K : SSet.{u}}
    (h : SSet.modelCategoryQuillen.I.rlp (terminal.from K)) : IsWeaklyContractible K := by
  rw [← SSet.rlp_monomorphisms] at h
  have : K.KanComplex := by
    change HomotopicalAlgebra.Fibration (terminal.from K)
    rw [SSet.modelCategoryQuillen.fibration_iff]
    exact antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h
  exact (isWeaklyContractible_iff_rlp_monomorphisms K).2 h

private theorem rlp_tensor {K L : SSet.{u}}
    (hK : SSet.modelCategoryQuillen.I.rlp (terminal.from K))
    (hL : SSet.modelCategoryQuillen.I.rlp (terminal.from L)) :
    SSet.modelCategoryQuillen.I.rlp (terminal.from (K ⊗ L)) := by
  intro A B i hi
  refine ⟨fun {f g} _ => ?_⟩
  have := hK i hi
  have := hL i hi
  have sK : CommSq (f ≫ fst K L) i (terminal.from K) (terminal.from B) := ⟨Subsingleton.elim _ _⟩
  have sL : CommSq (f ≫ snd K L) i (terminal.from L) (terminal.from B) := ⟨Subsingleton.elim _ _⟩
  exact CommSq.HasLift.mk' ⟨lift sK.lift sL.lift, by ext1 <;> simp, Subsingleton.elim _ _⟩

variable {C : SSet.{u}}

/-- The mapping space into a final vertex is weakly contractible. -/
theorem isWeaklyContractible_rightMappingSpace_of_isFinal (x : C _⦋0⦌) {z : C _⦋0⦌}
    (hz : IsFinal C z) : IsWeaklyContractible (rightMappingSpace x z) :=
  isWeaklyContractible_of_rlp (rightMappingSpace_terminal_rlp_of_isFinal x z hz)

/-- The mapping space out of an initial vertex is weakly contractible. -/
theorem isWeaklyContractible_rightMappingSpace_of_isInitial {z : C _⦋0⦌} (hz : IsInitial C z)
    (y : C _⦋0⦌) : IsWeaklyContractible (rightMappingSpace z y) :=
  isWeaklyContractible_of_rlp (rightMappingSpace_terminal_rlp_of_isInitial z y hz)

/-- The space of pairs of maps through a zero vertex is weakly contractible. -/
theorem isWeaklyContractible_rightMappingSpace_tensor {z : C _⦋0⦌} (hz : IsZero C z)
    (x y : C _⦋0⦌) : IsWeaklyContractible (rightMappingSpace x z ⊗ rightMappingSpace z y) :=
  isWeaklyContractible_of_rlp (rlp_tensor (rightMappingSpace_terminal_rlp_of_isFinal x z hz.2)
    (rightMappingSpace_terminal_rlp_of_isInitial z y hz.1))

/-- All factorizations through a zero vertex represent one morphism in the homotopy category. -/
theorem existsUnique_zeroMorphism [C.Quasicategory] {z : C _⦋0⦌} (hz : IsZero C z)
    (x y : C _⦋0⦌) : ∃! f : mk x ⟶ mk y, ∀ t : ZeroEdgeFactorization x z y,
      homMk t.edge = f ∧ homMk t.toZero ≫ homMk t.fromZero = f := by
  obtain ⟨a⟩ := ((isHInitial_iff_isInitial z).2 hz.1).isInitial_homotopyCategory
  obtain ⟨b⟩ := ((isHFinal_iff_isFinal z).2 hz.2).isTerminal_homotopyCategory
  have h (t : ZeroEdgeFactorization x z y) :
      homMk t.toZero ≫ homMk t.fromZero = b.from (mk x) ≫ a.to (mk y) :=
    congrArg₂ (· ≫ ·) (b.hom_ext _ _) (a.hom_ext _ _)
  refine ⟨b.from (mk x) ≫ a.to (mk y), fun t => ⟨(homMk_comp_homMk t.triangle).symm.trans (h t),
    h t⟩, fun g hg => ?_⟩
  exact (hg (zeroEdgeFactorization hz x y)).2.symm.trans (h _)

end HigherAlgebra.Pointed
