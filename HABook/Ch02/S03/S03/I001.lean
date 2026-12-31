module

public import HASpec.Ch02.S03.S03.I001
import HigherAlgebra.Operad.Assembly
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure

public section

open CategoryTheory HigherAlgebra.Operad MonoidalClosed
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence)

universe u

namespace HABook

/-- Higher Algebra, Definition 2.3.3.1. The identity assembles an ∞-operad
to itself, and two assemblies of the same generalized ∞-operad are equivalent. -/
theorem operadAssembly : HASpec.operadAssembly.{u} := by
  constructor
  · intro X _ p _
    refine ⟨IsOperadMap.id p, fun Z _ r _ ↦ ⟨𝟙 _, ?_, IsCategoricalEquivalence.id _⟩⟩
    rw [Category.id_comp, pre_id, NatTrans.id_app, ← Category.assoc]
    exact (Category.comp_id _).symm
  · intro X Y Z _ _ _ p q r _ hq hr γ δ hγ hδ
    exact exists_equivalence_of_algebraRestrictions (p := p) (q := q) (r := r)
      (γ := γ) (δ := δ) hγ.1 hδ.1 (hγ.2 Y q hq) (hγ.2 Z r hr) (hδ.2 Y q hq) (hδ.2 Z r hr)

end HABook
