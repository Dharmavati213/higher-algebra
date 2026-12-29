module

public import HASpec.Ch01.S02.S04.I016
import HigherAlgebra.Topology.SortedTuples

public section

namespace HABook

/-- Higher Algebra, Lemma 1.2.4.16. -/
theorem orderedSequencesContractible : HASpec.orderedSequencesContractible := fun _ _ hS hn ↦
  HigherAlgebra.Topology.contractibleSpace_monotone_tuples zero_le_one
    (hS.trans Set.Ioo_subset_Icc_self) hn

end HABook
