module

public import HASpec.Ch01.S01.S03.I003
import HigherAlgebra.Stable.FullSubcategory

public section

open HigherToposTheory HigherAlgebra.Stable

universe u

namespace HABook

/-- Higher Algebra, Lemma 1.1.3.3. A full subcategory of a stable quasicategory that is closed under
cofibers and loop objects is closed under fibers. If it has an object, then it contains a zero
object and is stable. -/
theorem subcategoryStable : HASpec.subcategoryStable.{u} := by
  intro C _ P hC
  simp only [mem_fullSubcategory_obj_zero]
  intro hc _ hl
  have hf : IsClosedUnderFibers P := IsClosedUnderCofibers.isClosedUnderFibers hC hc hl
  have hz := IsClosedUnderCofibers.exists_isZero hC hc
  exact ⟨hf, ⟨fun h => ⟨hz h, hf, hc⟩, fun ⟨⟨z, _, h⟩, _⟩ => ⟨z, h⟩⟩,
    fun h => ⟨fullSubcategory_quasicategory P,
      IsStable.fullSubcategory_of_isClosed hC (hz h) hf hc⟩⟩

end HABook
