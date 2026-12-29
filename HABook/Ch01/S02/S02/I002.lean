module

public import HASpec.Ch01.S02.S02.I002
import HigherAlgebra.GappedObjects.Basic

public section

open HigherAlgebra.GappedObjects

universe u

namespace HABook

/-- Higher Algebra, Definition 1.2.2.2. The two printed conditions define the same functors as the
description by cofiber squares, it is enough to test strict inequalities, pullback squares can be
used in the stable case, and these functors form a quasicategory that is compatible with
restriction. -/
theorem gapComplexes : HASpec.gapComplexes.{u} := by
  intro C _ _ I _
  exact ⟨fun _ _ => Iff.rfl,
    fun F => (isGapped_iff_isCofiberSequence F).trans <| forall₅_congr fun _ _ _ _ _ =>
      HigherAlgebra.Pointed.isCofiberSequence_iff_isCofiberSquare _,
    isGapped_iff_of_lt,
    fun h => isGapped_iff_isPullbackSquare (.of_isStableQuasicategory h),
    fun _ _ h hF => IsGapped.of_areHomotopic hF h,
    fun _ => range_le_gapped_iff, quasicategory_gapped, fun _ _ f _ hF => IsGapped.map hF f⟩

end HABook
