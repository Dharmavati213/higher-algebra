module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Regrading of chain complexes and homology

Mathlib's equivalence `ChainComplex.cochainComplexEquivalence` between chain complexes and cochain
complexes indexed by the integers replaces the degree `n` by `-n`. This file shows that both
functors of the equivalence preserve acyclic complexes and quasi-isomorphisms, and that homotopy
equivalences of cochain complexes give homotopy equivalences of chain complexes.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HigherAlgebra.Homology

section Restriction

variable {A : Type*} [Category* A] [HasZeroMorphisms A] {ι ι' : Type*} {c : ComplexShape ι}
  {c' : ComplexShape ι'} (e : c.Embedding c') [e.IsRelIff] {K L : HomologicalComplex A c'}

/-- Restriction along an embedding of complex shapes preserves exactness at `j`, if the embedding
is compatible with the previous index `i` and the next index `k`. -/
theorem exactAt_restriction [CategoryWithHomology A] (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k) (hi' : c'.prev (e.f j) = e.f i) (hk' : c'.next (e.f j) = e.f k)
    (h : K.ExactAt (e.f j)) : (K.restriction e).ExactAt j := by
  rw [HomologicalComplex.exactAt_iff' _ _ _ _ hi' hk'] at h
  rw [HomologicalComplex.exactAt_iff' _ i j k hi hk]
  exact h

/-- Restriction along an embedding of complex shapes preserves quasi-isomorphisms at `j`, if the
embedding is compatible with the previous index `i` and the next index `k`. -/
theorem quasiIsoAt_restrictionMap [CategoryWithHomology A] (g : K ⟶ L) (i j k : ι)
    (hi : c.prev j = i) (hk : c.next j = k) (hi' : c'.prev (e.f j) = e.f i)
    (hk' : c'.next (e.f j) = e.f k) (h : QuasiIsoAt g (e.f j)) :
    QuasiIsoAt (HomologicalComplex.restrictionMap g e) j := by
  rw [quasiIsoAt_iff' _ _ _ _ hi' hk'] at h
  rw [quasiIsoAt_iff' _ i j k hi hk]
  exact h

end Restriction

variable {A : Type*} [Category* A]

section Homology

variable [HasZeroMorphisms A] [CategoryWithHomology A]

/-- The cochain complex attached to an acyclic chain complex is acyclic. -/
theorem acyclic_cochainComplex {M : ChainComplex A ℤ} (h : M.Acyclic) :
    ((ChainComplex.cochainComplexEquivalence A).functor.obj M).Acyclic := fun n =>
  exactAt_restriction ComplexShape.embeddingUpIntDownInt (n - 1) n (n + 1) (by simp) (by simp)
    (by simp; lia) (by simp; lia) (h _)

/-- The chain complex attached to an acyclic cochain complex is acyclic. -/
theorem acyclic_chainComplex {K : CochainComplex A ℤ} (h : K.Acyclic) :
    ((ChainComplex.cochainComplexEquivalence A).inverse.obj K).Acyclic := fun n =>
  exactAt_restriction ComplexShape.embeddingDownIntUpInt (n + 1) n (n - 1) (by simp) (by simp)
    (by simp; lia) (by simp; lia) (h _)

/-- The equivalence from chain complexes to cochain complexes preserves quasi-isomorphisms. -/
instance quasiIso_cochainComplex_map {M N : ChainComplex A ℤ} (g : M ⟶ N) [hg : QuasiIso g] :
    QuasiIso ((ChainComplex.cochainComplexEquivalence A).functor.map g) :=
  (quasiIso_iff _).2 fun n => quasiIsoAt_restrictionMap ComplexShape.embeddingUpIntDownInt g
    (n - 1) n (n + 1) (by simp) (by simp) (by simp; lia) (by simp; lia) (hg.quasiIsoAt _)

/-- The equivalence from cochain complexes to chain complexes preserves quasi-isomorphisms. -/
instance quasiIso_chainComplex_map {K L : CochainComplex A ℤ} (g : K ⟶ L) [hg : QuasiIso g] :
    QuasiIso ((ChainComplex.cochainComplexEquivalence A).inverse.map g) :=
  (quasiIso_iff _).2 fun n => quasiIsoAt_restrictionMap ComplexShape.embeddingDownIntUpInt g
    (n + 1) n (n - 1) (by simp) (by simp) (by simp; lia) (by simp; lia) (hg.quasiIsoAt _)

end Homology

section Homotopy

variable [Preadditive A]

/-- A homotopy between maps of cochain complexes, regraded to chain complexes. -/
@[expose] def homotopyChainComplex {K L : CochainComplex A ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    Homotopy ((ChainComplex.cochainComplexEquivalence A).inverse.map f)
      ((ChainComplex.cochainComplexEquivalence A).inverse.map g) where
  hom i j := h.hom (-i) (-j)
  zero i j hij := h.zero _ _ fun hij' => hij (by simp at hij' ⊢; lia)
  comm n := by
    let E := ChainComplex.cochainComplexEquivalence A
    let k (i j : ℤ) : (E.inverse.obj K).X i ⟶ (E.inverse.obj L).X j := h.hom (-i) (-j)
    refine (h.comm (-n)).trans (congrArg (· + g.f (-n)) (congrArg₂ (· + ·) ?_ ?_))
    · exact (dNext_eq _ (show (ComplexShape.up ℤ).Rel (-n) (-(n - 1)) by simp; lia)).trans
        (dNext_eq k (show (ComplexShape.down ℤ).Rel n (n - 1) by simp)).symm
    · exact (prevD_eq _ (show (ComplexShape.up ℤ).Rel (-(n + 1)) (-n) by simp)).trans
        (prevD_eq k (show (ComplexShape.down ℤ).Rel (n + 1) n by simp)).symm

/-- A map of chain complexes is part of a homotopy equivalence if the attached map of cochain
complexes is. -/
theorem exists_homotopyEquiv_of_cochainComplex {M N : ChainComplex A ℤ} (f : M ⟶ N)
    (e : HomotopyEquiv ((ChainComplex.cochainComplexEquivalence A).functor.obj M)
      ((ChainComplex.cochainComplexEquivalence A).functor.obj N))
    (he : e.hom = (ChainComplex.cochainComplexEquivalence A).functor.map f) :
    ∃ h : HomotopyEquiv M N, h.hom = f := by
  let E := ChainComplex.cochainComplexEquivalence A
  let e' : HomotopyEquiv (E.inverse.obj (E.functor.obj M)) (E.inverse.obj (E.functor.obj N)) :=
    { hom := E.inverse.map e.hom
      inv := E.inverse.map e.inv
      homotopyHomInvId := ((Homotopy.ofEq (E.inverse.map_comp _ _).symm).trans
        (homotopyChainComplex e.homotopyHomInvId)).trans (Homotopy.ofEq (E.inverse.map_id _))
      homotopyInvHomId := ((Homotopy.ofEq (E.inverse.map_comp _ _).symm).trans
        (homotopyChainComplex e.homotopyInvHomId)).trans (Homotopy.ofEq (E.inverse.map_id _)) }
  refine ⟨((HomotopyEquiv.ofIso (E.unitIso.app M)).trans e').trans
    (HomotopyEquiv.ofIso (E.unitIso.app N).symm), ?_⟩
  change (E.unitIso.hom.app M ≫ E.inverse.map e.hom) ≫ E.unitIso.inv.app N = f
  rw [he]
  refine (congrArg (· ≫ E.unitIso.inv.app N) (E.unitIso.hom.naturality f).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (E.unitIso.hom_inv_id_app N)).trans
    (Category.comp_id f))

end Homotopy

end HigherAlgebra.Homology
