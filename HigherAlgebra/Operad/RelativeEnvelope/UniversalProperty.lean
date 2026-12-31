module

public import HigherAlgebra.Operad.RelativeEnvelope.Basic
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Operad.DiagramOperad
import HigherAlgebra.Operad.RelativeEnvelope.Inclusion
import HigherAlgebra.Quasicategory.CocartesianRestriction
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
For an object given by an active arrow out of `p x`, the arrow from the identity of
`p x` in the envelope gives the final object used in the pointwise relative left Kan
extension in HA 2.2.4.9. We compute that extension on families by coCartesian transport
along these arrows. Comparing lifts gives the two inverse laws directly, without
invoking the general relative Kan extension theorem.
-/

open CategoryTheory HigherAlgebra.Quasicategory MonoidalClosed SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration isCocartesianEdge_iff_shared)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad.RelativeEnvelope

/-- HA 2.2.4.9: restriction along the inclusion of identity arrows identifies the
coCartesian-edge-preserving functors out of the envelope with the algebra maps. -/
public theorem exists_monoidalRestriction
    {O C D : SSet.{u}} [O.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {s : C ⟶ FinitePointed.nerve.{u}}
    {p : C ⟶ O} {q : D ⟶ O} (hr : HasInertLifts r) (hp : IsOperadMap s r p)
    (hq : IsCocartesianFibration q)
    (hproj : IsCocartesianFibration (proj r p))
    (test : ∀ e, IsCocartesianEdge (proj r p) e ↔ IsInertEdge s (e ≫ source r p)) :
    let P (f : C ⟶ D) := IsOperadMap s (q ≫ r) f
    let Q (f : obj r p ⟶ D) := ∀ e, IsCocartesianEdge (proj r p) e → IsCocartesianEdge q (e ≫ f)
    ∃ i : C ⟶ obj r p, i ≫ source r p = 𝟙 C ∧
      i ≫ arrows r p ≫ (activeArrows r).ι = p ≫ curry (snd (Δ[1] : SSet.{u}) O) ∧
      i ≫ proj r p = p ∧ IsOperadMap s (proj r p ≫ r) i ∧
      ∃ R : (mapsOverSubcomplex (proj r p) q Q : SSet.{u}) ⟶ (mapsOverSubcomplex p q P : SSet.{u}),
        R ≫ mapsOverInclusion p q P = mapsOverInclusion (proj r p) q Q ≫ (pre i).app D ∧
        categoricalEquivalences R := by
  intro P Q
  obtain ⟨i, H, hi, harrows, hip, hsource, hfix⟩ := exists_inclusion_homotopy r p
  have hpr : p ≫ r = s := hp.1
  have hp' : IsOperadMap (p ≫ r) r p := by rwa [hpr]
  have hiop : IsOperadMap s (proj r p ≫ r) i := by
    rw [← hpr]
    apply (isOperadMap_iff_isCocartesianEdge hr hproj hp' hip).2
    intro e he
    apply (test (e ≫ i)).2
    rwa [Category.assoc, hi, Category.comp_id, ← hpr]
  have hH (x : (obj r p) _⦋0⦌) :
      IsInertEdge s ((lift (SSet.const x) (𝟙 _) ≫ H.h) ≫ source r p) := by
    have hc : IsCocartesianEdge (proj r p) (SSet.const x) := by
      let : InnerFibration (proj r p) :=
        ((HigherToposTheory.isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hproj).1
      apply (isCocartesianEdge_iff_shared _ _).2
      apply LeanFormalizations.Quasicategories.isCocartesianEdge_const
    rw [Category.assoc, hsource, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
    exact (test (SSet.const x)).1 hc
  refine ⟨i, hi, harrows, hip, hiop, ?_⟩
  refine exists_categoricalEquivalence_cocartesianRestriction hq i (source r p) hip hi H hfix
    (IsInertEdge s) hH P Q ?_ ?_
  · intro f hf
    change IsOperadMap s (q ≫ r) f ↔ ∀ e, IsInertEdge s e → IsCocartesianEdge q (e ≫ f)
    rw [← hpr]
    exact isOperadMap_iff_isCocartesianEdge hr hq hp' hf
  · intro f _
    change (∀ e, IsCocartesianEdge (proj r p) e → IsCocartesianEdge q (e ≫ f)) ↔
      ∀ e, IsInertEdge s (e ≫ source r p) → IsCocartesianEdge q (e ≫ f)
    simp only [test]

end HigherAlgebra.Operad.RelativeEnvelope
