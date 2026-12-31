module

public import HASpec.Ch03.S02.S03.I007
import HABook.Ch03.S02.S03.I006
import HABook.Ch02.S01.S02.I012
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherAlgebra.Operad.InertActiveFactorization
import HigherAlgebra.Operad.OperadMap
import HigherAlgebra.Operad.TensorFunctor
import HigherAlgebra.Quasicategory.EdgeTransportHomotopy
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import all HigherAlgebra.Operad.MonoidalSubcategory
import all HigherAlgebra.Operad.CompatibleLocalization
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.UniversalColimits

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial Classical

universe u

namespace HABook

variable {I : Type u} {C : I → SSet.{u}} {A B K : SSet.{u}}

/-- Test a transported cone on the unary projections supplied by HA 2.1.2.12. -/
private theorem colimit_iff_projections [A.Quasicategory] [(∏ᶜ C).Quasicategory]
    (P : ∀ i, A ⟶ C i) (hP : categoricalEquivalences (Pi.lift P))
    (c : simplicialRightCone K ⟶ A) :
    IsColimitDiagram c ↔ ∀ i, IsColimitDiagram (c ≫ P i) := by
  rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences hP c, isColimitDiagram_pi_iff]
  apply forall_congr'
  intro i
  exact iff_of_eq (congrArg (fun d : simplicialRightCone K ⟶ C i ↦ IsColimitDiagram d)
    ((Category.assoc c (Pi.lift P) (Pi.π C i)).trans
      (congrArg (fun f ↦ c ≫ f) (Pi.lift_comp_π P i))))

/-- For an active map with one output, transfer joint preservation along the
source product comparison and the homotopy defining its tensor functor. -/
private theorem colimit_of_tensor [A.Quasicategory] [B.Quasicategory]
    [(∏ᶜ C).Quasicategory] (P : ∀ i, A ⟶ C i) (hP : categoricalEquivalences (Pi.lift P))
    (G : (∏ᶜ C) ⟶ B) (L : A ⟶ B) (h : AreHomotopic (Pi.lift P ≫ G) L)
    (joint : ∀ d : simplicialRightCone K ⟶ ∏ᶜ C,
      IsColimitDiagram d → IsColimitDiagram (d ≫ G))
    (c : simplicialRightCone K ⟶ A) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ L) := by
  apply (isColimitDiagram_comp_iff_of_areHomotopic h c).mp
  apply Eq.mp (congrArg (fun d : simplicialRightCone K ⟶ B ↦ IsColimitDiagram d)
    (Category.assoc c (Pi.lift P) G))
  exact joint _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hP c).mpr hc)

/-- HA 3.2.3.7 supplies all coordinates. HA 3.2.3.6 fixes only the others.
The apex of the input cone supplies the unused coordinate. The operadic index
has decidable equality, while the abstract finite family uses classical equality. -/
private theorem preserve_slice_of_total (G : (∏ᶜ C) ⟶ B) (i : I)
    (dec : DecidableEq I) (sep : ∀ (x : ∀ j, (C j) _⦋0⦌) (c : simplicialRightCone K ⟶ C i),
      IsColimitDiagram c → IsColimitDiagram (c ≫
        Pi.lift (fun j ↦ @dite (C i ⟶ C j) (j = i) (dec j i)
          (fun h ↦ eqToHom (congrArg C h.symm)) (fun _ ↦ SSet.const (x j))) ≫ G))
    (x : ∀ j, j ≠ i → (C j) _⦋0⦌) (c : simplicialRightCone K ⟶ C i)
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ Pi.lift (fun j ↦
      @dite (C i ⟶ C j) (j = i) (Classical.propDecidable _)
        (fun h ↦ eqToHom (congrArg C h.symm)) (fun h ↦ SSet.const (x j h))) ≫ G) := by
  let y : ∀ j, (C j) _⦋0⦌ := fun j ↦
    if e : j = i then e.symm ▸ c.app (op ⦋0⦌) (simplicialRightConeVertex K) else x j e
  have eq : (fun j ↦ @dite (C i ⟶ C j) (j = i) (Classical.propDecidable _)
      (fun h ↦ eqToHom (congrArg C h.symm)) (fun h ↦ SSet.const (x j h))) =
      (fun j ↦ @dite (C i ⟶ C j) (j = i) (dec j i)
        (fun h ↦ eqToHom (congrArg C h.symm)) (fun _ ↦ SSet.const (y j))) := by
    funext j
    by_cases h : j = i
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h, y]
  rw [eq]
  exact sep y c hc

open HigherAlgebra HigherAlgebra.Operad HigherAlgebra.Quasicategory
open HigherAlgebra.FinitePointed (ρ IsInert isInert_ρ)
open HigherToposTheory.PresentableFibrations (strictFiber)

variable {O X : SSet.{u}} [O.Quasicategory] [X.Quasicategory]
  {r : O ⟶ FinitePointed.nerve.{u}} {p : X ⟶ O}
  (hr : IsInfinityOperad r) (hp : IsCocartesianFibration p) (hq : IsInfinityOperad (p ≫ r))

include hr hp hq in
/-- The comparison for the specified transports, by HA 2.1.2.12. -/
private theorem sum_equivalence {N : FinitePointed.{u}} {T : O _⦋0⦌}
    {Z : ULift.{u} (Fin N.arity) → O _⦋0⦌} {g : ∀ i, Edge T (Z i)}
    (hs : IsDirectSum r Z T g) {F : ∀ i, strictFiber p T ⟶ strictFiber p (Z i)}
    (hF : ∀ i, ∃ H, IsEdgeTransport p (g i) (F i) H) :
    categoricalEquivalences (Pi.lift F) :=
  (operadCocartesianCriterion O r hr X p hp).1.mp hq N T hs.1 Z g
    (fun i ↦ ⟨(hs.2 i).1, isInert_ρ N i, (hs.2 i).2⟩) F fun i ↦
      (hF i).imp fun _ ⟨h₀, h₁, h, hc⟩ ↦ ⟨h₀, h₁, h, hc⟩

include hr hp hq in
/-- Complete the given projection to a full family, retaining its actual cylinder. -/
private theorem colimit_projection {N : FinitePointed.{u}} {T U : O _⦋0⦌}
    {f : Edge T U} {i : ULift.{u} (Fin N.arity)} (hf : IsCocartesianLift r f (ρ N i))
    {G : strictFiber p T ⟶ strictFiber p U} (hG : ∃ H, IsEdgeTransport p f G H)
    (c : simplicialRightCone K ⟶ strictFiber p T) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ G) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have family (j : ULift.{u} (Fin N.arity)) :
      ∃ (Z : O _⦋0⦌) (g : Edge T Z) (F : strictFiber p T ⟶ strictFiber p Z),
        IsCocartesianLift r g (ρ N j) ∧ (∃ H, IsEdgeTransport p g F H) ∧
          (j = i → IsColimitDiagram (c ≫ F) → IsColimitDiagram (c ≫ G)) := by
    by_cases e : j = i
    · subst j
      exact ⟨U, f, G, hf, hG, fun _ h ↦ h⟩
    obtain ⟨Z, g, hg⟩ := hr.1 N _ _ (isInert_ρ N j) T hf.1.source
    obtain ⟨F, hF⟩ := exists_isEdgeTransport hp g
    exact ⟨Z, g, F, hg, hF, fun h ↦ (e h).elim⟩
  choose Z g F hg hF h using family
  have hs : IsDirectSum r Z T g := ⟨hf.1.source, hg⟩
  have : (∏ᶜ fun j ↦ strictFiber p (Z j)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  exact h i rfl ((colimit_iff_projections F (sum_equivalence hr hp hq hs hF) c).mp hc i)

include hr hp hq in
/-- An inert transport is a projection onto the selected factors. -/
private theorem colimit_inert {M N : FinitePointed.{u}} {a : M ⟶ N} (ha : IsInert a)
    {T U : O _⦋0⦌} {f : Edge T U} (hf : IsCocartesianLift r f a)
    {G : strictFiber p T ⟶ strictFiber p U} (hG : ∃ H, IsEdgeTransport p f G H)
    (c : simplicialRightCone K ⟶ strictFiber p T) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ G) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : InnerFibration r := (innerFibration_nerve_iff_quasicategory r).2 ‹_›
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨Z, g, -, hs⟩ := hr.1.exists_isDirectSum hf.1.target
  choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
  have : (∏ᶜ fun i ↦ strictFiber p (Z i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  refine (colimit_iff_projections F (sum_equivalence hr hp hq hs hF) (c ≫ G)).mpr fun i ↦ ?_
  obtain ⟨j, hj⟩ := exists_comp_ρ_eq ha i
  obtain ⟨e, ⟨σ⟩⟩ := exists_compStruct f (g i)
  have he : IsCocartesianLift r e (ρ M j) :=
    ⟨hj ▸ hf.1.comp σ (hs.2 i).1, (isCocartesianEdge_iff_of_compStruct σ hf.2).mp (hs.2 i).2⟩
  apply Eq.mpr (congrArg (fun d : simplicialRightCone K ⟶ strictFiber p (Z i) ↦
    IsColimitDiagram d) (Category.assoc c G (F i)))
  exact colimit_projection hr hp hq he (hG.choose_spec.exists_comp σ (hF i).choose_spec) c hc

include hr hp hq in
/-- Remove the inert leg of a specified factorization, comparing the composite
transport with the cylinder originally supplied for the long edge. -/
private theorem colimit_after_inert {M N : FinitePointed.{u}} {a : M ⟶ N} (ha : IsInert a)
    {T S U : O _⦋0⦌} {e : Edge T S} {k : Edge S U} {f : Edge T U}
    (τ : Edge.CompStruct e k f) (he : IsCocartesianLift r e a)
    (hk : ∀ (L : strictFiber p S ⟶ strictFiber p U), (∃ H, IsEdgeTransport p k L H) →
      ∀ d : simplicialRightCone K ⟶ strictFiber p S,
        IsColimitDiagram d → IsColimitDiagram (d ≫ L))
    {G : strictFiber p T ⟶ strictFiber p U} (hG : ∃ H, IsEdgeTransport p f G H)
    (c : simplicialRightCone K ⟶ strictFiber p T) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ G) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨A, hA⟩ := exists_isEdgeTransport hp e
  obtain ⟨L, hL⟩ := exists_isEdgeTransport hp k
  obtain ⟨_, hAL⟩ := hA.choose_spec.exists_comp τ hL.choose_spec
  apply (isColimitDiagram_comp_iff_of_areHomotopic (hAL.areHomotopic hp hG.choose_spec) c).mp
  apply Eq.mp (congrArg (fun d : simplicialRightCone K ⟶ strictFiber p U ↦
    IsColimitDiagram d) (Category.assoc c A L))
  exact hk L hL _ (colimit_inert hr hp hq ha he hA c hc)

include hr hp hq in
/-- Reduce an arbitrary transport to fold maps. Projecting the active leg onto
one output may discard inputs, so factor the projected composite once more. -/
private theorem colimit_of_folds
    (fold : ∀ (N : FinitePointed.{u}) (T U : O _⦋0⦌) (f : Edge T U),
      EdgeOver r f N.allToOne → ∀ (L : strictFiber p T ⟶ strictFiber p U),
      (∃ H, IsEdgeTransport p f L H) → ∀ d : simplicialRightCone K ⟶ strictFiber p T,
        IsColimitDiagram d → IsColimitDiagram (d ≫ L))
    {T U : O _⦋0⦌} {f : Edge T U} {G : strictFiber p T ⟶ strictFiber p U}
    (hG : ∃ H, IsEdgeTransport p f G H)
    (c : simplicialRightCone K ⟶ strictFiber p T) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ G) := by
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  obtain ⟨S, e, k, ⟨τ⟩, ⟨_, _, _, ha, he⟩, _, _, _, hk, -⟩ :=
    IsStableUnderOperations.exists_factorization hr.1 f
  refine colimit_after_inert hr hp hq ha τ he ?_ hG c hc
  intro L hL d hd
  obtain ⟨Z, g, hZ, hs⟩ := hr.1.exists_isDirectSum hk.target
  choose F hF using fun i ↦ exists_isEdgeTransport hp (g i)
  have : (∏ᶜ fun i ↦ strictFiber p (Z i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  refine (colimit_iff_projections F (sum_equivalence hr hp hq hs hF) (d ≫ L)).mpr fun i ↦ ?_
  obtain ⟨b, ⟨σ⟩⟩ := exists_compStruct k (g i)
  have hb := hL.choose_spec.exists_comp σ (hF i).choose_spec
  obtain ⟨V, v, w, _, N, _, ⟨δ⟩, hv, hv', hw⟩ := Operad.exists_factorization hr.1 b (hZ i)
  apply Eq.mpr (congrArg (fun t : simplicialRightCone K ⟶ strictFiber p (Z i) ↦
    IsColimitDiagram t) (Category.assoc d L (F i)))
  exact colimit_after_inert hr hp hq hv δ hv' (fold N V _ w hw) hb d hd

/-- Higher Algebra, Lemma 3.2.3.7. Every operadic transport preserves the given
sifted colimits under separate preservation by the tensor functors. -/
public theorem siftedColimitPreservationOfOperadicTransports :
    HASpec.siftedColimitPreservationOfOperadicTransports.{u} := by
  intro O X _ _ r p hr hp hq fiber isSum multimorphism induced isTensor sliceMap compatible
    K hK compat T U f G hG c hc
  have hr' : IsInfinityOperad r := hr
  have hq' : IsInfinityOperad (p ≫ r) := hq
  have := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have qf := quasicategory_strictFiber (p := p)
  have hG' : ∃ H, IsEdgeTransport p f G H :=
    by
      obtain ⟨H, h₀, h₁, h, hco⟩ := hG
      exact ⟨H, h₀, h₁, h, hco⟩
  refine colimit_of_folds hr' hp hq' ?_ hG' c hc
  intro N S V k hk L hL d hd
  obtain ⟨Z, g, hZ, hs⟩ := hr'.1.exists_isDirectSum hk.source
  have : (∏ᶜ fun i ↦ strictFiber p (Z i)).Quasicategory :=
    quasicategory_pi_of_factors fun _ ↦ inferInstance
  obtain ⟨D, hD⟩ := hr'.exists_isTensorFunctor hp hq' hs k
  obtain ⟨F, B, hF, hB, e⟩ := hD
  have sep := compat.2 N Z S V g k D hs hk
    ⟨F, B, fun i ↦ (hF i).imp fun _ ⟨h₀, h₁, h, hco⟩ ↦ ⟨h₀, h₁, h, hco⟩,
      hB.imp fun _ ⟨h₀, h₁, h, hco⟩ ↦ ⟨h₀, h₁, h, hco⟩, e⟩
  refine colimit_of_tensor F (sum_equivalence hr' hp hq' hs hF) D L
    (e.trans (hB.choose_spec.areHomotopic hp hL.choose_spec)) ?_ d hd
  exact jointPreservationOfSiftedColimits K hK _ (fun i ↦ strictFiber p (Z i)) _ D
    (fun i ↦ compat.1 _ (hZ i)) (compat.1 _ hk.target)
    (fun i ↦ preserve_slice_of_total D i inferInstance (sep i))

end HABook
