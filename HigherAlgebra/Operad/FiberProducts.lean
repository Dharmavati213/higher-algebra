module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherAlgebra.Quasicategory.FiberProducts
public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import HigherAlgebra.Quasicategory.CategoricalFibrationNerve
import HigherToposTheory.Chapter5.AccessibleProducts

/-!
# Fibers of ∞-operads

Let `p : X ⟶ N(Fin∗)` be a map from a quasicategory to the nerve of the category of finite pointed
sets.

If inert morphisms have coCartesian lifts, then `p` is a categorical fibration, because isomorphisms
are inert.

Suppose in addition that `p` satisfies the condition on mapping spaces. For every `N` choose
transports `F i` from the fiber over `N` to the fiber over `⟨1⟩` along the morphisms `ρ N i`. The
map with the components `F i` from the fiber over `N` to a power of the fiber over `⟨1⟩` is fully
faithful. The condition `HasSegalObjects p` holds if and only if these maps are categorical
equivalences. It makes no difference whether this is asked for one choice of the transports or for
all choices.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open HigherToposTheory (SimplicialMap.IsEssentiallySurjective SimplicialMap.IsFullyFaithful)
open HigherToposTheory.SimplicialMap
  (isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse
  categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse rightMappingSpaceMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {X : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}

/-- Isomorphisms of finite pointed sets are inert. -/
private theorem isInert_of_isIso {M N : FinitePointed.{u}} (f : M ⟶ N) [IsIso f] : IsInert f :=
  fun i ↦ ⟨(inv f).toFun (some i), congrArg (fun k : N ⟶ N ↦ k.toFun (some i)) (IsIso.inv_hom_id f),
    fun z hz ↦ (congrArg (fun k : M ⟶ M ↦ k.toFun z) (IsIso.hom_inv_id f)).symm.trans
      (congrArg (inv f).toFun hz)⟩

variable [X.Quasicategory]

/-- If inert morphisms have coCartesian lifts, then `p` is a categorical fibration. -/
theorem HasInertLifts.categoricalFibrations (h : HasInertLifts p) : categoricalFibrations p :=
  categoricalFibrations_of_exists_isCocartesianLift fun M N f _ ↦ h M N f (isInert_of_isIso f)

/-- Every ∞-operad is a categorical fibration. -/
theorem IsInfinityOperad.categoricalFibrations (h : IsInfinityOperad p) : categoricalFibrations p :=
  h.1.categoricalFibrations

section

variable {N : FinitePointed.{u}}
  {F : ULift.{u} (Fin N.arity) → (nerveFiber p N ⟶ nerveFiber p (FinitePointed.obj 1))}

omit [X.Quasicategory] in
private theorem isFiberTransport_lift_π (hF : ∀ i, IsFiberTransport p (ρ N i) (F i)) (i) :
    IsFiberTransport p (ρ N i) (Pi.lift F ≫ Pi.π _ i) := by
  rw [Limits.Pi.lift_comp_π]
  exact hF i

private theorem hasSimplicialHomotopyInverse_map_lift (h₂ : HasSegalMappingSpaces p)
    (hF : ∀ i, IsFiberTransport p (ρ N i) (F i)) (x y : (nerveFiber p N) _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap (Pi.lift F) x y) :=
  hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isFiberTransport (h₂ N N (𝟙 N))
    (isFiberTransport_lift_π hF) x y

private theorem quasicategory_pi_nerveFiber :
    (∏ᶜ fun _ : ULift.{u} (Fin N.arity) ↦ nerveFiber p (FinitePointed.obj 1)).Quasicategory :=
  HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance

/-- If mapping spaces decompose along the morphisms `ρ N i`, then the map from the fiber over `N` to
the power of the fiber over `⟨1⟩` given by transports along these morphisms is fully faithful. -/
theorem HasSegalMappingSpaces.isFullyFaithful_lift (h₂ : HasSegalMappingSpaces p)
    (hF : ∀ i, IsFiberTransport p (ρ N i) (F i)) : SimplicialMap.IsFullyFaithful (Pi.lift F) := by
  have := quasicategory_pi_nerveFiber (p := p) (N := N)
  apply (isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  exact hasSimplicialHomotopyInverse_map_lift h₂ hF

/-- If objects over `⟨1⟩` are the targets of coCartesian lifts of the morphisms `ρ N i` with a
common source, then the map from the fiber over `N` to the power of the fiber over `⟨1⟩` given by
transports along these morphisms is essentially surjective. -/
theorem HasSegalObjects.isEssentiallySurjective_lift (h₃ : HasSegalObjects p)
    (hF : ∀ i, IsFiberTransport p (ρ N i) (F i)) :
    SimplicialMap.IsEssentiallySurjective (Pi.lift F) :=
  (essSurj_mapHomotopyCategory_iff_of_isFiberTransport (isFiberTransport_lift_π hF)).2 (h₃ N)

/-- For transports `F i` along the morphisms `ρ N i`, the map `Pi.lift F` is a categorical
equivalence if and only if the condition `HasSegalObjects p` holds over `N`. -/
private theorem categoricalEquivalences_lift_iff (h₂ : HasSegalMappingSpaces p)
    (hF : ∀ i, IsFiberTransport p (ρ N i) (F i)) :
    categoricalEquivalences (Pi.lift F) ↔ ∀ z : ULift.{u} (Fin N.arity) → X _⦋0⦌,
      (∀ i, p.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (FinitePointed.obj 1)) →
      ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)), p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N ∧
        ∀ i, IsCocartesianLift p (e i) (ρ N i) := by
  have := quasicategory_pi_nerveFiber (p := p) (N := N)
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse,
    essSurj_mapHomotopyCategory_iff_of_isFiberTransport (isFiberTransport_lift_π hF)]
  exact and_iff_left (hasSimplicialHomotopyInverse_map_lift h₂ hF)

end

/-- There are transports along all morphisms `ρ N i`. -/
theorem HasInertLifts.exists_isFiberTransport (h₁ : HasInertLifts p) (N : FinitePointed.{u}) :
    ∃ F : ULift.{u} (Fin N.arity) → (nerveFiber p N ⟶ nerveFiber p (FinitePointed.obj 1)),
      ∀ i, IsFiberTransport p (ρ N i) (F i) := by
  choose F hF using fun i ↦ h₁.exists_fiber_transport (ρ N i) (FinitePointed.isInert_ρ N i)
  exact ⟨F, hF⟩

/-- Suppose that `p` satisfies the first two conditions of an ∞-operad. The third condition holds if
and only if, for all transports along the morphisms `ρ N i`, the map from the fiber over `N` to the
power of the fiber over `⟨1⟩` is a categorical equivalence. -/
theorem hasSegalObjects_iff_forall_categoricalEquivalences (h₁ : HasInertLifts p)
    (h₂ : HasSegalMappingSpaces p) :
    HasSegalObjects p ↔ ∀ (N : FinitePointed.{u})
      (F : ULift.{u} (Fin N.arity) → (nerveFiber p N ⟶ nerveFiber p (FinitePointed.obj 1))),
      (∀ i, IsFiberTransport p (ρ N i) (F i)) → categoricalEquivalences (Pi.lift F) := by
  refine ⟨fun h₃ N F hF ↦ (categoricalEquivalences_lift_iff h₂ hF).2 (h₃ N), fun h N ↦ ?_⟩
  obtain ⟨F, hF⟩ := h₁.exists_isFiberTransport N
  exact (categoricalEquivalences_lift_iff h₂ hF).1 (h N F hF)

/-- Suppose that `p` satisfies the first two conditions of an ∞-operad. The third condition holds if
and only if, for some transports along the morphisms `ρ N i` in each degree `N`, the map from the
fiber over `N` to the power of the fiber over `⟨1⟩` is a categorical equivalence. -/
theorem hasSegalObjects_iff_exists_categoricalEquivalences (h₁ : HasInertLifts p)
    (h₂ : HasSegalMappingSpaces p) :
    HasSegalObjects p ↔ ∀ N : FinitePointed.{u},
      ∃ F : ULift.{u} (Fin N.arity) → (nerveFiber p N ⟶ nerveFiber p (FinitePointed.obj 1)),
        (∀ i, IsFiberTransport p (ρ N i) (F i)) ∧ categoricalEquivalences (Pi.lift F) := by
  refine ⟨fun h₃ N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨F, hF⟩ := h₁.exists_isFiberTransport N
    exact ⟨F, hF, (categoricalEquivalences_lift_iff h₂ hF).2 (h₃ N)⟩
  · obtain ⟨F, hF, hφ⟩ := h N
    exact (categoricalEquivalences_lift_iff h₂ hF).1 hφ

end HigherAlgebra.Operad
