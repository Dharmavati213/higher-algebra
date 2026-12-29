module

public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter1.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import HigherAlgebra.Pointed.FiberPasting
import HigherAlgebra.Pointed.FiberUniqueness
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Stable full subcategories

Let `C` be a stable quasicategory and `P` a property of its objects. If a zero object has the
property and every edge between objects with the property has one fiber and one cofiber with the
property, then the full subcategory on `P` is stable.

The inclusion reflects zero objects, pullback squares and pushout squares. It also preserves fiber
sequences, because it preserves one fiber sequence on each edge. The same holds for cofiber
sequences.

The file also compares closure of `P` under all fibers or all cofibers with closure under
isomorphisms and with closure under loop objects.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsZero)
open HigherAlgebra.Pointed
open scoped Simplicial

universe u

namespace HigherAlgebra.Stable

variable {C : SSet.{u}}

/-- A property of objects is closed under fibers if it holds for the first object of a fiber
sequence as soon as it holds for the second and the third. -/
@[expose] def IsClosedUnderFibers (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
    P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
    P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
    P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))

/-- A property of objects is closed under cofibers if it holds for the third object of a cofiber
sequence as soon as it holds for the first and the second. -/
@[expose] def IsClosedUnderCofibers (P : ObjectProperty C.HomotopyCategory) : Prop :=
  ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsCofiberSequence σ →
    P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) →
    P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
    P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))

variable [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}

section Reflection

/-- An object of a full subcategory is a zero object if it is one in the whole quasicategory. -/
theorem isZero_of_isZero_fullSubcategory_ι {x : (fullSubcategory C P : SSet.{u}) _⦋0⦌}
    (hx : IsZero C x.1) : IsZero (fullSubcategory C P : SSet.{u}) x := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  refine ⟨?_, isFinal_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P) hx.2⟩
  rw [isInitial_iff_isColimitDiagram_empty]
  refine isColimitDiagram_of_fullSubcategory P _ ?_
  rw [Category.assoc, SSet.const_comp]
  exact (isInitial_iff_isColimitDiagram_empty _).1 hx.1

variable {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u})}

/-- A square in a full subcategory is a fiber sequence if it is one in the whole quasicategory. -/
theorem isFiberSequence_of_fullSubcategory_ι
    (h : IsFiberSequence (σ ≫ (fullSubcategory C P).ι)) : IsFiberSequence σ :=
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  ⟨isZero_of_isZero_fullSubcategory_ι h.1,
    isPullbackSquare_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) σ h.2⟩

/-- A square in a full subcategory is a cofiber sequence if it is one in the whole
quasicategory. -/
theorem isCofiberSequence_of_fullSubcategory_ι
    (h : IsCofiberSequence (σ ≫ (fullSubcategory C P).ι)) : IsCofiberSequence σ :=
  ⟨isZero_of_isZero_fullSubcategory_ι h.1, isColimitDiagram_of_fullSubcategory P _ h.2⟩

end Reflection

omit [C.Quasicategory] in
private theorem exists_lift (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : ∀ i j, P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex i j)))) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u}),
      τ ≫ (fullSubcategory C P).ι = σ := by
  refine ⟨SSet.Subcomplex.lift σ (range_le_fullSubcategory_of_vertices P σ ?_),
    SSet.Subcomplex.lift_ι _ _⟩
  rintro ⟨x, y⟩
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective y
  exact h i j

omit [C.Quasicategory] in
private theorem prop_vertex {f : (Δ[1] : SSet.{u}) ⟶ C}
    (h : SSet.Subcomplex.range f ≤ fullSubcategory C P) (i : Fin 2) :
    P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i))) :=
  (mem_fullSubcategory_obj_zero P _).1 (h _ ⟨_, rfl⟩)

omit [C.Quasicategory] in
private theorem range_le {f : (Δ[1] : SSet.{u}) ⟶ C}
    (h₀ : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))))
    (h₁ : P (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)))) :
    SSet.Subcomplex.range f ≤ fullSubcategory C P := by
  refine range_le_fullSubcategory_of_vertices P f fun x ↦ ?_
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  fin_cases i
  exacts [h₀, h₁]

omit [C.Quasicategory] in
private theorem range_comp_ι_le (f : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u})) :
    SSet.Subcomplex.range (f ≫ (fullSubcategory C P).ι) ≤ fullSubcategory C P := by
  rintro n _ ⟨x, rfl⟩
  exact (f.app n x).2

private theorem exists_lift_isFiberSequence
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z))
    (f : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}))
    (hf : ∃ σ, IsFiberSequence σ ∧ squareRightEdge σ = f ≫ (fullSubcategory C P).ι ∧
      P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))) :
    ∃ σ, IsFiberSequence (σ ≫ (fullSubcategory C P).ι) ∧ squareRightEdge σ = f := by
  obtain ⟨σ, hσ, hf, h₀⟩ := hf
  obtain ⟨z, hz, hz'⟩ := hz
  obtain ⟨τ, rfl, hr, ht, h⟩ := exists_square_of_isZero hσ.1 hz
  have hP (i : Fin 2) := prop_vertex ((congrArg _ (hr.trans hf)).trans_le (range_comp_ι_le f)) i
  have h₀' : τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) :=
    ConcreteCategory.congr_hom (congr_app ht (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨ρ, rfl⟩ := exists_lift τ (by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [h₀' ▸ h₀, hz', hP 0, hP 1])
  exact ⟨ρ, (isFiberSequence_iff_of_areHomotopic h).1 hσ,
    (cancel_mono (fullSubcategory C P).ι).1 (hr.trans hf)⟩

private theorem exists_lift_isCofiberSequence
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z))
    (f : (Δ[1] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}))
    (hf : ∃ σ, IsCofiberSequence σ ∧ squareTopEdge σ = f ≫ (fullSubcategory C P).ι ∧
      P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    ∃ σ, IsCofiberSequence (σ ≫ (fullSubcategory C P).ι) ∧ squareTopEdge σ = f := by
  obtain ⟨σ, hσ, hf, h₁⟩ := hf
  obtain ⟨z, hz, hz'⟩ := hz
  obtain ⟨τ, rfl, hr, ht, h⟩ := exists_square_of_isZero hσ.1 hz
  have hP (i : Fin 2) := prop_vertex ((congrArg _ (ht.trans hf)).trans_le (range_comp_ι_le f)) i
  have h₁' : τ.app (op ⦋0⦌) (squareShapeVertex 1 1) = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) :=
    ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 1)
  obtain ⟨ρ, rfl⟩ := exists_lift τ (by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [hP 0, hz', hP 1, h₁' ▸ h₁])
  exact ⟨ρ, (isCofiberSequence_iff_of_areHomotopic h).1 hσ,
    (cancel_mono (fullSubcategory C P).ι).1 (ht.trans hf)⟩

/-- A full subcategory of a stable quasicategory is stable if it contains a zero object and, for
each of its edges, one fiber and one cofiber. -/
theorem IsStable.fullSubcategory (hC : IsStable C)
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z))
    (hf : ∀ f : Δ[1] ⟶ C, SSet.Subcomplex.range f ≤ fullSubcategory C P →
      ∃ σ, IsFiberSequence σ ∧ squareRightEdge σ = f ∧
        P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))))
    (hc : ∀ f : Δ[1] ⟶ C, SSet.Subcomplex.range f ≤ fullSubcategory C P →
      ∃ σ, IsCofiberSequence σ ∧ squareTopEdge σ = f ∧
        P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)))) :
    IsStable (HigherToposTheory.fullSubcategory C P : SSet.{u}) := by
  have : (HigherToposTheory.fullSubcategory C P : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory P
  replace hf f := exists_lift_isFiberSequence hz f (hf _ (range_comp_ι_le f))
  replace hc f := exists_lift_isCofiberSequence hz f (hc _ (range_comp_ι_le f))
  refine ⟨?_, fun f => ⟨?_, ?_⟩, fun σ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨z, h, h'⟩ := hz
    exact ⟨⟨z, (mem_fullSubcategory_obj_zero P z).2 h'⟩, isZero_of_isZero_fullSubcategory_ι h⟩
  · obtain ⟨σ, hσ, e⟩ := hf f
    exact ⟨σ, isFiberSequence_of_fullSubcategory_ι hσ, e⟩
  · obtain ⟨σ, hσ, e⟩ := hc f
    exact ⟨σ, isCofiberSequence_of_fullSubcategory_ι hσ, e⟩
  · obtain ⟨τ, hτ, e⟩ := hf (squareRightEdge σ)
    exact isCofiberSequence_of_fullSubcategory_ι
      ((hC.isFiberSequence_iff_isCofiberSequence _).1
        ((isFiberSequence_of_fullSubcategory_ι hτ).comp_of_squareRightEdge_eq _ h e hτ))
  · obtain ⟨τ, hτ, e⟩ := hc (squareTopEdge σ)
    exact isFiberSequence_of_fullSubcategory_ι
      ((hC.isFiberSequence_iff_isCofiberSequence _).2
        ((isCofiberSequence_of_fullSubcategory_ι hτ).comp_of_squareTopEdge_eq _ h e hτ))

section Closure

/-- Closure under fibers implies closure under isomorphisms if a zero object has the property. -/
theorem IsClosedUnderFibers.isClosedUnderIsomorphisms (h : IsClosedUnderFibers P)
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z)) : P.IsClosedUnderIsomorphisms := by
  obtain ⟨z, hz, hz'⟩ := hz
  refine ⟨fun {X Y} i hX => ?_⟩
  obtain ⟨σ, hσ, h₀, h₁, h₂⟩ := exists_isFiberSequence_of_iso_left
    (x := SSet.HomotopyCategory.objEquiv X) (y := SSet.HomotopyCategory.objEquiv Y) hz i.symm
  have := h σ hσ
  rw [h₀, h₁, h₂] at this
  exact this hX hz'

/-- In a stable quasicategory, closure under cofibers implies closure under isomorphisms if a zero
object has the property. -/
theorem IsClosedUnderCofibers.isClosedUnderIsomorphisms (hC : IsStable C)
    (h : IsClosedUnderCofibers P) (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z)) :
    P.IsClosedUnderIsomorphisms := by
  obtain ⟨z, hz, hz'⟩ := hz
  refine ⟨fun {X Y} i hX => ?_⟩
  obtain ⟨σ, hσ, h₀, h₁, h₂⟩ := exists_isFiberSequence_of_iso_right
    (x := SSet.HomotopyCategory.objEquiv Y) (y := SSet.HomotopyCategory.objEquiv X) hz i
  have := h σ ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ)
  rw [h₀, h₁, h₂] at this
  exact this hz' hX

/-- Suppose that a zero object has the property `P` and that every edge has a fiber. Then `P` is
closed under fibers exactly when it is closed under isomorphisms and each edge between objects with
the property has one fiber with the property. -/
theorem isClosedUnderFibers_iff (hC : ∀ f : Δ[1] ⟶ C, HasFiber f)
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z)) :
    IsClosedUnderFibers P ↔ P.IsClosedUnderIsomorphisms ∧
      ∀ f : Δ[1] ⟶ C, SSet.Subcomplex.range f ≤ fullSubcategory C P →
        ∃ σ, IsFiberSequence σ ∧ squareRightEdge σ = f ∧
          P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
  refine ⟨fun h => ⟨h.isClosedUnderIsomorphisms hz, fun f hf => ?_⟩, fun ⟨_, h⟩ σ hσ h₀ h₁ => ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := hC f
    exact ⟨σ, hσ, rfl, h σ hσ (prop_vertex hf 0) (prop_vertex hf 1)⟩
  · obtain ⟨τ, hτ, e, hP⟩ := h (squareRightEdge σ) (range_le h₀ h₁)
    obtain ⟨i⟩ := hτ.nonempty_iso hσ e
    exact P.prop_of_iso i hP

/-- Suppose that a zero object of a stable quasicategory has the property `P`. Then `P` is closed
under cofibers exactly when it is closed under isomorphisms and each edge between objects with the
property has one cofiber with the property. -/
theorem isClosedUnderCofibers_iff (hC : IsStable C)
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z)) :
    IsClosedUnderCofibers P ↔ P.IsClosedUnderIsomorphisms ∧
      ∀ f : Δ[1] ⟶ C, SSet.Subcomplex.range f ≤ fullSubcategory C P →
        ∃ σ, IsCofiberSequence σ ∧ squareTopEdge σ = f ∧
          P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) := by
  refine ⟨fun h => ⟨h.isClosedUnderIsomorphisms hC hz, fun f hf => ?_⟩,
    fun ⟨_, h⟩ σ hσ h₀ h₁ => ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := hC.hasCofiber f
    exact ⟨σ, hσ, rfl, h σ hσ (prop_vertex hf 0) (prop_vertex hf 1)⟩
  · obtain ⟨τ, hτ, e, hP⟩ := h (squareTopEdge σ) (range_le h₀ h₁)
    obtain ⟨i⟩ := hτ.nonempty_iso hσ e
    exact P.prop_of_iso i hP

/-- A full subcategory of a stable quasicategory is stable if it contains a zero object and is
closed under fibers and cofibers. -/
theorem IsStable.fullSubcategory_of_isClosed (hC : IsStable C)
    (hz : ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z)) (hf : IsClosedUnderFibers P)
    (hc : IsClosedUnderCofibers P) :
    IsStable (HigherToposTheory.fullSubcategory C P : SSet.{u}) :=
  hC.fullSubcategory hz ((isClosedUnderFibers_iff hC.hasFiber hz).1 hf).2
    ((isClosedUnderCofibers_iff hC hz).1 hc).2

/-- In a stable quasicategory, a property that holds for some object and is closed under cofibers
holds for a zero object, because the cofiber of an identity is zero. -/
theorem IsClosedUnderCofibers.exists_isZero (hC : IsStable C) (h : IsClosedUnderCofibers P)
    (hx : ∃ x, P (SSet.HomotopyCategory.mk x)) :
    ∃ z, IsZero C z ∧ P (SSet.HomotopyCategory.mk z) := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨z, hz⟩ := hC.1
  obtain ⟨σ, hσ, h₀, h₁, h₂⟩ := exists_isFiberSequence_of_iso_left hz
    (Iso.refl (SSet.HomotopyCategory.mk x))
  have := h σ ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ)
  rw [h₀, h₁, h₂] at this
  exact ⟨z, hz, this hx hx⟩

/-- In a stable quasicategory, a property that is closed under cofibers and under loop objects is
closed under fibers. The fiber of an edge is the loop object of its cofiber. -/
theorem IsClosedUnderCofibers.isClosedUnderFibers (hC : IsStable C) (h : IsClosedUnderCofibers P)
    (hl : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsFiberSequence σ →
      IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) →
      P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      P (SSet.HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))) :
    IsClosedUnderFibers P := by
  intro σ hσ h₀ h₁
  obtain ⟨τ, hτ, e⟩ := hC.hasCofiber (squareRightEdge σ)
  have e : squareTopEdge τ = squareRightEdge σ := e
  obtain ⟨ρ, hρ, k₀, k₁, k₂⟩ :=
    hσ.exists_paste ((hC.isFiberSequence_iff_isCofiberSequence τ).2 hτ) e
  have e' (i : Fin 2) :=
    ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm i)
  rw [← k₀]
  refine hl ρ hρ (k₁ ▸ hσ.1) (k₂ ▸ h τ hτ ?_ ?_)
  · exact (congrArg (fun x => P (SSet.HomotopyCategory.mk x)) (e' 0)).mpr h₀
  · exact (congrArg (fun x => P (SSet.HomotopyCategory.mk x)) (e' 1)).mpr h₁

end Closure

end HigherAlgebra.Stable
