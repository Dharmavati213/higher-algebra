module

public import HigherAlgebra.Limits.SquareInvariance
public import HigherAlgebra.Pointed.CofiberSequences
public import LeanFormalizations.Quasicategories.CoherentSquareLimits
public import LeanFormalizations.Quasicategories.FiberSquares
import HigherAlgebra.Limits.SquareComparison
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherToposTheory.Chapter6.EssentialImageClosure

/-!
# Fiber sequences

A fiber sequence is a pullback square with a zero object at the vertex 01. It is the dual of a
cofiber sequence. Fiber and cofiber sequences agree with the limit cones on cospans and the colimit
cocones on spans of the library LeanFormalizations.

In a quasicategory both notions are invariant under homotopies, categorical equivalences and
passage to the opposite. The zero object of a fiber or cofiber sequence can be replaced by any other
one, and the right edge or the top edge of the square can be kept fixed.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories
  (CoherentSquare IsZero squareConeEquiv squareCoconeEquiv IsFiberSquare IsCofiberSquare)
open HigherAlgebra.Limits HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

section Basic

variable {C : SSet.{u}}

/-- A fiber sequence is a pullback square with a zero vertex at 01. -/
@[expose] def IsFiberSequence (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
  IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∧ IsPullbackSquare σ

/-- An arrow has a fiber if it is the right edge of a fiber sequence. -/
@[expose] def HasFiber (f : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ σ, IsFiberSequence σ ∧ squareRightEdge σ = f

/-- A square as a map on the left cone of the outer horn `Λ[2, 2]`. -/
@[expose] noncomputable def coherentSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    CoherentSquare C :=
  horn22LeftConeIsoSquare.hom ≫ σ

/-- Every map on the left cone of the outer horn `Λ[2, 2]` comes from a square. -/
theorem coherentSquare_surjective : Function.Surjective (coherentSquare (C := C)) :=
  fun s => ⟨horn22LeftConeIsoSquare.inv ≫ s, Iso.hom_inv_id_assoc horn22LeftConeIsoSquare s⟩

/-- A square is a fiber sequence exactly when its cone on a cospan is a fiber square. -/
theorem isFiberSequence_iff_isFiberSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsFiberSequence σ ↔
      IsFiberSquare (squareConeEquiv C (coherentSquare σ)).1
        (squareConeEquiv C (coherentSquare σ)).2 := by
  obtain ⟨h, -, h', -⟩ := squareComparison σ
  exact and_congr (Iff.of_eq (congrArg (IsZero C)
    (h'.symm.trans (congrArg _ (Subtype.ext rfl))))) h

/-- A square is a cofiber sequence exactly when its cocone on a span is a cofiber square. -/
theorem isCofiberSequence_iff_isCofiberSquare (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsCofiberSequence σ ↔
      IsCofiberSquare (squareCoconeEquiv C (coherentSquare σ)).1
        (squareCoconeEquiv C (coherentSquare σ)).2 := by
  obtain ⟨-, h, -, h'⟩ := squareComparison σ
  exact and_congr (Iff.of_eq (congrArg (IsZero C)
    (h'.symm.trans (congrArg _ (Subtype.ext rfl))))) h

/-- An arrow has a fiber exactly when it is the first leg of the cospan of a fiber square. -/
theorem hasFiber_iff (f : Δ[1] ⟶ C) :
    HasFiber f ↔ ∃ p c, IsFiberSquare p c ∧ SSet.horn₂₂.ι₀₂ ≫ p = f := by
  constructor
  · rintro ⟨σ, h, rfl⟩
    exact ⟨_, _, (isFiberSequence_iff_isFiberSquare σ).1 h, Limits.squareRightEdge σ⟩
  · rintro ⟨p, c, h, rfl⟩
    obtain ⟨σ, hσ⟩ := coherentSquare_surjective ((squareConeEquiv C).symm ⟨p, c⟩)
    have e : squareConeEquiv C (coherentSquare σ) = ⟨p, c⟩ := by rw [hσ, Equiv.apply_symm_apply]
    refine ⟨σ, (isFiberSequence_iff_isFiberSquare σ).2 (by rw [e]; exact h), ?_⟩
    exact (Limits.squareRightEdge σ).symm.trans
      (congrArg (fun q : Σ p : (Λ[2, 2] : SSet.{u}) ⟶ C, _ => SSet.horn₂₂.ι₀₂ ≫ q.1) e)

/-- An arrow has a cofiber exactly when it is the first leg of the span of a cofiber square. -/
theorem hasCofiber_iff (f : Δ[1] ⟶ C) :
    HasCofiber f ↔ ∃ p c, IsCofiberSquare p c ∧ SSet.horn₂₀.ι₀₁ ≫ p = f := by
  constructor
  · rintro ⟨σ, h, rfl⟩
    exact ⟨_, _, (isCofiberSequence_iff_isCofiberSquare σ).1 h, Limits.squareTopEdge σ⟩
  · rintro ⟨p, c, h, rfl⟩
    obtain ⟨σ, hσ⟩ := coherentSquare_surjective ((squareCoconeEquiv C).symm ⟨p, c⟩)
    have e : squareCoconeEquiv C (coherentSquare σ) = ⟨p, c⟩ := by rw [hσ, Equiv.apply_symm_apply]
    refine ⟨σ, (isCofiberSequence_iff_isCofiberSquare σ).2 (by rw [e]; exact h), ?_⟩
    exact (Limits.squareTopEdge σ).symm.trans
      (congrArg (fun q : Σ p : (Λ[2, 0] : SSet.{u}) ⟶ C, _ => SSet.horn₂₀.ι₀₁ ≫ q.1) e)

end Basic

section Quasicategory

variable {C : SSet.{u}} [C.Quasicategory] {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}

private theorem isZero_corner_iff (h : AreHomotopic σ τ) :
    IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ↔
      IsZero C (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) :=
  ⟨fun k => isZero_of_nonempty_iso k (h.iso_app_zero _),
    fun k => isZero_of_nonempty_iso k (h.symm.iso_app_zero _)⟩

/-- A square homotopic to a fiber sequence is a fiber sequence. -/
theorem isFiberSequence_iff_of_areHomotopic (h : AreHomotopic σ τ) :
    IsFiberSequence σ ↔ IsFiberSequence τ :=
  and_congr (isZero_corner_iff h) (isPullbackSquare_iff_of_areHomotopic h)

/-- A square homotopic to a cofiber sequence is a cofiber sequence. -/
theorem isCofiberSequence_iff_of_areHomotopic (h : AreHomotopic σ τ) :
    IsCofiberSequence σ ↔ IsCofiberSequence τ :=
  and_congr (isZero_corner_iff h) (isPushoutSquare_iff_of_areHomotopic h)

/-- A categorical equivalence preserves and reflects fiber sequences. -/
theorem isFiberSequence_comp_iff_of_categoricalEquivalences {D : SSet.{u}} [D.Quasicategory]
    {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsFiberSequence (σ ≫ F) ↔ IsFiberSequence σ :=
  and_congr (isZero_app_iff_of_categoricalEquivalences hF _)
    (isPullbackSquare_comp_iff_of_categoricalEquivalences hF σ)

/-- A categorical equivalence preserves and reflects cofiber sequences. -/
theorem isCofiberSequence_comp_iff_of_categoricalEquivalences {D : SSet.{u}} [D.Quasicategory]
    {F : C ⟶ D} (hF : SSet.categoricalEquivalences F) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsCofiberSequence (σ ≫ F) ↔ IsCofiberSequence σ :=
  and_congr (isZero_app_iff_of_categoricalEquivalences hF _)
    (isPushoutSquare_comp_iff_of_categoricalEquivalences hF σ)

/-- The opposite of a square is a fiber sequence exactly when the square is a cofiber sequence. -/
theorem isFiberSequence_oppositeSquare_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsFiberSequence (oppositeSquare σ) ↔ IsCofiberSequence σ :=
  and_congr (isZero_op_iff _) (isPullbackSquare_oppositeSquare_iff σ)

/-- The opposite of a square is a cofiber sequence exactly when the square is a fiber sequence. -/
theorem isCofiberSequence_oppositeSquare_iff (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsCofiberSequence (oppositeSquare σ) ↔ IsFiberSequence σ :=
  and_congr (isZero_op_iff _) (isPushoutSquare_oppositeSquare_iff σ)

private noncomputable abbrev rightEdge : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)

private instance : Mono rightEdge.{u} :=
  (SplitMono.mk (CartesianMonoidalCategory.snd _ _)
    (CartesianMonoidalCategory.lift_snd _ _)).mono

private instance : Mono (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) :=
  (SplitMono.mk (CartesianMonoidalCategory.fst _ _)
    (CartesianMonoidalCategory.lift_fst _ _)).mono

private theorem rightEdge_ne (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    rightEdge.app (op ⦋0⦌) x ≠ squareShapeVertex 0 1 := by
  intro h
  have h' := congrArg (fun q => SSet.stdSimplex.asOrderHom q.1 0) h
  exact (show (1 : Fin 2) ≠ 0 by decide) h'

private theorem ι₀_ne (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    SSet.ι₀.app (op ⦋0⦌) x ≠ squareShapeVertex 0 1 := by
  intro h
  have h' := congrArg (fun q => SSet.stdSimplex.asOrderHom q.2 0) h
  exact (show (0 : Fin 2) ≠ 1 by decide) h'

/-- A square whose right edge is homotopic to `f` is homotopic to a square with right edge `f`. -/
theorem exists_areHomotopic_squareRightEdge_eq (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    {f : Δ[1] ⟶ C} (h : AreHomotopic (squareRightEdge σ) f) :
    ∃ τ, squareRightEdge τ = f ∧ AreHomotopic σ τ :=
  exists_areHomotopic_extension rightEdge σ h

/-- A square whose top edge is homotopic to `f` is homotopic to a square with top edge `f`. -/
theorem exists_areHomotopic_squareTopEdge_eq (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    {f : Δ[1] ⟶ C} (h : AreHomotopic (squareTopEdge σ) f) :
    ∃ τ, squareTopEdge τ = f ∧ AreHomotopic σ τ :=
  exists_areHomotopic_extension SSet.ι₀ σ h

/-- The zero object at the vertex 01 of a square can be replaced by any other zero object. The new
square has the same right edge and is homotopic to the old one. -/
theorem exists_square_of_isZero_squareRightEdge
    (hσ : IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) {z : C _⦋0⦌} (hz : IsZero C z) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z ∧
      squareRightEdge τ = squareRightEdge σ ∧ AreHomotopic σ τ :=
  exists_areHomotopic_replace_vertex rightEdge rightEdge_ne σ
    (nonempty_iso_of_isZero hσ hz)

/-- The zero object at the vertex 01 of a square can be replaced by any other zero object. The new
square has the same top edge and is homotopic to the old one. -/
theorem exists_square_of_isZero_squareTopEdge
    (hσ : IsZero C (σ.app (op ⦋0⦌) (squareShapeVertex 0 1))) {z : C _⦋0⦌} (hz : IsZero C z) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = z ∧
      squareTopEdge τ = squareTopEdge σ ∧ AreHomotopic σ τ :=
  exists_areHomotopic_replace_vertex SSet.ι₀ ι₀_ne σ
    (nonempty_iso_of_isZero hσ hz)

end Quasicategory

end HigherAlgebra.Pointed
