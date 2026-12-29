module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.MooreComplex
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.AlgebraicTopology.DoldKan.Decomposition
import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Normalized simplices of a simplicial abelian group

A simplex of positive degree in a simplicial abelian group is called normalized here if its faces
of positive index vanish. These simplices are the elements of Mathlib's normalized Moore complex.
Every simplex of positive degree is the sum of a normalized one and of degenerate ones. This
follows from the decomposition of the identity in Mathlib's proof of the Dold–Kan correspondence.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

variable (X : SimplicialObject AddCommGrpCat.{u}) (n : ℕ)

/-- The inclusion of the normalized Moore complex, in one degree. -/
private noncomputable abbrev incl :
    ((normalizedMooreComplex AddCommGrpCat.{u}).obj X).X n ⟶ X _⦋n⦌ :=
  (NormalizedMooreComplex.objX X n).arrow

private theorem incl_injective : Function.Injective (incl X n) :=
  (AddCommGrpCat.mono_iff_injective (incl X n)).1
    (inferInstanceAs (Mono (NormalizedMooreComplex.objX X n).arrow))

private theorem incl_δ (i : Fin (n + 1)) : incl X (n + 1) ≫ X.δ i.succ = 0 := by
  have h := DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n i (by lia)
  rwa [inclusionOfMooreComplexMap_f] at h

private theorem exists_incl_eq (x : X _⦋n + 1⦌) (hx : ∀ i : Fin (n + 1), X.δ i.succ x = 0) :
    ∃ y, incl X (n + 1) y = x := by
  let g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X _⦋n + 1⦌ :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ x).comp AddEquiv.ulift.toAddMonoidHom)
  have hg : g ⟨1⟩ = x := one_zsmul x
  have hf : (NormalizedMooreComplex.objX X (n + 1)).Factors g := by
    refine (Subobject.finset_inf_factors _).2 fun i _ => kernelSubobject_factors _ _ ?_
    ext ⟨m⟩
    simp [g, hx]
  refine ⟨Subobject.factorThru _ g hf ⟨1⟩, ?_⟩
  rw [← hg]
  exact ConcreteCategory.congr_hom (Subobject.factorThru_arrow _ g hf) _

variable {X}

private theorem map_incl {Y : SimplicialObject AddCommGrpCat.{u}} (f : X ⟶ Y) :
    ((normalizedMooreComplex AddCommGrpCat.{u}).map f).f n ≫ incl Y n =
      incl X n ≫ f.app (op ⦋n⦌) := by
  change (NormalizedMooreComplex.map f).f n ≫ (NormalizedMooreComplex.objX Y n).arrow = _
  rw [NormalizedMooreComplex.map_f]
  exact Subobject.factorThru_arrow _ _ _

/-- A map of simplicial abelian groups is surjective on normalized Moore complexes in degree
`n + 1` exactly when every simplex with vanishing faces of positive index is the image of such a
simplex. -/
theorem normalizedMooreComplex_map_surjective_iff {Y : SimplicialObject AddCommGrpCat.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    Function.Surjective (((normalizedMooreComplex AddCommGrpCat.{u}).map f).f (n + 1)) ↔
      ∀ b : Y _⦋n + 1⦌, (∀ i : Fin (n + 1), Y.δ i.succ b = 0) →
        ∃ a : X _⦋n + 1⦌, (∀ i : Fin (n + 1), X.δ i.succ a = 0) ∧ f.app (op ⦋n + 1⦌) a = b := by
  have hm (x) := ConcreteCategory.congr_hom (map_incl (n + 1) f) x
  have hz (Z : SimplicialObject AddCommGrpCat.{u}) (i) (x) :=
    ConcreteCategory.congr_hom (incl_δ Z n i) x
  constructor
  · intro h b hb
    obtain ⟨y, rfl⟩ := exists_incl_eq Y n b hb
    obtain ⟨x, rfl⟩ := h y
    exact ⟨incl X (n + 1) x, fun i => hz X i x, (hm x).symm⟩
  · intro h y
    obtain ⟨a, ha, hab⟩ := h (incl Y (n + 1) y) fun i => hz Y i y
    obtain ⟨x, rfl⟩ := exists_incl_eq X n a ha
    exact ⟨x, incl_injective _ _ ((hm x).trans hab)⟩

variable (X)

/-- Every simplex of positive degree is the sum of a simplex whose faces of positive index vanish
and of degenerate simplices. -/
theorem exists_eq_add_sum_degeneracies (x : X _⦋n + 1⦌) :
    ∃ (y : X _⦋n + 1⦌) (z : Fin (n + 1) → X _⦋n⦌), (∀ i : Fin (n + 1), X.δ i.succ y = 0) ∧
      x = y + ∑ i, X.σ i.rev (z i) := by
  let p (q : ℕ) : X _⦋n + 1⦌ ⟶ X _⦋n + 1⦌ := (DoldKan.P q).f (n + 1)
  refine ⟨p (n + 1) x, fun i => X.δ i.rev.succ (p i x), fun i => ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (DoldKan.HigherFacesVanish.of_P (n + 1) n i (by lia)) x
  · have h := ConcreteCategory.congr_hom (DoldKan.P_add_Q_f (X := X) (n + 1) (n + 1)) x
    rw [DoldKan.decomposition_Q, Finset.filter_true_of_mem fun i _ => i.2] at h
    refine h.symm.trans (congrArg (p (n + 1) x + ·) ?_)
    change (∑ i : Fin (n + 1), p i ≫ X.δ i.rev.succ ≫ X.σ i.rev).hom x = _
    refine (DFunLike.congr_fun (map_sum AddCommGrpCat.homAddEquiv _ _) x).trans ?_
    exact map_sum (AddMonoidHom.eval x) _ _

end HigherAlgebra.SimplicialAbelian
