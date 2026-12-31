module

public import HigherAlgebra.DGCategory.Nerve.DerivedTStructure
public import HigherAlgebra.Stable.ExtVanishing
public import HigherAlgebra.Stable.FiberSequences
public import HigherAlgebra.Stable.TStructure
-- For the private lemma `subsingleton_hom_of_isZero_homology_zero`: maps from a complex in degree
-- zero to an object without homology in degree zero are zero.
import all HigherAlgebra.DGCategory.Nerve.DegreeZeroGenerators
import HigherAlgebra.Stable.Towers
import Mathlib.Algebra.Homology.FullSubcategory
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Projective cells in the derived quasicategory

Let `A` be an abelian category with enough projective objects and let `M` be the nerve of the
bounded below complexes of projective objects of `A`. A projective cell is an object of `M` whose
complex vanishes in all degrees except zero, so it is given by a projective object of `A`. The
projective cells lie in the heart, and every projective object of `A` is the homology of one.

A connective object can be replaced by a complex that vanishes in negative degrees. The inclusion of
its term in degree zero is a map from a projective cell that is surjective on homology in degree
zero, so its cofiber is in degrees at least `1`.

A map from a projective cell to an object without homology in degree zero is zero. So there are no
nonzero maps from a projective cell to an object in degrees at least `1`, and all extensions of
positive degree of a projective cell by a connective object vanish.

## Main definitions and results

* `HigherAlgebra.DGCategory.NerveModel.IsProjectiveCell`
* `HigherAlgebra.DGCategory.NerveModel.exists_isProjectiveCell`
* `HigherAlgebra.DGCategory.NerveModel.IsProjectiveCell.extVanishes`
* `HigherAlgebra.DGCategory.NerveModel.exists_isProjectiveCell_hasFiberSequence`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HigherToposTheory
open HigherAlgebra.Homology HigherAlgebra.Pointed HigherAlgebra.Stable
open HomologicalComplex (homologyMap)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet (Edge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]
  {M : (fullChainComplexDGCategory (boundedBelow (isProjective A).FullSubcategory)).NerveModel}

variable (M) in
/-- A bounded below complex of projective objects is the complex of an object of the nerve. -/
private theorem exists_vertex_iso (K : ChainComplex A ℤ) (hK : ∀ n, Projective (K.X n)) {a : ℤ}
    (ha : ∀ n < a, IsZero (K.X n)) : ∃ x : M.toSSet _⦋0⦌, Nonempty (M.complex x ≅ K) := by
  let K' := HomologicalComplex.liftObjectProperty _ K hK
  have h (n : ℤ) (hn : n < a) : IsZero (K'.X n) :=
    (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ((ha n hn).eq_of_src _ _))
  obtain ⟨x, hx⟩ := M.vertex_bijective.2 ⟨K', (boundedBelow_iff _).2 ⟨a, h⟩⟩
  have key (L : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory)
      (hL : M.vertex x = L)
      (i : ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj L.obj ≅ K) :
      Nonempty (M.complex x ≅ K) := by
    subst hL
    exact ⟨i⟩
  exact ⟨x, key _ hx (Iso.refl K)⟩

/-- An object of the nerve is a projective cell if its complex vanishes in all degrees except
zero. -/
@[expose] def IsProjectiveCell (x : M.toSSet _⦋0⦌) : Prop :=
  ∀ n ≠ 0, IsZero ((M.complex x).X n)

variable (M) in
/-- For every projective object `X` there is a projective cell whose complex is `X` in degree
zero. -/
private theorem exists_iso_single (X : A) [Projective X] : ∃ x : M.toSSet _⦋0⦌, IsProjectiveCell x ∧
    Nonempty (M.complex x ≅ (HomologicalComplex.single A (.down ℤ) 0).obj X) := by
  have h (n : ℤ) (hn : n ≠ 0) := HomologicalComplex.isZero_single_obj_X (.down ℤ) 0 X n hn
  obtain ⟨x, ⟨i⟩⟩ := M.exists_vertex_iso ((HomologicalComplex.single A (.down ℤ) 0).obj X)
    (fun n ↦ by
      obtain rfl | hn := eq_or_ne n 0
      · exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.down ℤ) 0 X).symm ‹_›
      · exact ⟨fun f g _ ↦ ⟨0, (h n hn).eq_of_src _ _⟩⟩) (a := 0) fun n hn ↦ h n hn.ne
  exact ⟨x, fun n hn ↦ (h n hn).of_iso ((HomologicalComplex.eval _ _ n).mapIso i), ⟨i⟩⟩

variable (M) in
/-- Every projective object is the homology in degree zero of a projective cell. -/
theorem exists_isProjectiveCell (X : A) [Projective X] :
    ∃ x : M.toSSet _⦋0⦌, IsProjectiveCell x ∧ Nonempty ((M.complex x).homology 0 ≅ X) := by
  obtain ⟨x, hx, ⟨i⟩⟩ := M.exists_iso_single X
  exact ⟨x, hx, ⟨(HomologicalComplex.homologyFunctor A _ 0).mapIso i ≪≫
    (HomologicalComplex.homologyFunctorSingleIso A _ 0).app X⟩⟩

namespace IsProjectiveCell

variable {x : M.toSSet _⦋0⦌}

/-- A projective cell lies in the heart. -/
theorem mem_heart (hx : IsProjectiveCell x) :
    (M.connective ⊓ M.coconnective) (SSet.HomotopyCategory.mk x) :=
  ⟨⟨x, rfl, fun n hn ↦ ShortComplex.isZero_homology_of_isZero_X₂ _ (hx n hn.ne)⟩,
    ⟨x, rfl, fun n hn ↦ ShortComplex.isZero_homology_of_isZero_X₂ _ (hx n hn.ne')⟩⟩

/-- The homology in degree zero of a projective cell is projective. -/
theorem projective_homology (hx : IsProjectiveCell x) :
    Projective ((M.complex x).homology 0) := by
  have := (M.complex x).isIso_iCycles 0 (-1) (by simp) ((hx _ (by simp)).eq_of_tgt _ _)
  have := (M.complex x).isIso_homologyπ 1 0 (by simp) ((hx _ (by simp)).eq_of_src _ _)
  have : Projective ((M.complex x).X 0) := ((M.vertex x).obj.X 0).property
  exact Projective.of_iso ((asIso ((M.complex x).iCycles 0)).symm ≪≫
    asIso ((M.complex x).homologyπ 0)) this

/-- Every map from a projective cell to an object in degrees at least `1` is zero. -/
theorem subsingleton_hom (hx : IsProjectiveCell x) {y : M.toSSet _⦋0⦌}
    (hy : shift M.connective 1 (SSet.HomotopyCategory.mk y)) :
    Subsingleton (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :=
  subsingleton_hom_of_isZero_homology_zero (fun n hn ↦ (IsZero.iff_id_eq_zero _).2
    (ObjectProperty.hom_ext _ ((hx n hn).eq_of_src _ _)))
      (shift_connective_mk_iff.1 hy 0 zero_lt_one)

variable [EnoughProjectives A]

/-- The extensions of positive degree of a projective cell by a connective object vanish. -/
theorem extVanishes (hx : IsProjectiveCell x) {Y : M.toSSet.HomotopyCategory}
    (hY : M.connective Y) {n : ℤ} (hn : 0 < n) :
    haveI := M.quasicategory
    ExtVanishes (C := M.toSSet) n (SSet.HomotopyCategory.mk x) Y := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  have hT := M.isTStructure_of_projective
  obtain ⟨y, rfl, hy⟩ := hY
  obtain ⟨s, hs, rfl⟩ := hC.exists_isSuspensionFamily x 0
  obtain ⟨t, ht, rfl⟩ := hC.exists_isSuspensionFamily y 0
  rw [extVanishes_iff hC hs ht ⟨Iso.refl _⟩ ⟨Iso.refl _⟩]
  exact hx.subsingleton_hom (hT.shift_le_shift hC (show 1 ≤ n by lia) _
    ((ht.shift_iff hC hT.1 0 n).2 ⟨_, rfl, hy⟩))

end IsProjectiveCell

/-- Let `f` be a map of complexes that is an isomorphism in degree zero, and suppose that both
complexes vanish in degree `-1`. Then `f` is surjective on homology in degree zero. -/
private theorem epi_homologyMap {K L : ChainComplex A ℤ} (f : K ⟶ L) [IsIso (f.f 0)]
    (hK : IsZero (K.X (-1))) (hL : IsZero (L.X (-1))) : Epi (homologyMap f 0) := by
  have := K.isIso_iCycles 0 (-1) (by simp) (hK.eq_of_tgt _ _)
  have := L.isIso_iCycles 0 (-1) (by simp) (hL.eq_of_tgt _ _)
  have : IsIso (HomologicalComplex.cyclesMap f 0) := by
    have h := HomologicalComplex.cyclesMap_i f 0
    have : IsIso (HomologicalComplex.cyclesMap f 0 ≫ L.iCycles 0) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (L.iCycles 0)
  have : Epi (K.homologyπ 0 ≫ homologyMap f 0) := by
    rw [HomologicalComplex.homologyπ_naturality]
    infer_instance
  exact epi_of_epi (K.homologyπ 0) _

omit [Abelian A] in
private theorem epi_of_arrow_eq {X Y X' Y' : A} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Arrow.mk f = Arrow.mk g) [Epi f] : Epi g := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact h ▸ ‹Epi f›

/-- Every connective object `x` has a map from a projective cell whose cofiber is in degrees at
least `1`. -/
theorem exists_isProjectiveCell_hasFiberSequence [EnoughProjectives A] {x : M.toSSet _⦋0⦌}
    (hx : M.connective (SSet.HomotopyCategory.mk x)) :
    ∃ (k z : M.toSSet _⦋0⦌) (f : M.toSSet.Edge k x) (g : M.toSSet.Edge x z),
      HasFiberSequence (C := M.toSSet) f g ∧ IsProjectiveCell k ∧
        shift M.connective 1 (SSet.HomotopyCategory.mk z) := by
  have := M.quasicategory
  have hC := M.isStable_of_projective
  have hT := M.isTStructure_of_projective
  rw [← shift_zero hC hT.1, shift_connective_mk_iff] at hx
  -- We may replace `x` by a complex that vanishes in negative degrees.
  obtain ⟨p, hp, ⟨i⟩⟩ := exists_iso_of_isZero_homology hx
  have : Projective ((M.complex p).X 0) := ((M.vertex p).obj.X 0).property
  obtain ⟨k, hk, ⟨j⟩⟩ := M.exists_iso_single ((M.complex p).X 0)
  have hp' : IsZero ((M.complex p).X (-1)) := (isProjective A).ι.map_isZero (hp (-1) (by simp))
  let φ : M.complex k ⟶ M.complex p :=
    j.hom ≫ HomologicalComplex.mkHomFromSingle (𝟙 _) fun n hn ↦ by
      obtain rfl : n = -1 := by simpa [eq_neg_iff_add_eq_zero] using hn
      exact hp'.eq_of_tgt _ _
  have : IsIso (φ.f 0) := by
    have : IsIso (j.hom.f 0) :=
      ((HomologicalComplex.eval A (.down ℤ) 0).mapIso j).isIso_hom
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f, Category.comp_id]
    infer_instance
  have hφ := epi_homologyMap φ (hk _ (by simp)) hp'
  obtain ⟨E, hE⟩ := M.exists_edge_complexMap_eq φ
  let q : SSet.HomotopyCategory.mk k ⟶ SSet.HomotopyCategory.mk x := homMk E ≫ i.hom
  obtain ⟨f, hf⟩ : ∃ f : M.toSSet.Edge k x, homMk f = q := exists_edge_of_homotopyCategory_hom q
  have hf₀ : Epi (homologyMap (complexMap f) 0) := by
    obtain ⟨G, -, hG⟩ := M.exists_homologyFunctor 0
    have : Epi (G.map (homMk E)) := by
      rw [← hE] at hφ
      exact epi_of_arrow_eq (hG _ _ E).symm
    have : Epi (G.map (homMk f)) := by
      rw [hf, G.map_comp]
      infer_instance
    exact epi_of_arrow_eq (hG _ _ f)
  obtain ⟨z, g, hfg⟩ := hC.exists_hasFiberSequence_right f
  refine ⟨k, z, f, g, hfg, hk, shift_connective_mk_iff.2 fun n hn ↦ ?_⟩
  obtain ⟨σ, o, a, b, hσ, hs⟩ := hfg
  obtain ⟨p, δ, w, w', w'', h₁, h₂, h₃⟩ := exists_homology_exact
    ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ) (E := f)
    ((Equiv.symm_apply_eq _).1 hs.left).symm hs.corners.2.2.2
  refine (h₂ n).isZero_of_both_zeros ?_
    ((ShortComplex.isZero_homology_of_isZero_X₂ _ (hk _ (by lia))).eq_of_tgt _ _)
  obtain rfl | hn := eq_or_ne n 0
  · exact (cancel_epi (homologyMap (complexMap f) 0)).1 ((w 0).trans comp_zero.symm)
  · exact (hx n (by lia)).eq_of_src _ _

end HigherAlgebra.DGCategory.NerveModel
