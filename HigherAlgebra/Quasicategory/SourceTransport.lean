module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import HigherAlgebra.MarkedSimplicialSet.LocalFibrations
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative

/-!
# Replacing the source of edges along an equivalence

Let `p : X ⟶ S` be a categorical fibration of quasicategories, let `y` be an object of `X`, and let
`u : s ⟶ p(y)` be an equivalence. Then there is an equivalence `k : y₁ ⟶ y` in `X` with
`p(y₁) = s` such that every edge `d` with source `y` has a composite with `k` over each prescribed
composite of `u` and `p(d)` (`exists_source_transport`).

We also construct objects and edges of a strict pullback from their components.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (isIso_homMk_iff_nonempty_invStruct)
open HigherToposTheory.EdgeClass (isEquivalenceEdge_edge_iff)
open HigherToposTheory.SimplicialMap (IsCategoricalFibration)
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {P S T X : SSet.{u}}

section Pullback

variable {a : P ⟶ X} {q : P ⟶ T} {p : X ⟶ S} {b : T ⟶ S}

/-- An object of a strict pullback is given by two objects with the same image. -/
theorem exists_vertex_of_isPullback (sq : IsPullback a q p b) {x : X _⦋0⦌} {t : T _⦋0⦌}
    (h : p.app _ x = b.app _ t) : ∃ z : P _⦋0⦌, a.app _ z = x ∧ q.app _ z = t := by
  have w : SSet.yonedaEquiv.symm x ≫ p = SSet.yonedaEquiv.symm t ≫ b := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  refine ⟨SSet.yonedaEquiv (sq.lift _ _ w), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]

/-- An edge of a strict pullback is given by two edges with the same image. -/
theorem exists_edge_of_isPullback (sq : IsPullback a q p b) {x y : P _⦋0⦌}
    (e : Edge (a.app _ x) (a.app _ y)) (f : Edge (q.app _ x) (q.app _ y))
    (h : p.app _ e.edge = b.app _ f.edge) : ∃ l : Edge x y, l.map a = e ∧ l.map q = f := by
  have w : SSet.yonedaEquiv.symm e.edge ≫ p = SSet.yonedaEquiv.symm f.edge ≫ b := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  let l := SSet.yonedaEquiv (sq.lift _ _ w)
  have h₁ : a.app _ l = e.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have h₂ : q.app _ l = f.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  have ext {v w : P _⦋0⦌} (hv : a.app _ v = a.app _ w) (hv' : q.app _ v = q.app _ w) : v = w := by
    apply SSet.yonedaEquiv.symm.injective
    apply sq.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hv]
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hv']
  refine ⟨Edge.mk l (ext ?_ ?_) (ext ?_ ?_), Edge.ext h₁, Edge.ext h₂⟩
  · rw [SSet.δ_naturality_apply, h₁, e.src_eq]
  · rw [SSet.δ_naturality_apply, h₂, f.src_eq]
  · rw [SSet.δ_naturality_apply, h₁, e.tgt_eq]
  · rw [SSet.δ_naturality_apply, h₂, f.tgt_eq]

end Pullback

variable [X.Quasicategory] [S.Quasicategory] {p : X ⟶ S}

/-- **Transport of the source.** Let `p` be a categorical fibration and let `u : s ⟶ p(y)` be an
equivalence. There is an equivalence `k : y₁ ⟶ y` with `p(y₁) = s`, and every edge `d` with source
`y` has a composite with `k` over each composite of `u` and `p(d)`. -/
theorem exists_source_transport (hp : IsCategoricalFibration p) {y : X _⦋0⦌} {s : S _⦋0⦌}
    (u : Edge s (p.app _ y)) (hu : Nonempty u.InvStruct) :
    ∃ (y₁ : X _⦋0⦌) (k : Edge y₁ y), Nonempty k.InvStruct ∧ p.app _ y₁ = s ∧
      ∀ (z : X _⦋0⦌) (d : Edge y z) (v : Edge s (p.app _ z)),
        Nonempty (Edge.CompStruct u (d.map p) v) →
          ∃ d₁ : Edge y₁ z, Nonempty (Edge.CompStruct k d d₁) ∧ p.app _ d₁.edge = v.edge := by
  obtain ⟨ip, lift⟩ := (isCategoricalFibration_iff_exists_edge p).1 hp
  obtain ⟨I⟩ := hu
  have hu : IsIso (homMk u) := (isIso_homMk_iff_nonempty_invStruct u).2 ⟨I⟩
  have hI : homMk I.inv ≫ homMk u = 𝟙 _ := by
    rw [homMk_comp_homMk I.invHomId, HomotopyCategory.homMk_id]
  have hv : IsIso (homMk I.inv) := ⟨homMk u, hI, by
    rw [homMk_comp_homMk I.homInvId, HomotopyCategory.homMk_id]⟩
  obtain ⟨y₁, l, hl, hl'⟩ := lift y s I.inv ((isEquivalenceEdge_edge_iff _).2 hv)
  obtain rfl : p.app _ y₁ = s :=
    (l.map p).tgt_eq.symm.trans ((congrArg (S.δ 0) hl').trans I.inv.tgt_eq)
  have hl : IsIso (homMk l) := (isEquivalenceEdge_edge_iff l).1 hl
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Edge y₁ y, homMk k₀ = inv (homMk l) :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (inv (homMk l))
  obtain ⟨k, hk, hk'⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration p k₀ u (by
      have h : homMk (l.map p) = homMk I.inv := congrArg homMk (Edge.ext hl')
      have h' : homMk (l.map p) ≫ homMk (k₀.map p) = 𝟙 _ := by
        obtain ⟨τ⟩ := nonempty_compStruct_iff.2 (show homMk l ≫ homMk k₀ = homMk (Edge.id y) by
          rw [hk₀, IsIso.hom_inv_id, HomotopyCategory.homMk_id])
        rw [homMk_comp_homMk (τ.map p), Edge.map_id, HomotopyCategory.homMk_id]
      rw [h] at h'
      exact (cancel_epi (homMk I.inv)).1 (h'.trans hI.symm))
  have hkk : IsIso (homMk k) := by
    rw [hk', hk₀]
    infer_instance
  refine ⟨y₁, k, (isIso_homMk_iff_nonempty_invStruct k).1 hkk, rfl, fun z d v ⟨τ⟩ ↦ ?_⟩
  subst hk
  exact exists_compStruct_map_eq p k d τ

end HigherAlgebra.Quasicategory
