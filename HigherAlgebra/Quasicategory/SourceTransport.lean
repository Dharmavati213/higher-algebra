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

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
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
equivalence. There is an equivalence `k : y₁ ⟶ y` over `u`, and every edge `d` with source
`y` has a composite with `k` over each composite of `u` and `p(d)`. -/
theorem exists_source_transport (hp : IsCategoricalFibration p) {y : X _⦋0⦌} {s : S _⦋0⦌}
    (u : Edge s (p.app _ y)) (hu : Nonempty u.InvStruct) :
    ∃ (y₁ : X _⦋0⦌) (k : Edge y₁ y), Nonempty k.InvStruct ∧ p.app _ y₁ = s ∧ p.app _ k.edge = u.edge ∧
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
  refine ⟨y₁, k, (isIso_homMk_iff_nonempty_invStruct k).1 hkk, rfl, congrArg Edge.edge hk, fun z d v ⟨τ⟩ ↦ ?_⟩
  subst hk
  exact exists_compStruct_map_eq p k d τ

/-- The edge of a product with given components. -/
private def prodEdge {C D : SSet.{u}} {a b : C _⦋0⦌} {m n : D _⦋0⦌} (e : Edge a b) (f : Edge m n) :
    Edge (X := C ⊗ D) (a, m) (b, n) :=
  Edge.mk (X := C ⊗ D) (e.edge, f.edge) (Prod.ext e.src_eq f.src_eq) (Prod.ext e.tgt_eq f.tgt_eq)

/-- The triangle of a product with given components. -/
private def prodCompStruct {C D : SSet.{u}} {a b c : C _⦋0⦌} {m n o : D _⦋0⦌} {e : Edge a b}
    {f : Edge b c} {g : Edge a c} {e' : Edge m n} {f' : Edge n o} {g' : Edge m o}
    (τ : Edge.CompStruct e f g) (σ : Edge.CompStruct e' f' g') :
    Edge.CompStruct (prodEdge e e') (prodEdge f f') (prodEdge g g') :=
  Edge.CompStruct.mk (X := C ⊗ D) (τ.simplex, σ.simplex) (Prod.ext τ.d₂ σ.d₂)
    (Prod.ext τ.d₀ σ.d₀) (Prod.ext τ.d₁ σ.d₁)

/-- **Transport of one component of the source.** Let `p : X ⟶ C ⊗ D` be a categorical fibration and
let `u : c ⟶ c'` be an equivalence whose target is the component of `p(y)` in `C`. There is an
equivalence `k : y₁ ⟶ y` over `u` and over a degenerate edge of `D`. Every edge `d` with source `y`
has a composite with `k` whose component in `C` is a prescribed composite and whose component in `D`
is that of `d`. -/
theorem exists_source_transport_prod {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {p : X ⟶ C ⊗ D} (hp : IsCategoricalFibration p) {y : X _⦋0⦌} {c : C _⦋0⦌}
    (u : Edge c ((p ≫ fst C D).app _ y)) (hu : Nonempty u.InvStruct) :
    ∃ (y₁ : X _⦋0⦌) (k : Edge y₁ y), Nonempty k.InvStruct ∧ (p ≫ fst C D).app _ y₁ = c ∧
      (p ≫ snd C D).app _ k.edge = D.σ 0 ((p ≫ snd C D).app _ y) ∧
      ∀ (z : X _⦋0⦌) (d : Edge y z) (v : Edge c ((p ≫ fst C D).app _ z)),
        Nonempty (Edge.CompStruct u (d.map (p ≫ fst C D)) v) →
          ∃ d₁ : Edge y₁ z, Nonempty (Edge.CompStruct k d d₁) ∧
            (p ≫ fst C D).app _ d₁.edge = v.edge ∧
            (p ≫ snd C D).app _ d₁.edge = (p ≫ snd C D).app _ d.edge := by
  obtain ⟨I⟩ := hu
  let m := (p ≫ snd C D).app _ y
  let U : Edge (X := C ⊗ D) (c, m) (p.app _ y) := prodEdge u (Edge.id m)
  have hU : Nonempty U.InvStruct :=
    ⟨⟨prodEdge I.inv (Edge.id m), prodCompStruct I.homInvId (Edge.CompStruct.idCompId m),
      prodCompStruct I.invHomId (Edge.CompStruct.idCompId m)⟩⟩
  have : (C ⊗ D).Quasicategory := quasicategory_of_innerFibration (snd C D)
  obtain ⟨y₁, k, hk, hy, hk', H⟩ := exists_source_transport hp U hU
  refine ⟨y₁, k, hk, congrArg Prod.fst hy, congrArg Prod.snd hk', fun z d v ⟨τ⟩ ↦ ?_⟩
  let V : Edge (X := C ⊗ D) (c, m) (p.app _ z) := prodEdge v (d.map (p ≫ snd C D))
  obtain ⟨d₁, hd₁, h⟩ := H z d V
    ⟨prodCompStruct τ (Edge.CompStruct.idComp (d.map (p ≫ snd C D)))⟩
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact ⟨d₁, hd₁, h₁, h₂⟩

end HigherAlgebra.Quasicategory
