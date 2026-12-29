module

public import HigherToposTheory.Chapter2.CocartesianEdges
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Uniqueness of coCartesian lifts

Let `p : X ⟶ S` be a map of simplicial sets. Two edges of `X` with the same source and the same
image in `S` differ by an edge over a degenerate edge, as soon as the first one is `p`-coCartesian.
If `p` is an inner fibration over a quasicategory and both edges are `p`-coCartesian, this edge is
invertible.

As an application, coCartesian edges of a base change can be detected: if the image in `S` of a
coCartesian edge of the base change has some coCartesian lift with the right source, then the
image of the edge in `X` is coCartesian.
-/

public section

open CategoryTheory HigherToposTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} {p : X ⟶ S}

private lemma firstOuterHornInitialEdge_zero :
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} 0 = horn₂₀.ι₀₁.{u} := by
  rw [← cancel_mono (horn 2 0).ι]
  refine (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι 0).trans ?_
  rw [horn₂₀.ι₀₁, horn.ι_ι]
  exact congrArg stdSimplex.map (by decide)

/-- Let `g` be a `p`-coCartesian edge and `f` an edge with the same source. Every triangle of the
base with first edge `p(g)` and long edge `p(f)` lifts to a triangle with first edge `g` and long
edge `f`. -/
theorem exists_triangle_of_isCocartesianEdge {g : (Δ[1] : SSet.{u}) ⟶ X}
    (hg : IsCocartesianEdge p g) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hfg : stdSimplex.δ 1 ≫ g = stdSimplex.δ 1 ≫ f) (c : (Δ[2] : SSet.{u}) ⟶ S)
    (hc₂ : stdSimplex.δ 2 ≫ c = g ≫ p) (hc₁ : stdSimplex.δ 1 ≫ c = f ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      stdSimplex.δ 2 ≫ σ = g ∧ stdSimplex.δ 1 ≫ σ = f ∧ σ ≫ p = c := by
  let H := horn₂₀.isPushout.{u}
  let d := H.desc g f hfg
  have hd₂ : horn₂₀.ι₀₁ ≫ d = g := H.inl_desc _ _ _
  have hd₁ : horn₂₀.ι₀₂ ≫ d = f := H.inr_desc _ _ _
  have sq : CommSq d (horn 2 0).ι p c := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₂, ← Category.assoc, horn.ι_ι, hc₂]
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hc₁]⟩
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p g).1 hg 0 sq
    (by rw [firstOuterHornInitialEdge_zero]; exact hd₂)).exists_lift
  have hl : (horn 2 (0 : Fin 3)).ι ≫ l.l = d := l.fac_left
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hl]
    exact hd₂
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hl]
    exact hd₁

/-- Two edges with the same source and the same image in the base, the first one coCartesian,
differ by an edge over a degenerate edge. -/
theorem exists_edge_of_isCocartesianEdge {y z z' : X _⦋0⦌} (e : Edge y z) (e' : Edge y z')
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (h : p.app _ e.edge = p.app _ e'.edge) :
    ∃ k : Edge z z', Nonempty (Edge.CompStruct e k e') ∧
      p.app _ k.edge = S.σ 0 (p.app _ z) := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := exists_triangle_of_isCocartesianEdge he
    (SSet.yonedaEquiv.symm e'.edge)
    (by rw [e'.δ_one_yonedaEquiv_symm, e.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm (S.σ 1 (p.app _ e.edge)))
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (S.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _))
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, ← h]
        exact congrArg _ (S.δ_comp_σ_self_apply (i := (1 : Fin 2)) _))
  let t := SSet.yonedaEquiv σ
  have h₂' : X.δ (2 : Fin 3) t = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂, Equiv.apply_symm_apply]
  have h₁' : X.δ (1 : Fin 3) t = e'.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  let k : Edge z z' := Edge.mk (X.δ (0 : Fin 3) t)
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 1 by decide) t).symm.trans
      ((congrArg _ h₂').trans e.tgt_eq))
    ((X.δ_comp_δ_apply (show (0 : Fin 2) ≤ 0 by decide) t).symm.trans
      ((congrArg _ h₁').trans e'.tgt_eq))
  refine ⟨k, ⟨Edge.CompStruct.mk t h₂' rfl h₁'⟩, ?_⟩
  change p.app (op ⦋1⦌) (X.δ (0 : Fin 3) t) = _
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hσ,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  refine (S.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)
    (p.app _ e.edge)).trans ?_
  rw [← SSet.δ_naturality_apply, e.tgt_eq]

variable [S.Quasicategory] [InnerFibration p]

/-- In a triangle with coCartesian first edge, the last edge is coCartesian exactly when the long
edge is. -/
theorem isCocartesianEdge_iff_of_compStruct {x y z : X _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (τ : Edge.CompStruct e f g)
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm f.edge) ↔
      IsCocartesianEdge p (SSet.yonedaEquiv.symm g.edge) := by
  rw [isCocartesianEdge_iff_shared] at he ⊢
  rw [isCocartesianEdge_iff_shared]
  have h := isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first
    p (SSet.yonedaEquiv.symm τ.simplex) (by rwa [stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₂])
  rwa [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, τ.d₀, τ.d₁] at h

omit [S.Quasicategory] [InnerFibration p] in
/-- The opposite of the edge classified by a simplex `f` is classified by the opposite of `f`. -/
theorem opEdgeMap_yonedaEquiv_symm (f : X _⦋1⦌) :
    LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm f) =
      SSet.yonedaEquiv.symm (opObjEquiv.symm f) := by
  apply SSet.yonedaEquiv.injective
  rw [LeanFormalizations.Quasicategories.opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map,
    Equiv.apply_symm_apply]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.objEquiv.injective
    ext j : 3
    fin_cases j <;> rfl
  change SSet.opObjEquiv.symm ((SSet.yonedaEquiv.symm f).app _
    (SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv))) = _
  rw [h]
  exact congrArg _ (SSet.yonedaEquiv.apply_symm_apply f)

/-- A coCartesian edge with invertible image is invertible. -/
theorem nonempty_invStruct_of_isCocartesianEdge {x y : X _⦋0⦌} (f : Edge x y)
    (hf : IsCocartesianEdge p (SSet.yonedaEquiv.symm f.edge))
    (hm : Nonempty (f.map p).InvStruct) : Nonempty f.InvStruct := by
  let : InnerFibration (opFunctor.map p) := (innerFibration_iff _).2
    ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations p).1
      (mem_innerFibrations p))
  let : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have h : IsCartesianEdge (opFunctor.map p)
    (LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm f.edge)) := hf
  rw [isCartesianEdge_iff_shared] at h
  rw [opEdgeMap_yonedaEquiv_symm] at h
  have hm' := LeanFormalizations.Quasicategories.nonempty_invStruct_op (f.map p).edge
    ⟨hm.some.ofEq rfl⟩
  obtain ⟨I⟩ := LeanFormalizations.Quasicategories.nonempty_invStruct_op _
    ((LeanFormalizations.Quasicategories.invStruct_iff_isCartesianEdge_and_invStruct_map
      (opFunctor.map p) (Edge.mk' (opObjEquiv.symm f.edge : X.op _⦋1⦌))).2
      ⟨h, hm'.map fun I ↦ I.ofEq rfl⟩)
  exact ⟨(I.map (opFunctorCompOpFunctorIso.hom.app X)).ofEq rfl⟩

/-- Two coCartesian edges with the same source and the same image in the base differ by an
invertible edge over a degenerate edge. -/
theorem exists_invStruct_of_isCocartesianEdge {y z z' : X _⦋0⦌} (e : Edge y z) (e' : Edge y z')
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (he' : IsCocartesianEdge p (SSet.yonedaEquiv.symm e'.edge))
    (h : p.app _ e.edge = p.app _ e'.edge) :
    ∃ k : Edge z z', Nonempty k.InvStruct ∧ Nonempty (Edge.CompStruct e k e') ∧
      p.app _ k.edge = S.σ 0 (p.app _ z) := by
  obtain ⟨k, ⟨τ⟩, hk⟩ := exists_edge_of_isCocartesianEdge e e' he h
  exact ⟨k, nonempty_invStruct_of_isCocartesianEdge (p := p) k
    ((isCocartesianEdge_iff_of_compStruct τ he).2 he')
    ⟨(Edge.InvStruct.invStructId _).ofEq hk.symm⟩, ⟨τ⟩, hk⟩

/-- Let `a : P ⟶ X` be the projection of a base change of `p`. A coCartesian edge `d` of `P` has a
coCartesian image in `X` as soon as the image of `d` in the base `S` has some coCartesian lift with
the source of `a(d)`. -/
theorem isCocartesianEdge_map_of_isPullback {P T : SSet.{u}} [T.Quasicategory] {a : P ⟶ X}
    {q : P ⟶ T} {b : T ⟶ S} (sq : IsPullback a q p b) {x y : P _⦋0⦌} (d : Edge x y)
    (hd : IsCocartesianEdge q (SSet.yonedaEquiv.symm d.edge)) {y' : X _⦋0⦌}
    (e : Edge (a.app _ x) y') (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (h : p.app _ e.edge = b.app _ (q.app _ d.edge)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm (d.map a).edge) := by
  have : InnerFibration q := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  have hc : SSet.yonedaEquiv.symm e.edge ≫ p = SSet.yonedaEquiv.symm (q.app _ d.edge) ≫ b := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  let l := sq.lift _ _ hc
  have t₁ : a.app _ (SSet.yonedaEquiv l) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have t₂ : q.app _ (SSet.yonedaEquiv l) = q.app _ d.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  have hsrc : P.δ 1 (SSet.yonedaEquiv l) = x := by
    apply SSet.yonedaEquiv.symm.injective
    apply sq.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, SSet.δ_naturality_apply, t₁,
        e.src_eq]
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, SSet.δ_naturality_apply, t₂,
        ← SSet.δ_naturality_apply, d.src_eq]
  let e₁ : Edge x (P.δ 0 (SSet.yonedaEquiv l)) := Edge.mk (SSet.yonedaEquiv l) hsrc rfl
  have he₁ : IsCocartesianEdge q (SSet.yonedaEquiv.symm e₁.edge) := by
    rw [isCocartesianEdge_iff_shared] at he ⊢
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq
    rwa [SSet.yonedaEquiv_symm_comp, show a.app _ e₁.edge = e.edge from t₁]
  obtain ⟨k, ⟨I⟩, ⟨τ⟩, -⟩ := exists_invStruct_of_isCocartesianEdge e₁ d he₁ hd t₂
  refine (isCocartesianEdge_iff_of_compStruct (τ.map a) ?_).1 ?_
  · rwa [show (e₁.map a).edge = e.edge from t₁]
  · exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _
        ⟨(I.map a).ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩)

end HigherAlgebra.Quasicategory
