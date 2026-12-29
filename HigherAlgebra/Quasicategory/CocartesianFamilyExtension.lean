module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter5.CocartesianSectionPullback
import HigherToposTheory.Chapter5.RelativeAssociatedCylinder
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Families of coCartesian edges over one edge

Let `p : X ⟶ S` be a map of simplicial sets and `g` an edge of `S`. A homotopy `H : A ⊗ Δ[1] ⟶ X`
over `g` is a family of coCartesian edges (`IsCocartesianFamily`) if it is a coCartesian edge at
each object of `A`.

Let `p` be a coCartesian fibration. A family on `A` extends along each monomorphism `A ⟶ B` as soon
as its start does (`IsCocartesianFamily.exists_extension`). In a homotopy over a quasicategory, the
property to be a coCartesian edge at an object is invariant under equivalences of the objects
(`isCocartesianEdge_of_invStruct`).
In the homotopy category, the edges of a homotopy form commutative squares
(`homMk_map_comp_homMk_of_cylinder`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S A B : SSet.{u}} {p : X ⟶ S}

/-- The composite of the constant map to the first vertex of `Δ[1]` with an edge is constant at the
source of the edge. -/
theorem const_zero_comp_edge {s t : S _⦋0⦌} (g : Edge s t) (A : SSet.{u}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm g.edge =
      SSet.const s := by
  have h := g.δ_one_yonedaEquiv_symm
  rw [SSet.yonedaEquiv_symm_zero, stdSimplex.δ_one_eq_const] at h
  simpa only [← Category.assoc, SSet.comp_const] using
    congrArg (stdSimplex.isTerminalObj₀.from A ≫ ·) h

/-- The composite of the constant map to the last vertex of `Δ[1]` with an edge is constant at the
target of the edge. -/
theorem const_one_comp_edge {s t : S _⦋0⦌} (g : Edge s t) (A : SSet.{u}) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]) ≫ SSet.yonedaEquiv.symm g.edge =
      SSet.const t := by
  have h := g.δ_zero_yonedaEquiv_symm
  rw [SSet.yonedaEquiv_symm_zero, stdSimplex.δ_zero_eq_const] at h
  simpa only [← Category.assoc, SSet.comp_const] using
    congrArg (stdSimplex.isTerminalObj₀.from A ≫ ·) h

/-- The homotopy `H` is a family of coCartesian edges over the edge `g`. -/
structure IsCocartesianFamily (p : X ⟶ S) (g : (Δ[1] : SSet.{u}) ⟶ S) (H : A ⊗ Δ[1] ⟶ X) :
    Prop where
  comp_eq : H ≫ p = snd _ _ ≫ g
  isCocartesianEdge (a : A _⦋0⦌) : IsCocartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ H)

/-- Families of coCartesian edges can be restricted. -/
theorem IsCocartesianFamily.whiskerRight_comp {g : (Δ[1] : SSet.{u}) ⟶ S} {H : B ⊗ Δ[1] ⟶ X}
    (h : IsCocartesianFamily p g H) (j : A ⟶ B) : IsCocartesianFamily p g (j ▷ Δ[1] ≫ H) where
  comp_eq := by
    rw [Category.assoc, h.comp_eq, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  isCocartesianEdge a := by
    have := h.isCocartesianEdge (j.app _ a)
    rwa [← SSet.const_comp, ← CartesianMonoidalCategory.lift_whiskerRight, Category.assoc] at this

open HigherToposTheory HigherToposTheory.CocartesianSliceExponentials
  HigherToposTheory.IntervalCorrespondence in
/-- In a coCartesian fibration, a family of coCartesian edges extends along a monomorphism if its
start does. -/
theorem IsCocartesianFamily.exists_extension (hp : IsCocartesianFibration p)
    {g : (Δ[1] : SSet.{u}) ⟶ S} (j : A ⟶ B) [Mono j] {b : B ⟶ X}
    (hb : b ≫ p = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ g) {K : A ⊗ Δ[1] ⟶ X}
    (hK : IsCocartesianFamily p g K) (h₀ : ι₀ ≫ K = j ≫ b) :
    ∃ L : B ⊗ Δ[1] ⟶ X, IsCocartesianFamily p g L ∧ ι₀ ≫ L = b ∧ j ▷ Δ[1] ≫ L = K := by
  let π : pullback p g ⟶ Δ[1] := pullback.snd p g
  have sq : IsPullback (pullback.fst p g) π p g := IsPullback.of_hasPullback _ _
  have hπ : IsCocartesianFibration π := (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback sq
      ((isCocartesianFibration_iff_shared p).1 hp))
  let M := strictSectionIntervalCorrespondence π
  have : IsIso M.target := inferInstanceAs (IsIso (𝟙 _))
  let f : B ⟶ correspondenceFiber π 0 := pullback.lift (sq.lift b _ hb)
    (stdSimplex.isTerminalObj₀.from _) (by rw [sq.lift_snd, SSet.comp_const])
  have hf : f ≫ M.sourceInclusion = sq.lift b _ hb :=
    (congrArg (f ≫ ·) (Category.id_comp _)).trans (pullback.lift_fst _ _ _)
  let K' : A ⊗ Δ[1] ⟶ pullback p g := sq.lift K (snd _ _) hK.comp_eq
  let a : A ⟶ correspondenceFiber π 1 := pullback.lift (ι₁ ≫ K')
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, sq.lift_snd, ι₁_snd, SSet.comp_const])
  have ha : a ≫ M.targetInclusion = ι₁ ≫ K' :=
    (congrArg (a ≫ ·) (Category.id_comp _)).trans (pullback.lift_fst _ _ _)
  have h₀' : ι₀ ≫ K' = j ≫ sq.lift b _ hb := by
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, h₀, Category.assoc, sq.lift_fst]
    · rw [Category.assoc, sq.lift_snd, ι₀_snd, Category.assoc, sq.lift_snd, SSet.comp_const]
  let C : M.Cylinder (j ≫ f ≫ M.sourceInclusion) (a ≫ M.targetInclusion) :=
    ⟨K', sq.lift_snd _ _ _, by rw [hf]; exact h₀', by rw [ha]; rfl⟩
  obtain ⟨G, L, -, hL, hc⟩ := M.exists_relative_cocartesianCylinder hπ j f a C fun v ↦ by
    refine (isCocartesianEdge_iff_of_isPullback hp sq _).2 ?_
    have e : (lift (SSet.const v) (𝟙 _) ≫ K') ≫ pullback.fst p g =
        lift (SSet.const v) (𝟙 _) ≫ K := by rw [Category.assoc, sq.lift_fst]
    exact e ▸ hK.isCocartesianEdge v
  obtain ⟨L', hL'⟩ : ∃ L' : B ⊗ Δ[1] ⟶ pullback p g, L' = L.hom := ⟨_, rfl⟩
  have b₀ : L' ≫ π = snd _ _ := by rw [hL']; exact L.over
  have b₁ : ι₀ ≫ L' = sq.lift b _ hb := by rw [hL']; exact L.atSource.trans hf
  have b₂ : j ▷ Δ[1] ≫ L' = K' := by rw [hL']; exact hL
  have b₃ (v) : IsCocartesianEdge π (lift (SSet.const v) (𝟙 _) ≫ L') := by rw [hL']; exact hc v
  refine ⟨L' ≫ pullback.fst p g, ⟨?_, fun v ↦ ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, sq.w, ← Category.assoc, b₀]
  · rw [← Category.assoc]
    exact (isCocartesianEdge_iff_of_isPullback hp sq _).1 (b₃ v)
  · rw [← Category.assoc, b₁, sq.lift_fst]
  · rw [← Category.assoc, b₂]
    exact sq.lift_fst _ _ _

/-! ### Invariance under equivalences -/

/-- The nondegenerate edge of `Δ[1]`. -/
private def intervalEdge : Edge (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 _))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id, stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const])

/-- A pair of edges, as an edge of the product. -/
private def prodEdge {a a' : A _⦋0⦌} (h : Edge a a') {s s' : (Δ[1] : SSet.{u}) _⦋0⦌}
    (g : Edge s s') : Edge (X := A ⊗ Δ[1]) (a, s) (a', s') :=
  Edge.mk (X := A ⊗ Δ[1]) (h.edge, g.edge)
    (Prod.ext h.src_eq g.src_eq) (Prod.ext h.tgt_eq g.tgt_eq)

/-- A pair of triangles, as a triangle of the product. -/
private def prodCompStruct {a₀ a₁ a₂ : A _⦋0⦌} {h₀₁ : Edge a₀ a₁} {h₁₂ : Edge a₁ a₂}
    {h₀₂ : Edge a₀ a₂} (σ : Edge.CompStruct h₀₁ h₁₂ h₀₂) {s₀ s₁ s₂ : (Δ[1] : SSet.{u}) _⦋0⦌}
    {g₀₁ : Edge s₀ s₁} {g₁₂ : Edge s₁ s₂} {g₀₂ : Edge s₀ s₂} (τ : Edge.CompStruct g₀₁ g₁₂ g₀₂) :
    Edge.CompStruct (prodEdge h₀₁ g₀₁) (prodEdge h₁₂ g₁₂) (prodEdge h₀₂ g₀₂) :=
  Edge.CompStruct.mk (X := A ⊗ Δ[1]) (e₀₁ := prodEdge h₀₁ g₀₁) (e₁₂ := prodEdge h₁₂ g₁₂)
    (e₀₂ := prodEdge h₀₂ g₀₂) (σ.simplex, τ.simplex)
    (Prod.ext σ.d₂ τ.d₂) (Prod.ext σ.d₀ τ.d₀) (Prod.ext σ.d₁ τ.d₁)

/-- The image under a homotopy of a pair of edges. -/
private def pairEdge (K : A ⊗ Δ[1] ⟶ X) {a a' : A _⦋0⦌} (h : Edge a a')
    {s s' : (Δ[1] : SSet.{u}) _⦋0⦌} (g : Edge s s') :
    Edge (K.app (op ⦋0⦌) (a, s)) (K.app (op ⦋0⦌) (a', s')) :=
  (prodEdge h g).map K

/-- The edge of a homotopy at an object is the image of a pair of a degenerate edge and the
nondegenerate edge of `Δ[1]`. -/
private theorem pairEdge_id_intervalEdge (K : A ⊗ Δ[1] ⟶ X) (c : A _⦋0⦌) :
    SSet.yonedaEquiv.symm (pairEdge K (Edge.id c) intervalEdge).edge =
      lift (SSet.const c) (𝟙 _) ≫ K := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  refine congrArg (K.app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.map k.op c) (Subsingleton.elim _ _)

/-- In a homotopy, the property to be a coCartesian edge at an object is preserved by an
equivalence of the object. -/
theorem isCocartesianEdge_of_invStruct [S.Quasicategory] [InnerFibration p] (K : A ⊗ Δ[1] ⟶ X)
    {a a' : A _⦋0⦌} (h : Edge a a') (hi : Nonempty h.InvStruct)
    (ha : IsCocartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ K)) :
    IsCocartesianEdge p (lift (SSet.const a') (𝟙 _) ≫ K) := by
  have inv (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
      IsCocartesianEdge p (SSet.yonedaEquiv.symm (pairEdge K h (Edge.id s)).edge) := by
    let f : A ⟶ A ⊗ Δ[1] := lift (𝟙 A) (SSet.const s)
    have e : (pairEdge K h (Edge.id s)).edge = (h.map (f ≫ K)).edge :=
      congrArg (K.app (op ⦋1⦌)) (Prod.ext rfl
        (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ (Δ[1] : SSet.{u}).map k.op s) (Subsingleton.elim _ _)))
    rw [e]
    exact (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _
        (hi.map fun J ↦ (J.map (f ≫ K)).ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm))
  have h₁ := (isCocartesianEdge_iff_of_compStruct (p := p) ((prodCompStruct
    (Edge.CompStruct.idComp h) (Edge.CompStruct.compId intervalEdge)).map K)
      ((congrArg _ (pairEdge_id_intervalEdge K a)).mpr ha)).1 (inv _)
  rw [← pairEdge_id_intervalEdge]
  exact (isCocartesianEdge_iff_of_compStruct (p := p) ((prodCompStruct
    (Edge.CompStruct.compId h) (Edge.CompStruct.idComp intervalEdge)).map K) (inv _)).2 h₁

/-! ### Naturality in the homotopy category -/

open SSet.HomotopyCategory (homMk homMk_comp_homMk) in
/-- Let `K` be a homotopy from `g₀` to `g₁`, let `h : a ⟶ a'` be an edge, and let `d` and `d'` be
the edges of `K` at `a` and at `a'`. Then the square of these edges commutes in the homotopy
category. -/
theorem homMk_map_comp_homMk_of_cylinder (K : A ⊗ Δ[1] ⟶ X) {g₀ g₁ : A ⟶ X} (h₀ : ι₀ ≫ K = g₀)
    (h₁ : ι₁ ≫ K = g₁) {a a' : A _⦋0⦌} (h : Edge a a')
    {d : Edge (g₀.app (op ⦋0⦌) a) (g₁.app (op ⦋0⦌) a)}
    {d' : Edge (g₀.app (op ⦋0⦌) a') (g₁.app (op ⦋0⦌) a')}
    (hd : SSet.yonedaEquiv.symm d.edge = lift (SSet.const a) (𝟙 _) ≫ K)
    (hd' : SSet.yonedaEquiv.symm d'.edge = lift (SSet.const a') (𝟙 _) ≫ K) :
    homMk (h.map g₀) ≫ homMk d' = homMk d ≫ homMk (h.map g₁) := by
  subst h₀ h₁
  have hc (c : A _⦋0⦌) {d : Edge ((ι₀ ≫ K).app (op ⦋0⦌) c) ((ι₁ ≫ K).app (op ⦋0⦌) c)}
      (hd : SSet.yonedaEquiv.symm d.edge = lift (SSet.const c) (𝟙 _) ≫ K) :
      d = pairEdge K (Edge.id c) intervalEdge :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hd.trans (pairEdge_id_intervalEdge K c).symm))
  have e (i : Fin 2) (h : Edge a a') :
      (pairEdge K h (Edge.id (stdSimplex.obj₀Equiv.symm i))).edge =
        K.app (op ⦋1⦌) (h.edge, SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm i))) :=
    congrArg (K.app (op ⦋1⦌)) (Prod.ext rfl
      (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ ↦ (Δ[1] : SSet.{u}).map k.op (stdSimplex.obj₀Equiv.symm i))
        (Subsingleton.elim _ _)))
  have e₀ : h.map (ι₀ ≫ K) = pairEdge K h (Edge.id (stdSimplex.obj₀Equiv.symm 0)) :=
    Edge.ext (e 0 h).symm
  have e₁ : h.map (ι₁ ≫ K) = pairEdge K h (Edge.id (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.ext (e 1 h).symm
  rw [hc a hd, hc a' hd', e₀, e₁]
  exact (homMk_comp_homMk ((prodCompStruct (Edge.CompStruct.compId h)
    (Edge.CompStruct.idComp intervalEdge)).map K)).trans (homMk_comp_homMk ((prodCompStruct
      (Edge.CompStruct.idComp h) (Edge.CompStruct.compId intervalEdge)).map K)).symm

end HigherAlgebra.Quasicategory
