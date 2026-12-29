module

public import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter3.CovariantMappingSimplexApproximation
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Transport between fibers along one edge

Let `p : X ⟶ S` be an inner fibration over a quasicategory and `f` an edge of `S` from `s` to `t`.
Suppose that every object over `s` is the source of a coCartesian edge over `f`. Then these edges
can be chosen in a family: there are a map from the fiber over `s` to the fiber over `t` and a
homotopy over `f` from the first fiber inclusion to its composite with this map, and the homotopy
is a coCartesian edge at each object.

Nothing is assumed about the other edges of `S`. The proof pulls `p` back along `f`. The pullback
is a coCartesian fibration over `Δ[1]`, so lifts over it exist in families, and its coCartesian
edges over the nondegenerate edge of `Δ[1]` are coCartesian in `X`.
-/

public section

open CategoryTheory HigherToposTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X S : SSet.{u}} [S.Quasicategory] {p : X ⟶ S} [InnerFibration p]

omit [S.Quasicategory] in
/-- The base change to `Δ[1]` along an edge with coCartesian lifts is a coCartesian fibration. -/
private theorem isCocartesianFibration_pullback_snd {b : (Δ[1] : SSet.{u}) ⟶ S}
    (h : HasCocartesianLiftsOver p b) : IsCocartesianFibration (pullback.snd p b) := by
  have sq := IsPullback.of_hasPullback p b
  have : InnerFibration (pullback.snd p b) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  apply isCocartesianFibration_of_consecutive_lifts (n := 1)
  intro i x hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h₁ : consecutiveSimplexEdge (0 : Fin 1) = 𝟙 (Δ[1] : SSet.{u}) := by
    refine (congrArg stdSimplex.map ?_).trans (stdSimplex.map_id ⦋1⦌)
    ext j
    fin_cases j <;> rfl
  rw [h₁] at hx ⊢
  obtain ⟨l, hl, hl', hc⟩ := h (x ≫ pullback.fst p b) (by
    rw [Category.assoc, sq.w, reassoc_of% hx])
  have w : l ≫ p = 𝟙 _ ≫ b := hl'.trans (Category.id_comp b).symm
  refine ⟨sq.lift _ _ w, ?_, sq.lift_snd _ _ w, ?_⟩
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, hl]
    · rw [Category.assoc, sq.lift_snd, hx]
  · rw [isCocartesianEdge_iff_shared] at hc ⊢
    apply LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback sq
    rwa [sq.lift_fst]

/-- If every object over the source of `f` has a coCartesian lift of `f`, then there is a map `F`
between the fibers over the source and the target of `f`, together with a homotopy `H` over `f`
from the inclusion of the first fiber to its composite with `F`. The homotopy is a coCartesian edge
at each object. -/
theorem exists_fiber_transport {s t : S _⦋0⦌} (f : Edge s t)
    (h : HasCocartesianLiftsOver p (SSet.yonedaEquiv.symm f.edge)) :
    ∃ (F : pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ⟶
        pullback p (SSet.const t : (Δ[0] : SSet.{u}) ⟶ S))
      (H : pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ⊗ Δ[1] ⟶ X),
      ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
      ∀ c, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H) := by
  have hb₀ := f.δ_one_yonedaEquiv_symm
  have hb₁ := f.δ_zero_yonedaEquiv_symm
  rw [SSet.yonedaEquiv_symm_zero] at hb₀ hb₁
  let b := SSet.yonedaEquiv.symm f.edge
  let P := pullback p b
  let a : P ⟶ X := pullback.fst p b
  let q : P ⟶ Δ[1] := pullback.snd p b
  have sq : IsPullback a q p b := IsPullback.of_hasPullback p b
  let K := pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  have hi : (pullback.fst p (SSet.const s) : K ⟶ X) ≫ p =
      (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2)) ≫ b := by
    rw [Category.assoc, hb₀]
    exact pullback.condition.trans (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  obtain ⟨c, hc₀, hc₁, hc₂⟩ := MarkedSSet.exists_cocartesian_lift_leftCylinder
    (isCocartesianFibration_pullback_snd h) (sq.lift _ _ hi) (fst (Δ[1] : SSet.{u}) K)
    (by rw [CartesianMonoidalCategory.lift_fst]; exact sq.lift_snd _ _ hi)
  let β : K ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ K := lift (snd _ _) (fst _ _)
  let H := β ≫ c ≫ a
  have hH : H ≫ p = snd _ _ ≫ b := by
    simp only [H, Category.assoc, sq.w]
    rw [reassoc_of% hc₁, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  have hι₀ : ι₀ ≫ β = lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2))
      (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        ι₀_fst]
  have hH₁ : (ι₁ ≫ H) ≫ p = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const t := by
    rw [Category.assoc, hH, ← Category.assoc, ι₁_snd, ← hb₁, stdSimplex.δ_zero_eq_const,
      ← Category.assoc, SSet.comp_const]
  refine ⟨pullback.lift _ _ hH₁, H, ?_, (pullback.lift_fst _ _ _).symm, hH, fun v ↦ ?_⟩
  · change ι₀ ≫ β ≫ c ≫ a = _
    rw [← Category.assoc, hι₀, reassoc_of% hc₀, sq.lift_fst]
  · let d₀ : (Δ[1] : SSet.{u}) ⟶ P := lift (𝟙 _) (SSet.const v) ≫ c
    have e₁ : lift (SSet.const v) (𝟙 _) ≫ H = d₀ ≫ a := by
      have hβ : lift (SSet.const v) (𝟙 _) ≫ β = lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
            CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
      change lift (SSet.const v) (𝟙 _) ≫ β ≫ c ≫ a = _
      rw [← Category.assoc, hβ, ← Category.assoc]
    have hq₀ : d₀ ≫ q = 𝟙 _ := by
      rw [Category.assoc, hc₁, CartesianMonoidalCategory.lift_fst]
    let d := Edge.mk' (SSet.yonedaEquiv d₀)
    have hd : SSet.yonedaEquiv.symm d.edge = d₀ := Equiv.symm_apply_apply _ _
    obtain ⟨l, hl, hl', hlc⟩ := h (stdSimplex.δ 1 ≫ d₀ ≫ a) (by
      rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hq₀])
    let e : Edge (a.app _ (P.δ 1 (SSet.yonedaEquiv d₀)))
        (X.δ 0 (SSet.yonedaEquiv l)) := Edge.mk (SSet.yonedaEquiv l)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hl, ← stdSimplex.yonedaEquiv_δ_comp,
            SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl) rfl
    have := isCocartesianEdge_map_of_isPullback sq d (by rw [hd]; exact hc₂ v) e
      (by rwa [show SSet.yonedaEquiv.symm e.edge = l from Equiv.symm_apply_apply _ _])
      (by
        change p.app _ (SSet.yonedaEquiv l) = b.app _ (q.app _ (SSet.yonedaEquiv d₀))
        rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, hl', hq₀,
          Category.id_comp])
    rw [e₁]
    rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hd] at this

end HigherAlgebra.Quasicategory
