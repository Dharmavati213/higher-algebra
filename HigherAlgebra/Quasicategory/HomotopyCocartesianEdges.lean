module

public import HigherAlgebra.Quasicategory.NerveFiber
public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# CoCartesian edges in the homotopy category

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category and let
`e : a ⟶ b` be a coCartesian edge. We show that the class of `e` in the homotopy category of `X`
can be cancelled on the left: two edges `u, v : b ⟶ d` over the same morphism of `C` have the same
class if their composites with `e` have the same class
(`homMk_eq_of_isCocartesianEdge`). Together with the lifting of triangles along `e` this gives the
universal property of a coCartesian morphism in the homotopy category.

We also show that the inclusion of a fiber of `p` is faithful on homotopy categories
(`homMk_eq_of_nerveFiberι`).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (firstOuterHornInitialEdge firstOuterHornInitialEdge_ι)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X : SSet.{u}}

/-- Maps between standard simplices agree if they agree on vertices. -/
private theorem stdSimplex_hom_ext {m n : ℕ} {f g : (Δ[m] : SSet.{u}) ⟶ Δ[n]}
    (h : ∀ i, SSet.yonedaEquiv f i = SSet.yonedaEquiv g i) : f = g :=
  SSet.yonedaEquiv.injective (stdSimplex.ext _ _ h)

section Faces

variable {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z} (t : Edge.CompStruct a b c)

/-- The first edge of a triangle. -/
private theorem δ_two_comp : stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
    SSet.yonedaEquiv.symm a.edge := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]

/-- The long edge of a triangle. -/
private theorem δ_one_comp : stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
    SSet.yonedaEquiv.symm c.edge := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]

/-- The second edge of a triangle. -/
private theorem δ_zero_comp : stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
    SSet.yonedaEquiv.symm b.edge := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]

end Faces

variable {C : Type u} [SmallCategory C]

/-- Triangles in the nerve of a category agree if their short edges agree. -/
private theorem nerve_hom_ext {σ τ : (Δ[2] : SSet.{u}) ⟶ nerve C}
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = stdSimplex.δ (2 : Fin 3) ≫ τ)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = stdSimplex.δ (0 : Fin 3) ≫ τ) : σ = τ := by
  apply SSet.yonedaEquiv.injective
  replace h₂ := congrArg SSet.yonedaEquiv h₂
  replace h₀ := congrArg SSet.yonedaEquiv h₀
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h₂ h₀
  exact ComposableArrows.ext₂_of_arrow
    (ComposableArrows.arrowEquiv.symm.injective
      ((nerve.δ₂_two _).symm.trans (h₂.trans (nerve.δ₂_two _))))
    (ComposableArrows.arrowEquiv.symm.injective
      ((nerve.δ₂_zero _).symm.trans (h₀.trans (nerve.δ₂_zero _))))

variable [X.Quasicategory] {p : X ⟶ nerve C}

/-- Let `e : a ⟶ b` be a coCartesian edge, and let `u` and `v` be edges with source `b` and the same
image in the base. If the composites of `e` with `u` and with `v` have the same class in the
homotopy category, then `u` and `v` have the same class. -/
theorem homMk_eq_of_isCocartesianEdge {a b d : X _⦋0⦌} {e : Edge a b}
    (he : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) {u v : Edge b d}
    (hp : p.app (op ⦋1⦌) u.edge = p.app (op ⦋1⦌) v.edge)
    (h : homMk e ≫ homMk u = homMk e ≫ homMk v) : homMk u = homMk v := by
  obtain ⟨t, ⟨tu⟩⟩ := exists_compStruct e u
  obtain ⟨tv⟩ := nonempty_compStruct_iff.2 (h.symm.trans (homMk_comp_homMk tu))
  -- A horn whose missing face is a triangle with short edges `v` and `𝟙 d` and long edge `u`.
  let faces : ∀ j : Fin 4, j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ X) := fun j _ ↦
    if j = 1 then SSet.yonedaEquiv.symm (Edge.CompStruct.compId t).simplex
    else if j = 2 then SSet.yonedaEquiv.symm tu.simplex else SSet.yonedaEquiv.symm tv.simplex
  have compat : horn.IsCompatible faces := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b
    all_goals try contradiction
    · exact (δ_one_comp _).trans (δ_one_comp tu).symm
    · exact (δ_two_comp _).trans (δ_one_comp tv).symm
    · exact (δ_two_comp tu).trans (δ_two_comp tv).symm
  let base : (Δ[3] : SSet.{u}) ⟶ nerve C :=
    stdSimplex.σ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm tu.simplex ≫ p
  have htv : SSet.yonedaEquiv.symm tv.simplex ≫ p = SSet.yonedaEquiv.symm tu.simplex ≫ p := by
    refine nerve_hom_ext ?_ ?_
    · rw [← Category.assoc, ← Category.assoc, δ_two_comp, δ_two_comp]
    · rw [← Category.assoc, ← Category.assoc, δ_zero_comp, δ_zero_comp, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_comp, hp]
  have hproj (j : Fin 4) (hj : j ≠ 0) : faces j hj ≫ p = stdSimplex.δ j ≫ base := by
    fin_cases j
    · contradiction
    · change SSet.yonedaEquiv.symm (Edge.CompStruct.compId t).simplex ≫ p =
        stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) ≫ _
      have e₁ : (stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) : (Δ[2] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.σ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
        stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl
      rw [← Category.assoc, e₁, Category.assoc, ← Category.assoc (stdSimplex.δ 1), δ_one_comp]
      refine nerve_hom_ext ?_ ?_
      · have e₂ : (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
            (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ :=
          stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl
        rw [← Category.assoc, δ_two_comp, ← Category.assoc, e₂, Category.id_comp]
      · have e₂ : (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) :
            (Δ[1] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
          stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl
        rw [← Category.assoc, δ_zero_comp, ← Category.assoc, e₂, Category.assoc,
          ← Category.assoc (stdSimplex.δ 0), stdSimplex.δ_comp_yonedaEquiv_symm, t.tgt_eq,
          Edge.id_edge, ← Category.assoc, stdSimplex.σ_comp_yonedaEquiv_symm]
    · have e₁ : (stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) :
          (Δ[2] : SSet.{u}) ⟶ Δ[2]) = 𝟙 _ := stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl
      change SSet.yonedaEquiv.symm tu.simplex ≫ p = stdSimplex.δ (2 : Fin 4) ≫ base
      rw [← Category.assoc, e₁, Category.id_comp]
    · have e₁ : (stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) :
          (Δ[2] : SSet.{u}) ⟶ Δ[2]) = 𝟙 _ := stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl
      change SSet.yonedaEquiv.symm tv.simplex ≫ p = stdSimplex.δ (3 : Fin 4) ≫ base
      rw [← Category.assoc, e₁, Category.id_comp, htv]
  have sq : CommSq compat.desc (horn 3 0).ι p base := ⟨horn.hom_ext _ _ fun j hj ↦ by
    rw [← horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← Category.assoc,
      compat.ι_desc j hj, ← Category.assoc, horn.ι_ι, hproj j hj]⟩
  have initial : firstOuterHornInitialEdge 1 ≫ compat.desc = SSet.yonedaEquiv.symm e.edge := by
    have hf : firstOuterHornInitialEdge.{u} 1 =
        stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
      rw [← cancel_mono (horn 3 0).ι, firstOuterHornInitialEdge_ι, Category.assoc, horn.ι_ι]
      exact stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl
    rw [hf, Category.assoc, compat.ι_desc 3 (by decide)]
    exact δ_two_comp tv
  obtain ⟨L⟩ := ((HigherToposTheory.isCocartesianEdge_iff_hasLift_firstOuterHorn p _).1 he 1 sq
    initial).exists_lift
  have hF (j : Fin 4) (hj : j ≠ 0) : stdSimplex.δ j ≫ L.l = faces j hj := by
    rw [← horn.ι_ι 0 j hj, Category.assoc, L.fac_left]
    exact compat.ι_desc j hj
  -- The faces of the missing face.
  have key (i : Fin 3) (j : Fin 4) (hj : j ≠ 0) (k : Fin 3) {w : X _⦋1⦌}
      (hs : (stdSimplex.δ i ≫ stdSimplex.δ (0 : Fin 4) : (Δ[1] : SSet.{u}) ⟶ Δ[3]) =
        stdSimplex.δ k ≫ stdSimplex.δ j)
      (hw : stdSimplex.δ k ≫ faces j hj = SSet.yonedaEquiv.symm w) :
      X.δ i (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 4) ≫ L.l)) = w := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hs, Category.assoc, hF j hj, hw,
      Equiv.apply_symm_apply]
  have τ : Edge.CompStruct v (Edge.id d) u := Edge.CompStruct.mk _
    (key 2 3 (by decide) 0 (stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl) (δ_zero_comp tv))
    (key 0 1 (by decide) 0 (stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl) (δ_zero_comp _))
    (key 1 2 (by decide) 0 (stdSimplex_hom_ext fun k ↦ by fin_cases k <;> rfl) (δ_zero_comp tu))
  rw [← homMk_comp_homMk τ, homMk_id, Category.comp_id]

/-- Two edges of a fiber of `p` have the same class in the homotopy category of the fiber if their
images in `X` have the same class. -/
theorem homMk_eq_of_nerveFiberι {M : C} {a b : (nerveFiber p M) _⦋0⦌} {k k' : Edge a b}
    (h : homMk (k.map (nerveFiberι p M)) = homMk (k'.map (nerveFiberι p M))) :
    homMk k = homMk k' := by
  obtain ⟨τ⟩ : Nonempty (Edge.CompStruct (k.map (nerveFiberι p M))
      ((Edge.id b).map (nerveFiberι p M)) (k'.map (nerveFiberι p M))) := by
    rw [nonempty_compStruct_iff, ← h, Edge.map_id, homMk_id, Category.comp_id]
  have map_edge {x y : (nerveFiber p M) _⦋0⦌} (l : Edge x y) :
      SSet.yonedaEquiv.symm (l.map (nerveFiberι p M)).edge =
        SSet.yonedaEquiv.symm l.edge ≫ nerveFiberι p M := (SSet.yonedaEquiv_symm_comp _ _).symm
  let c : (Δ[0] : SSet.{u}) ⟶ nerve C := SSet.const (ComposableArrows.mk₀ M)
  let r (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have over (f : (Δ[1] : SSet.{u}) ⟶ nerveFiber p M) (i : Fin 3) :
      (f ≫ nerveFiberι p M) ≫ p = stdSimplex.δ i ≫ r 2 ≫ c := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hτ : SSet.yonedaEquiv.symm τ.simplex ≫ p = r 2 ≫ c := by
    refine nerve_hom_ext ?_ ?_
    · rw [← Category.assoc, δ_two_comp, map_edge, over]
    · rw [← Category.assoc, δ_zero_comp, map_edge, over]
  let F : (Δ[2] : SSet.{u}) ⟶ nerveFiber p M := pullback.lift _ _ hτ
  have face (i : Fin 3) {x y : (nerveFiber p M) _⦋0⦌} (l : Edge x y)
      (hl : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm τ.simplex =
        SSet.yonedaEquiv.symm (l.map (nerveFiberι p M)).edge) :
      (nerveFiber p M).δ i (SSet.yonedaEquiv F) = l.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv.eq_symm_apply]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, hl, map_edge]
  rw [← homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv F) (face 2 k (δ_two_comp τ))
    (face 0 (Edge.id b) (δ_zero_comp τ)) (face 1 k' (δ_one_comp τ))), homMk_id, Category.comp_id]

end HigherAlgebra.Quasicategory
