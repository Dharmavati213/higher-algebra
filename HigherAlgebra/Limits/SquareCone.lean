module

public import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.ArrowPullbacks
public import HigherToposTheory.Chapter6.SquareShapeCharts
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# The square as a cone over a horn

The square `Δ[1] ⊗ Δ[1]` is the cone over the horn `Λ[2, 2]`, whose two edges are the right and
the bottom edge of the square (`squareHorn`). We show that a map from the cone to the square is
determined by its restriction to the horn if this restriction is `squareHorn`
(`eq_horn22LeftConeIsoSquare_hom`), and we describe the edges of the square that start at the cone
point (`squareLeg`).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

/-- The inclusion of the horn `Λ[2, 2]` into the square, as the right and the bottom edge. -/
@[expose] noncomputable def squareHorn : (Λ[2, 2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫ horn22LeftConeIsoSquare.hom

private theorem squareHorn_eq : squareHorn.{u} =
    productSquareCospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  rw [squareHorn, horn22LeftConeIsoSquare_hom_eq, ← productSquareCospan_eq, Category.assoc]
  rfl

/-- The first edge of the horn is the right edge of the square. -/
@[reassoc]
theorem ι₀₂_squareHorn : horn₂₂.ι₀₂ ≫ squareHorn.{u} =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
  rw [squareHorn_eq, ← Category.assoc, productSquareCospan_first]
  rfl

/-- The second edge of the horn is the bottom edge of the square. -/
@[reassoc]
theorem ι₁₂_squareHorn : horn₂₂.ι₁₂ ≫ squareHorn.{u} =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [squareHorn_eq, ← Category.assoc, productSquareCospan_second]
  rfl

/-! ### Edges of the horn and of the square -/

/-- An edge of the horn is constant or one of the two edges `ι₀₂` and `ι₁₂`. -/
theorem horn22_edge_cases (t : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    (∃ v, t = SSet.const v) ∨ t = horn₂₂.ι₀₂ ∨ t = horn₂₂.ι₁₂ := by
  have key {i : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]} {x : (Δ[1] : SSet.{u}) _⦋1⦌}
      (hx : i.app _ x = SSet.yonedaEquiv t) : (∃ v, t = SSet.const v) ∨ t = i := by
    have h : t = SSet.yonedaEquiv.symm x ≫ i := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
    rcases stdSimplex_one_edge_eq_id_or_const (SSet.yonedaEquiv.symm x) with hx | ⟨j, hx⟩
    · exact Or.inr (by rw [h, hx, Category.id_comp])
    · exact Or.inl ⟨_, by rw [h, hx, SSet.const_comp]⟩
  rcases Limits.Types.eq_or_eq_of_isPushout (horn₂₂.isPushout.{u}.map
    ((evaluation _ _).obj (op ⦋1⦌))) (SSet.yonedaEquiv t) with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact (key hx).imp_right Or.inl
  · exact (key hx).imp_right Or.inr

/-- An edge of the square is constant, one of the four sides or the diagonal. -/
theorem square_edge_cases (t : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) :
    (∃ v, t = SSet.const v) ∨
      (∃ i : Fin 2, t = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ∨
      (∃ i : Fin 2, t = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)) ∨
        t = LeanFormalizations.Quasicategories.SimplicialSquareGluing.diagonal := by
  have h : t = lift (t ≫ fst _ _) (t ≫ snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rcases stdSimplex_one_edge_eq_id_or_const (t ≫ fst _ _) with h₁ | ⟨i, h₁⟩ <;>
    rcases stdSimplex_one_edge_eq_id_or_const (t ≫ snd _ _) with h₂ | ⟨j, h₂⟩ <;>
    rw [h₁, h₂] at h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl ⟨j, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, h⟩))
  · exact Or.inl ⟨(stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j), h⟩

/-- The two coordinates of a vertex of an edge of the square. -/
private abbrev squareValue {n : ℕ} (f : Δ[n] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) :
    Fin (n + 1) →o Fin 2 × Fin 2 :=
  prodStdSimplex.objEquiv (SSet.yonedaEquiv f)

private theorem squareValue_δ (f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (i : Fin 2) :
    squareValue (stdSimplex.δ i ≫ f) 0 = squareValue f (i.succAbove 0) := by
  have h : SSet.yonedaEquiv (stdSimplex.δ i ≫ f) =
      (Δ[1] ⊗ Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv f) :=
    stdSimplex.yonedaEquiv_δ_comp f i
  rw [squareValue, h]
  rfl

private theorem squarePoint_ext {f g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h : squareValue f 0 = squareValue g 0) : f = g := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i
  exact h

/-- An edge of the square is determined by its two vertices. -/
private theorem squareEdge_ext {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1 ≫ g) (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ g) :
    f = g := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro i
  fin_cases i
  · exact (squareValue_δ f 1).symm.trans ((congrArg (squareValue · 0) h₁).trans (squareValue_δ g 1))
  · exact (squareValue_δ f 0).symm.trans ((congrArg (squareValue · 0) h₀).trans (squareValue_δ g 0))

/-- The edge of a cone from the cone point to a vertex of the horn. -/
private noncomputable def coneLeg {X : SSet.{u}} (c : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X)
    (v : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) : (Δ[1] : SSet.{u}) ⟶ X :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ v) ≫ c

private theorem δ_zero_coneLeg {X : SSet.{u}} (c : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X)
    (v : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) :
    stdSimplex.δ 0 ≫ coneLeg c v = v ≫ simplicialJoinInr Δ[0] Λ[2, 2] ≫ c := by
  have h : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ 0 := by
    rw [simplicialJoinStdIso_inr, show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ =
      SimplexCategory.δ (0 : Fin 2) by decide]
    rfl
  rw [coneLeg, ← h, Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (· ≫ c) (simplicialJoinInr_naturality (𝟙 _) v)

private theorem δ_one_coneLeg {X : SSet.{u}} (c : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ X)
    (v : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) :
    stdSimplex.δ 1 ≫ coneLeg c v = simplicialJoinInl Δ[0] Λ[2, 2] ≫ c := by
  have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ 1 := by
    rw [simplicialJoinStdIso_inl, show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ =
      SimplexCategory.δ (1 : Fin 2) by decide]
    rfl
  rw [coneLeg, ← h, Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (· ≫ c) ((simplicialJoinInl_naturality (𝟙 _) v).trans (Category.id_comp _))

/-- If a cone on the horn restricts to the inclusion of the horn into the square, then its cone
point is the first vertex of the square. -/
private theorem inl_eq_const {c : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (hc : simplicialJoinInr Δ[0] Λ[2, 2] ≫ c = squareHorn) :
    simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫ c = SSet.const (squareShapeVertex 0 0) := by
  have hm (v : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) :
      squareValue (simplicialJoinInl Δ[0] Λ[2, 2] ≫ c) 0 ≤ squareValue (v ≫ squareHorn) 0 := by
    have h := (squareValue (coneLeg c v)).monotone (show (0 : Fin 2) ≤ 1 by decide)
    rw [← hc, ← δ_zero_coneLeg, ← δ_one_coneLeg c v, squareValue_δ, squareValue_δ]
    exact h
  have h₁ := hm (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂)
  have h₂ := hm (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂)
  rw [Category.assoc, ι₀₂_squareHorn] at h₁
  rw [Category.assoc, ι₁₂_squareHorn] at h₂
  exact squarePoint_ext
    (Prod.ext (le_antisymm h₂.1 (Fin.zero_le _)) (le_antisymm h₁.2 (Fin.zero_le _)))

/-- The cone point of the square is its first vertex. -/
theorem inl_horn22LeftConeIsoSquare_hom : simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
    horn22LeftConeIsoSquare.hom = SSet.const (squareShapeVertex 0 0) :=
  inl_eq_const rfl

/-- A cone on the horn that restricts to the inclusion of the horn into the square is the canonical
isomorphism of the cone with the square. -/
theorem eq_horn22LeftConeIsoSquare_hom
    {c : simplicialJoin (Δ[0] : SSet.{u}) Λ[2, 2] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
    (hc : simplicialJoinInr Δ[0] Λ[2, 2] ≫ c = squareHorn) : c = horn22LeftConeIsoSquare.hom := by
  refine (cancel_mono squareIsoNerve.hom).1 (nerve_hom_ext_of_vertices fun x ↦ ?_)
  refine congrArg (fun y ↦ (squareIsoNerve.hom.app (op ⦋0⦌) y).obj 0) ?_
  rcases simplicialJoin_vertex_mem_range _ _ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((inl_eq_const hc).trans inl_horn22LeftConeIsoSquare_hom.symm) _) a
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hc _) b

/-- The edge of the square from the cone point to a vertex of the horn. -/
@[expose] noncomputable def squareLeg (v : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) :
    (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ v) ≫
    horn22LeftConeIsoSquare.hom

/-- The end point of a leg is the vertex of the horn. -/
theorem δ_zero_squareLeg (v : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) :
    stdSimplex.δ 0 ≫ squareLeg v = v ≫ squareHorn :=
  δ_zero_coneLeg _ v

/-- The starting point of a leg is the first vertex. -/
theorem δ_one_squareLeg (v : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) :
    stdSimplex.δ 1 ≫ squareLeg v = SSet.const (squareShapeVertex 0 0) :=
  (δ_one_coneLeg _ v).trans inl_horn22LeftConeIsoSquare_hom

/-- The leg of the square to the first vertex of the horn is the top edge. -/
theorem squareLeg_top : squareLeg.{u} (stdSimplex.δ 1 ≫ horn₂₂.ι₀₂) =
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
  apply squareEdge_ext
  · rw [δ_one_squareLeg]
    exact squarePoint_ext rfl
  · rw [δ_zero_squareLeg, Category.assoc, ι₀₂_squareHorn]
    exact squarePoint_ext rfl

/-- The leg of the square to the second vertex of the horn is the left edge. -/
theorem squareLeg_left : squareLeg.{u} (stdSimplex.δ 1 ≫ horn₂₂.ι₁₂) =
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
  apply squareEdge_ext
  · rw [δ_one_squareLeg]
    exact squarePoint_ext rfl
  · rw [δ_zero_squareLeg, Category.assoc, ι₁₂_squareHorn]
    exact squarePoint_ext rfl

end HigherAlgebra.Limits
