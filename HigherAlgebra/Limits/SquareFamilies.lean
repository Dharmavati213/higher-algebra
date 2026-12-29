module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherAlgebra.Fibrations.CylinderLifting
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Families of squares

A family of squares `A ⟶ Fun(Δ¹ × Δ¹, C)` is the same as a homotopy `A × Δ¹ ⟶ Fun(Δ¹, C)` from the
top edges to the bottom edges. The vertices of a square are numbered as in `squareShapeVertex`: the
top edge goes from 00 to 10, the bottom edge from 01 to 11, and the right edge from 10 to 11.

* `exists_homotopy_of_bottomEdge`: a homotopy of the bottom edges that fixes their targets extends
  to a homotopy of the whole family that fixes the top edges and the right edges. The proof composes
  the family with the given homotopy and fills a prism over the target of arrows.
* `isPushoutSquare_of_homotopy`: a homotopy of squares that fixes the top edges and the right edges
  preserves pushout squares, if the vertices at 01 are final.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

/-- The right edge of a square, from the vertex 10 to the vertex 11. -/
@[expose] noncomputable def rightEdge (C : SSet.{u}) :
    (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  (pre (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})))).app C

variable {A C : SSet.{u}}

/-- The homotopy from the top edges to the bottom edges of a family of squares. -/
private noncomputable def homotopyOfSquares
    (σ : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) :
    A ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry ((Δ[1] : SSet.{u}) ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ uncurry σ)

/-- The family of squares of a homotopy of arrows. The homotopy starts at the top edges and ends at
the bottom edges. -/
@[expose] noncomputable def squaresOfHomotopy
    (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C :=
  curry ((α_ _ _ _).hom ≫ (Δ[1] : SSet.{u}) ◁ (β_ _ _).hom ≫ uncurry h)

/-- The homotopy of a family of squares starts at the top edges. -/
private theorem ι₀_homotopyOfSquares (σ : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) :
    ι₀ ≫ homotopyOfSquares σ = σ ≫ (pre ι₀).app C := by
  apply uncurry_injective
  rw [homotopyOfSquares, uncurry_natural_left, uncurry_curry, uncurry_pre_app]
  simp only [← Category.assoc]
  congr 1

/-- The homotopy of a family of squares ends at the bottom edges. -/
private theorem ι₁_homotopyOfSquares (σ : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) :
    ι₁ ≫ homotopyOfSquares σ = σ ≫ (pre ι₁).app C := by
  apply uncurry_injective
  rw [homotopyOfSquares, uncurry_natural_left, uncurry_curry, uncurry_pre_app]
  simp only [← Category.assoc]
  congr 1

/-- The vertices of the squares of a homotopy are the endpoints of the arrows at its two ends. -/
theorem squaresOfHomotopy_evalAtVertex
    (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
    squaresOfHomotopy h ≫ evalAtVertex (squareShapeVertex i 1) C =
      ι₁ ≫ h ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C := by
  rw [← Category.assoc, comp_evalAtVertex, comp_evalAtVertex, squaresOfHomotopy, uncurry_curry,
    uncurry_natural_left]
  simp only [← Category.assoc]
  congr 1

/-- The square of a homotopy at a vertex `a` is the component of the homotopy at `a`. -/
theorem functionSpaceVertexEquiv_symm_squaresOfHomotopy
    (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (a : A _⦋0⦌) :
    (functionSpaceVertexEquiv _ C).symm ((squaresOfHomotopy h).app (op ⦋0⦌) a) =
      uncurry (intervalEdge a ≫ h) := by
  rw [LocalEquivalences.functionSpaceVertexEquiv_symm_app, squaresOfHomotopy, uncurry_curry,
    uncurry_natural_left]
  rfl

private theorem hom_ext_elements {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : X.obj d), f.app d x = g.app d x) : f = g :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ (h d)

/-- A homotopy from its cylinder and its two ends. -/
private def mkHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := ((SSet.Subcomplex.isInitialBot (X := X)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

/-- The map `Δ¹ × Δ¹ ⟶ Δ²` that sends 00 and 01 to 0, 10 to 1 and 11 to 2. -/
private def squareToTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun z ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if stdSimplex.asOrderHom z.1 i = 0 then 0 else (stdSimplex.asOrderHom z.2 i).succ,
      by
        intro i j hij
        have h₁ := (stdSimplex.asOrderHom z.1).monotone hij
        have h₂ := (stdSimplex.asOrderHom z.2).monotone hij
        by_cases hi : stdSimplex.asOrderHom z.1 i = 0
        · simp [hi]
        · have hj : stdSimplex.asOrderHom z.1 j ≠ 0 := fun h ↦ hi (Fin.le_zero_iff.1 (h ▸ h₁))
          simpa only [hi, hj, ite_false, Fin.succ_le_succ_iff] using h₂⟩)
  naturality _ _ _ := rfl

private theorem whiskerLeft_δ_two_σ_one (A : SSet.{u}) :
    A ◁ stdSimplex.δ (2 : Fin 3) ≫ A ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
  refine hom_ext_elements fun d z => Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)
  change (1 : Fin 2).predAbove ((2 : Fin 3).succAbove (stdSimplex.asOrderHom z.2 i)) =
    stdSimplex.asOrderHom z.2 i
  generalize stdSimplex.asOrderHom z.2 i = k
  fin_cases k <;> rfl

private theorem whiskerLeft_δ_zero_σ_one (A : SSet.{u}) :
    A ◁ stdSimplex.δ (0 : Fin 3) ≫ A ◁ stdSimplex.σ (1 : Fin 2) = fst _ _ ≫ ι₁ := by
  refine hom_ext_elements fun d z => Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)
  change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom z.2 i)) = 1
  generalize stdSimplex.asOrderHom z.2 i = k
  fin_cases k <;> rfl

/-- Let `σ` be a family of squares in a quasicategory. A homotopy `ε` that starts at the bottom
edges of `σ` and fixes their targets extends to a homotopy `H` of the whole family. The homotopy `H`
fixes the top edges and the right edges, and it ends in the squares of a homotopy `η` from the top
edges of `σ` to the end of `ε`. -/
theorem exists_homotopy_of_bottomEdge [C.Quasicategory]
    (σ : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C) {f g : A ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hσ : σ ≫ (pre ι₀).app C = f) (ε : A ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hε₀ : ι₀ ≫ ε = σ ≫ (pre ι₁).app C) (hε₁ : ι₁ ≫ ε = g)
    (hε : ε ≫ arrowEndpoint C 1 = fst _ _ ≫ ι₀ ≫ ε ≫ arrowEndpoint C 1) :
    ∃ (η : SSet.Homotopy f g) (H : SSet.Homotopy σ (squaresOfHomotopy η.h)),
      H.h ≫ (pre ι₀).app C = fst _ _ ≫ f ∧
      H.h ≫ rightEdge C = fst _ _ ≫ σ ≫ rightEdge C := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  rw [← ι₁_homotopyOfSquares] at hε₀
  obtain ⟨T, hT, hT₂, hT₀⟩ := Fibrations.exists_prism_lift (arrowEndpoint C 1)
    (A ◁ stdSimplex.σ (1 : Fin 2) ≫ homotopyOfSquares σ ≫ arrowEndpoint C 1)
    (homotopyOfSquares σ) ε hε₀.symm
    (by rw [← Category.assoc, whiskerLeft_δ_two_σ_one, Category.id_comp])
    (by rw [← Category.assoc, whiskerLeft_δ_zero_σ_one, hε, reassoc_of% hε₀, Category.assoc])
  have hf : ι₀ ≫ homotopyOfSquares σ = f := (ι₀_homotopyOfSquares σ).trans hσ
  let η : SSet.Homotopy f g := mkHomotopy (A ◁ stdSimplex.δ (1 : Fin 3) ≫ T) (by
      rw [← hf, ← hT₂]
      simp only [← Category.assoc]
      congr 1) (by
      rw [← hε₁, ← hT₀]
      simp only [← Category.assoc]
      congr 1)
  let m : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ (A ⊗ (Δ[1] : SSet.{u})) ⟶ (Δ[1] : SSet.{u}) ⊗ (A ⊗ Δ[2]) :=
    lift (fst _ _ ≫ fst _ _) (lift (snd _ _ ≫ fst _ _)
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ squareToTriangle))
  let H : SSet.Homotopy σ (squaresOfHomotopy η.h) := mkHomotopy (curry (m ≫ uncurry T)) (by
      apply uncurry_injective
      have hm : (_ ◁ ι₀) ≫ m = (α_ _ _ _).hom ≫ (Δ[1] : SSet.{u}) ◁ (β_ _ _).hom ≫
          (Δ[1] : SSet.{u}) ◁ (A ◁ stdSimplex.δ (2 : Fin 3)) := by
        refine hom_ext_elements fun d z =>
          Prod.ext rfl (Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_))
        change (if stdSimplex.asOrderHom z.1.2 i = 0 then (0 : Fin 3) else (0 : Fin 2).succ) =
          (2 : Fin 3).succAbove (stdSimplex.asOrderHom z.1.2 i)
        generalize stdSimplex.asOrderHom z.1.2 i = k
        fin_cases k <;> rfl
      rw [uncurry_natural_left, uncurry_curry, reassoc_of% hm, ← uncurry_natural_left, hT₂,
        homotopyOfSquares, uncurry_curry, ← MonoidalCategory.whiskerLeft_comp_assoc,
        SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc]) (by
      apply uncurry_injective
      have hm : (_ ◁ ι₁) ≫ m = (α_ _ _ _).hom ≫ (Δ[1] : SSet.{u}) ◁ (β_ _ _).hom ≫
          (Δ[1] : SSet.{u}) ◁ (A ◁ stdSimplex.δ (1 : Fin 3)) := by
        refine hom_ext_elements fun d z =>
          Prod.ext rfl (Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_))
        change (if stdSimplex.asOrderHom z.1.2 i = 0 then (0 : Fin 3) else (1 : Fin 2).succ) =
          (1 : Fin 3).succAbove (stdSimplex.asOrderHom z.1.2 i)
        generalize stdSimplex.asOrderHom z.1.2 i = k
        fin_cases k <;> rfl
      rw [uncurry_natural_left, uncurry_curry, reassoc_of% hm, ← uncurry_natural_left,
        squaresOfHomotopy, uncurry_curry]
      rfl)
  refine ⟨η, H, ?_, ?_⟩
  · apply uncurry_injective
    let v : A ⟶ A ⊗ (Δ[2] : SSet.{u}) := lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    have hv : v ≫ T = f := by
      rw [← hf, ← hT₂, ← Category.assoc]
      congr 1
    have hm : (ι₀ ▷ _) ≫ m = (Δ[1] : SSet.{u}) ◁ (fst _ _ ≫ v) :=
      hom_ext_elements fun d z => Prod.ext rfl (Prod.ext rfl (stdSimplex.ext _ _ fun i => rfl))
    change uncurry (curry (m ≫ uncurry T) ≫ _) = _
    rw [uncurry_pre_app, uncurry_curry, reassoc_of% hm, ← uncurry_natural_left, Category.assoc, hv]
  · apply uncurry_injective
    let r : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
    let m' : (Δ[1] : SSet.{u}) ⊗ (A ⊗ (Δ[1] : SSet.{u})) ⟶ A ⊗ Δ[2] :=
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ squareToTriangle)
    let e (Z : SSet.{u}) : Z ⟶ (Δ[1] : SSet.{u}) ⊗ Z :=
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
    have hm : (r ▷ _) ≫ m = m' ≫ e _ := rfl
    have hm' : m' ≫ A ◁ stdSimplex.σ (1 : Fin 2) = lift (snd _ _ ≫ fst _ _) (fst _ _) := by
      refine hom_ext_elements fun d z => Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)
      change (1 : Fin 2).predAbove (if stdSimplex.asOrderHom z.1 i = 0 then (0 : Fin 3) else
        (stdSimplex.asOrderHom z.2.2 i).succ) = stdSimplex.asOrderHom z.1 i
      generalize stdSimplex.asOrderHom z.1 i = k
      generalize stdSimplex.asOrderHom z.2.2 i = l
      fin_cases k <;> fin_cases l <;> rfl
    have he {Z : SSet.{u}} (g : Z ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
        e _ ≫ uncurry g = g ≫ arrowEndpoint C 1 := (comp_evalAtVertex _ _).symm
    change uncurry (curry (m ≫ uncurry T) ≫ (pre r).app C) = uncurry (_ ≫ _ ≫ (pre r).app C)
    rw [uncurry_pre_app, uncurry_curry, reassoc_of% hm, he, hT, reassoc_of% hm', ← he,
      homotopyOfSquares, uncurry_curry, uncurry_natural_left, uncurry_pre_app]
    rfl

private theorem isIso_of_isFinal [C.Quasicategory] {x y : C _⦋0⦌} (hx : IsFinal C x)
    (hy : IsFinal C y) (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : IsIso φ := by
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal x).2 hx).isTerminal_homotopyCategory
  obtain ⟨t'⟩ := ((SimplicialMap.isHFinal_iff_isFinal y).2 hy).isTerminal_homotopyCategory
  exact isIso_of_isTerminal t t' φ

/-- The two ends of the component of a cylinder at a vertex. -/
private theorem δ_yonedaEquiv_intervalEdge {Q : SSet.{u}} (h : A ⊗ (Δ[1] : SSet.{u}) ⟶ Q)
    (a : A _⦋0⦌) : Q.δ 1 (SSet.yonedaEquiv (intervalEdge a ≫ h)) = (ι₀ ≫ h).app (op ⦋0⦌) a ∧
      Q.δ 0 (SSet.yonedaEquiv (intervalEdge a ≫ h)) = (ι₁ ≫ h).app (op ⦋0⦌) a := by
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ intervalEdge a = SSet.const a ≫ ι₀ := by
    refine hom_ext_elements fun d z => Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)
    change (1 : Fin 2).succAbove (stdSimplex.asOrderHom z i) = 0
    generalize stdSimplex.asOrderHom z i = k
    fin_cases k; rfl
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ intervalEdge a = SSet.const a ≫ ι₁ := by
    refine hom_ext_elements fun d z => Prod.ext rfl (stdSimplex.ext _ _ fun i => ?_)
    change (0 : Fin 2).succAbove (stdSimplex.asOrderHom z i) = 1
    generalize stdSimplex.asOrderHom z i = k
    fin_cases k; rfl
  constructor
  · rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% h₁, SSet.const_comp, SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% h₀, SSet.const_comp, SSet.yonedaEquiv_const]

/-- Let `H` be a homotopy between two families of squares that fixes the top edges and the right
edges. If the vertices at 01 of the two squares at `a` are final, and the first of these squares is
a pushout, then the second one is a pushout. -/
theorem isPushoutSquare_of_homotopy [C.Quasicategory]
    {σ τ : A ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C} (H : SSet.Homotopy σ τ)
    (htop : H.h ≫ (pre ι₀).app C = fst _ _ ≫ σ ≫ (pre ι₀).app C)
    (hright : H.h ≫ rightEdge C = fst _ _ ≫ σ ≫ rightEdge C) (a : A _⦋0⦌)
    (h₀ : IsFinal C ((σ ≫ evalAtVertex (squareShapeVertex 0 1) C).app (op ⦋0⦌) a))
    (h₁ : IsFinal C ((τ ≫ evalAtVertex (squareShapeVertex 0 1) C).app (op ⦋0⦌) a))
    (hσ : IsPushoutSquare ((functionSpaceVertexEquiv _ C).symm (σ.app (op ⦋0⦌) a))) :
    IsPushoutSquare ((functionSpaceVertexEquiv _ C).symm (τ.app (op ⦋0⦌) a)) := by
  let Q := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
  let : Q.Quasicategory := functorSimplicialSet_quasicategory _ _
  let h : (Δ[1] : SSet.{u}) ⟶ Q := intervalEdge a ≫ H.h
  obtain ⟨hd₁, hd₀⟩ := δ_yonedaEquiv_intervalEdge H.h a
  rw [H.h₀] at hd₁
  rw [H.h₁] at hd₀
  have he : IsEquivalenceEdge h := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    rw [← comp_evalAtVertex]
    obtain ⟨i, j, rfl⟩ : ∃ i j, v = squareShapeVertex i j :=
      ⟨stdSimplex.obj₀Equiv v.1, stdSimplex.obj₀Equiv v.2,
        Prod.ext (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm⟩
    have hconst (g : Q ⟶ C) (hg : H.h ≫ g = fst _ _ ≫ σ ≫ g) : IsEquivalenceEdge (h ≫ g) := by
      have : h ≫ g = SSet.const (g.app _ (σ.app _ a)) := by
        rw [Category.assoc, hg, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
        rfl
      rw [this]
      exact isEquivalenceEdge_const _
    match i, j with
    | i, 0 =>
      have he : evalAtVertex (squareShapeVertex i 0) C =
        (pre ι₀).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C := rfl
      rw [he]
      apply hconst
      rw [reassoc_of% htop]
    | 1, 1 =>
      have he : evalAtVertex (squareShapeVertex 1 1) C =
        rightEdge C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C := rfl
      rw [he]
      apply hconst
      rw [reassoc_of% hright]
    | 0, 1 =>
      obtain ⟨h₁', h₀'⟩ :=
        δ_yonedaEquiv_intervalEdge (H.h ≫ evalAtVertex (squareShapeVertex 0 1) C) a
      rw [reassoc_of% H.h₀] at h₁'
      rw [reassoc_of% H.h₁] at h₀'
      exact isIso_of_isFinal (h₁' ▸ h₀) (h₀' ▸ h₁) _
  have hAre := (areHomotopic_iff_exists_equivalenceEdge
    ((functionSpaceVertexEquiv _ C).symm (σ.app _ a))
    ((functionSpaceVertexEquiv _ C).symm (τ.app _ a))).2 ⟨SSet.yonedaEquiv h, by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.apply_symm_apply]; exact hd₁, by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.apply_symm_apply]; exact hd₀, he⟩
  exact (isColimitDiagram_iff_of_areHomotopic (hAre.comp_left _)).1 hσ

end HigherAlgebra.Limits
