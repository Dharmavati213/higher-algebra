module

public import HigherAlgebra.SemiSimplicial.CokernelAugmentations
public import HigherAlgebra.Stable.HomotopyObjectFunctors
public import HigherAlgebra.Stable.LeftCompletionFunctor
public import HigherAlgebra.Stable.RightCompletion
import HigherAlgebra.Quasicategories.EvaluationHomotopies
import HigherAlgebra.Stable.BoundedBelowSemisimplicialColimits
import HigherAlgebra.Stable.HomotopyObjectBounds
import HigherAlgebra.Stable.SemisimplicialColimits

/-!
# Colimits of semisimplicial objects for a complete t-structure

Let `C` be a stable quasicategory with a t-structure which is left complete and right complete, and
let `X` be a semisimplicial object of `C`. Suppose that for every `q` the unnormalized complex of
`π q X` is exact in positive degrees. Then `X` has a colimit, and `π q` of the colimit is the
cokernel of the last differential (`exists_isColimitOf_and_isCokernelAugmentation`).

Since the t-structure is right complete, `C` is equivalent to a full subcategory of `Fun(ℤ, C)`. An
object `x` corresponds to the diagram of its truncations `τ≥-n x`. The truncations of `X` to degrees
`≥ -n` are bounded below, and their unnormalized complexes are also exact in positive degrees. So
they have colimits `W n` with the expected homotopy objects. The colimits `W n` form a diagram on
the integers, which is the colimit of the diagrams of truncations. The map from `W m` to `W n` is an
isomorphism on `π q` for `q ≥ -m`. Since the t-structure is left complete, `W m` is therefore the
truncation of `W n` to degrees `≥ -m`. This shows that the diagram lies in the full subcategory, so
it gives the colimit of `X`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.Pointed HigherAlgebra.Quasicategories HigherAlgebra.Limits HigherAlgebra.Nerve
open HigherAlgebra.SemiSimplicial
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.PointwiseKanExtension (oppositeObjectProperty oppositeObjectProperty_mk)
open LeanFormalizations.Quasicategories (opEdgeMap)
open SSet (mapHomotopyCategory Edge)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u v w

namespace HigherAlgebra.Stable

section General

variable {C : SSet.{u}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}

/-- The diagram on the integers given by a vertex of the functor quasicategory. -/
private noncomputable abbrev vertexDiagram (y : ((ihom intNerve).obj C) _⦋0⦌) : intNerve ⟶ C :=
  (SSet.functionSpaceVertexEquiv intNerve C).symm y

omit [C.Quasicategory] in
/-- The value at `z` of a vertex of the functor quasicategory. -/
private theorem evalAtVertex_app {Z : SSet.{u}} (z : Z _⦋0⦌) (y : ((ihom Z).obj C) _⦋0⦌) :
    (evalAtVertex z C).app (op ⦋0⦌) y =
      ((SSet.functionSpaceVertexEquiv Z C).symm y).app (op ⦋0⦌) z := by
  obtain ⟨g, rfl⟩ := (SSet.functionSpaceVertexEquiv Z C).surjective y
  rw [Equiv.symm_apply_apply, evalAtVertex_app_functionSpaceVertexEquiv]

private theorem intArrow_app {m n : ℤ} (h : m ≤ n) :
    (intArrow.{u} m n h).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = intVertex m ∧
      (intArrow.{u} m n h).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = intVertex n :=
  ⟨intVertex_ext rfl, intVertex_ext rfl⟩

omit [C.Quasicategory] in
/-- The values of a functor to the right completion are cotowers. -/
private theorem isCotower_app {K : SSet.{u}} (F : K ⟶ (rightCompletion P : SSet.{u})) (x : K _⦋0⦌) :
    IsCotower P (vertexDiagram ((F ≫ (rightCompletion P).ι).app (op ⦋0⦌) x)) :=
  (mem_fullSubcategory_obj_zero _ _).1 (F.app _ x).2

/-- Let `W'` be a colimit of `X ≫ θ` in the functor quasicategory whose value is a cotower. Then `X`
has a colimit, and the values of every colimit of `X` at the truncations are colimits. -/
private theorem exists_isColimitOf_of_isCotower {θ : C ⟶ (rightCompletion P : SSet.{u})}
    (hθ : SSet.categoricalEquivalences θ) {X : smallNerve.{u} SemiSimplexCategoryᵒᵖ ⟶ C}
    {W' : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ (ihom intNerve).obj C}
    (hW' : IsColimitOf W' (X ≫ θ ≫ (rightCompletion P).ι))
    (hn : ∀ n : ℤ, IsColimitOf (W' ≫ evalAtVertex (intVertex n) C)
      ((X ≫ θ ≫ (rightCompletion P).ι) ≫ evalAtVertex (intVertex n) C))
    (hP : ∀ x, IsCotower P (vertexDiagram (W'.app (op ⦋0⦌) x))) :
    (∃ W, IsColimitOf W X) ∧ ∀ W, IsColimitOf W X → ∀ n : ℤ,
      IsColimitOf ((W ≫ θ ≫ (rightCompletion P).ι) ≫ evalAtVertex (intVertex n) C)
        ((X ≫ θ ≫ (rightCompletion P).ι) ≫ evalAtVertex (intVertex n) C) := by
  have : (rightCompletion P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let W'' : smallNerve.{u} (WithInitial SemiSimplexCategory)ᵒᵖ ⟶ (rightCompletion P : SSet.{u}) :=
    SSet.Subcomplex.lift W' (range_le_fullSubcategory_of_vertices _ _ fun x ↦ hP x)
  have h₁ : W'' ≫ (rightCompletion P).ι = W' := SSet.Subcomplex.lift_ι _ _
  have h₂ : IsColimitOf W'' (X ≫ θ) := isColimitOf_of_fullSubcategory _
    (show IsColimitOf (W'' ≫ (rightCompletion P).ι) ((X ≫ θ) ≫ (rightCompletion P).ι) by
      rw [h₁, Category.assoc]
      exact hW')
  refine ⟨exists_isColimitOf_of_comp hθ ⟨W'', h₂⟩, fun W hW n ↦ ?_⟩
  have h₃ := (areHomotopic_of_isColimitOf (hW.comp hθ) h₂).comp_right
    ((rightCompletion P).ι ≫ evalAtVertex (intVertex n) C)
  have h₄ : (semiConeMap ≫ W'') ≫ (rightCompletion P).ι ≫ evalAtVertex (intVertex n) C =
      semiConeMap ≫ W' ≫ evalAtVertex (intVertex n) C := by
    rw [← h₁]
    simp only [Category.assoc]
  rw [h₄] at h₃
  rw [isColimitOf_iff]
  refine ⟨congrArg (· ≫ (θ ≫ (rightCompletion P).ι) ≫ evalAtVertex (intVertex n) C) hW.1, ?_⟩
  have h₅ := (isColimitDiagram_iff_of_areHomotopic h₃).2 (isColimitOf_iff.1 (hn n)).2
  have h₆ : semiConeMap ≫ (W ≫ θ ≫ (rightCompletion P).ι) ≫ evalAtVertex (intVertex n) C =
      (semiConeMap ≫ W ≫ θ) ≫ (rightCompletion P).ι ≫ evalAtVertex (intVertex n) C := by
    simp only [Category.assoc]
  exact (congrArg IsColimitDiagram h₆).mpr h₅

end General

variable {C : SSet.{max w v}} [C.Quasicategory] {P Q : ObjectProperty C.HomotopyCategory}
  {σ : C ⟶ (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C} {A : Type w} [Category.{v} A]
  {π₀ : C ⟶ (fullSubcategory C (P ⊓ Q) : SSet.{max w v})}
  {e : (fullSubcategory C (P ⊓ Q) : SSet.{max w v}) ⟶ nerve A}
  [HasShift C.HomotopyCategory ℤ] [Abelian A] [Preadditive C.HomotopyCategory]
  [HasZeroObject C.HomotopyCategory]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C.HomotopyCategory n).Additive]
  [Pretriangulated C.HomotopyCategory] [(heartFunctor π₀ e).IsHomological]
  {ι : CategoryTheory.shiftFunctor C.HomotopyCategory (1 : ℤ) ≅ mapHomotopyCategory (suspension σ)}

/-- A transformation whose components are truncations to degrees `≥ m` is an isomorphism on `π q`
for `q ≥ m`. -/
private theorem isIso_homotopyDiagramMap_app (hC : IsStable C) (h : IsTStructure P Q)
    (hπ : IsDoubleTruncation P Q π₀) (hσ : IsSuspensionSection σ)
    (H : IsSuspensionTriangulation σ ι) {J : Type} [SmallCategory J]
    {F G : smallNerve.{max w v} J ⟶ C} (η : SSet.Homotopy F G) {m : ℤ} (a : J)
    {k : (Δ[1] : SSet.{max w v}) ⟶ C}
    (hk : SSet.yonedaEquiv.symm (homEdge η (nerveEquiv.symm (AsSmall.up.obj a))).edge = k)
    (hη : IsLocalizationMorphism (oppositeObjectProperty (shift P m)) (opEdgeMap k))
    {q : ℤ} (hq : m ≤ q) :
    IsIso ((Functor.whiskerRight (homotopyDiagramMap η) (homotopyObjectFunctor π₀ e q)).app a) :=
  IsDoubleTruncation.isIso_homotopyObjectFunctor_map_of_isLocalizationMorphism_op.{v, w} hC h hπ hσ
    H (hk.symm ▸ hη) hq

/-- **Colimits of exact rows.** Let the t-structure be left complete and right complete. A
semisimplicial object `X` such that the unnormalized complexes of all `π q X` are exact in positive
degrees has a colimit, and `π q` of the colimit is the cokernel of the last differential. -/
theorem exists_isColimitOf_and_isCokernelAugmentation (hC : IsStable C) (h : IsTStructure P Q)
    (hQ : IsLeftComplete Q) (hP : IsRightComplete P)
    (hπ : IsDoubleTruncation P Q π₀) (he : SSet.categoricalEquivalences e)
    (hσ : IsSuspensionSection σ) (H : IsSuspensionTriangulation σ ι)
    {X : smallNerve.{max w v} SemiSimplexCategoryᵒᵖ ⟶ C}
    (hK : ∀ (q : ℤ) (n : ℕ), (SemiSimplicial.alternatingFaceMapComplex
      (homotopyDiagram X ⋙ homotopyObjectFunctor π₀ e q)).ExactAt (n + 1)) :
    (∃ W, IsColimitOf W X) ∧ ∀ W, IsColimitOf W X → ∀ q : ℤ,
      IsCokernelAugmentation (homotopyDiagram W ⋙ homotopyObjectFunctor π₀ e q) := by
  obtain ⟨θ, ⟨η, hη⟩, hθ⟩ := hP
  -- The truncations of the terms.
  let Y (n : ℤ) := (X ≫ θ ≫ (rightCompletion P).ι) ≫ evalAtVertex (intVertex n) C
  have hX (n : ℤ) (a : SemiSimplexCategoryᵒᵖ) : shift P (-n) ((homotopyDiagram (Y n)).obj a) := by
    have h₁ := (isCotower_app (X ≫ θ) (nerveEquiv.symm (AsSmall.up.obj a))).1 n
    rw [← evalAtVertex_app] at h₁
    exact h₁
  have hexact (n q : ℤ) (k : ℕ) : (SemiSimplicial.alternatingFaceMapComplex
      (homotopyDiagram (Y n) ⋙ homotopyObjectFunctor π₀ e q)).ExactAt (k + 1) := by
    obtain hq | hq := lt_or_ge q (-n)
    · exact exactAt_alternatingFaceMapComplex_of_isZero
        (hπ.isZero_heartFunctor hC h hσ ι hq (hX n _))
    · obtain ⟨ζ, hζ⟩ := exists_homotopy_evalAtVertex_of_uncurry η (intVertex n) X
      let α := Functor.whiskerRight (homotopyDiagramMap ζ) (homotopyObjectFunctor π₀ e q)
      have (a : SemiSimplexCategoryᵒᵖ) : IsIso (α.app a) :=
        isIso_homotopyDiagramMap_app hC h hπ hσ H ζ a (hζ _) (hη n _) hq
      have := NatIso.isIso_of_isIso_app α
      exact exactAt_alternatingFaceMapComplex_of_iso (asIso α).symm (hK q k)
  -- The colimit in the functor quasicategory.
  obtain ⟨W', hW', hn⟩ := exists_isColimitOf_functor (X ≫ θ ≫ (rightCompletion P).ι) fun z ↦ by
    rw [← intVertex_level z]
    exact h.exists_isColimitOf_of_shift hC hQ (hX (level z))
  have hpres (n q : ℤ) := isCokernelAugmentation_of_exactAt hC h hπ hσ H (hX n) (hexact n)
    (hn (intVertex n)) q
  have hcot (x) : IsCotower P (vertexDiagram (W'.app (op ⦋0⦌) x)) := by
    obtain ⟨a, rfl⟩ : ∃ a, nerveEquiv.symm (AsSmall.up.obj a) = x := by
      obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective x
      exact ⟨a, rfl⟩
    refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · rw [← evalAtVertex_app]
      exact (h.isTruncationPair hC (-n)).left_of_isColimitOf hC (hX n)
        (hn (intVertex n)) a
    · obtain ⟨ζ, hζ⟩ := exists_homotopy_evalAtVertex W' (intArrow m n hmn) (intArrow_app hmn).1
        (intArrow_app hmn).2
      rw [← hζ (nerveEquiv.symm (AsSmall.up.obj a))]
      refine IsDoubleTruncation.isLocalizationMorphism_op_of_isIso hC h hQ hπ he hσ H
        ((h.isTruncationPair hC (-m)).left_of_isColimitOf hC (hX m)
          (hn (intVertex m)) a) fun q hq ↦ ?_
      have hb (b : SemiSimplexCategoryᵒᵖ) : IsIso ((Functor.whiskerRight (homotopyDiagramMap ζ)
          (homotopyObjectFunctor π₀ e q)).app (WithInitial.incl.op.obj b)) := by
        refine isIso_homotopyDiagramMap_app hC h hπ hσ H ζ _ (hζ _) ?_ hq
        rw [← app_smallNerveMap_comp WithInitial.incl.op W' rfl, hW'.1]
        exact (isCotower_app (X ≫ θ) (nerveEquiv.symm (AsSmall.up.obj b))).2 m n hmn
      cases a with | op a => ?_
      cases a with
      | of a => exact hb (op a)
      | star =>
        exact IsCokernelAugmentation.isIso_app_star
          (Functor.whiskerRight (homotopyDiagramMap ζ) (homotopyObjectFunctor π₀ e q))
          (hpres m q) (hpres n q) fun k ↦ hb _
  obtain ⟨h₁, h₂⟩ := exists_isColimitOf_of_isCotower hθ hW' (fun n ↦ hn (intVertex n)) hcot
  refine ⟨h₁, fun W hW q ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ := exists_homotopy_evalAtVertex_of_uncurry η (intVertex (-q)) W
  have h₃ := isCokernelAugmentation_of_exactAt hC h hπ hσ H (hX (-q)) (hexact (-q)) (h₂ W hW (-q)) q
  exact h₃.of_isIso (Functor.whiskerRight (homotopyDiagramMap ζ) (homotopyObjectFunctor π₀ e q))
    fun a ↦ isIso_homotopyDiagramMap_app hC h hπ hσ H ζ a (hζ _) (hη (-q) _) (neg_neg q).le

end HigherAlgebra.Stable
