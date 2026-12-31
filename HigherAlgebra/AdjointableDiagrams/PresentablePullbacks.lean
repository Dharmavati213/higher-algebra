module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.PrRLimitsUnconditional
import HigherToposTheory.Chapter5.PresentableSubcategoryComparison
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
-- We need the value of the pullback cone of quasicategories on an edge of the square. The lemma
-- `ordinaryToSimplicialNerve_catInfinity_edge` computes it, but it is private in this module.
import all HigherToposTheory.Chapter6.LTopLimits

/-!
# Pullbacks of right adjoints between presentable ∞-categories

Consider a strict pullback square of ∞-categories in which one of the two maps to the base is a
categorical fibration. If the two factors and the base are presentable and both maps to the base
are right adjoints, then the pullback is presentable and its two projections are right adjoints
(`isPresentableQuasicategory_and_rightAdjoints_of_isPullback`).

The square is a limit diagram in the ∞-category of large ∞-categories. The presentable
∞-categories and the right adjoints between them form a subcategory which is closed under small
limits, so it contains the projections.
-/

public section

open CategoryTheory Limits Opposite SSet HigherToposTheory
open PresentableAdjointFunctor
  (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

private theorem mem_prR {C D : SmallQuasicategory.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C.1)
    (hD : IsPresentableQuasicategory.{u, u + 1} D.1) (G : C.1 ⟶ D.1)
    (h : haveI := C.2; haveI := D.2; ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm G).val ∈ prR.{u}.obj (op ⦋1⦌) := by
  have := C.2
  have := D.2
  have h' := (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
    G hC hD).1 h
  exact (mem_prR_edgeEquiv_symm_iff G).2 ⟨hC, hD, h'.1, h'.2⟩

private theorem of_mem_prR {C D : SmallQuasicategory.{u + 1}} (G : C.1 ⟶ D.1)
    (h : SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm G).val ∈ prR.{u}.obj (op ⦋1⦌)) :
    haveI := C.2; haveI := D.2; IsPresentableQuasicategory.{u, u + 1} C.1 ∧
      ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G := by
  have := C.2
  have := D.2
  obtain ⟨hC, hD, h⟩ := (mem_prR_edgeEquiv_symm_iff G).1 h
  exact ⟨hC, (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
    G hC hD).2 h⟩

private theorem pullback_mem_prR {X B Y : SmallQuasicategory.{u + 1}} (p : X.1 ⟶ Y.1)
    (q : B.1 ⟶ Y.1) (hp : SSet.categoricalFibrations p)
    (hX : IsPresentableQuasicategory.{u, u + 1} X.1)
    (hB : IsPresentableQuasicategory.{u, u + 1} B.1)
    (hY : IsPresentableQuasicategory.{u, u + 1} Y.1)
    (hpR : haveI := X.2; haveI := Y.2; ∃ F, IsQuasicategoryLeftAdjoint F p)
    (hqR : haveI := B.2; haveI := Y.2; ∃ F, IsQuasicategoryLeftAdjoint F q)
    {a b : SquarePoset.{u + 2}} (h : a ≤ b) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm (pullbackSquareMap p q hp h)).val ∈
      prR.{u}.obj (op ⦋1⦌) := by
  have := X.2
  have := B.2
  have := Y.2
  let F := largeCatInfinityPullbackFunctor p q hp
  let D := nerveMap F ≫ ordinaryToSimplicialNerve
    (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})
  have hD {a b : SquarePoset.{u + 2}} (h : a ≤ b) :
      D.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h)) =
        SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm (pullbackSquareMap p q hp h)).val :=
    ordinaryToSimplicialNerve_catInfinity_edge F (homOfLE h) _ rfl
  have hid (C : SmallQuasicategory.{u + 1}) : haveI := C.2
      ∃ F, IsQuasicategoryLeftAdjoint F (𝟙 C.1) :=
    have := C.2
    ⟨𝟙 _, isQuasicategoryLeftAdjoint_of_areHomotopic_id (.refl _) (.refl _)⟩
  have hobj (a : SquarePoset.{u + 2}) (ha : a.down ≠ (0, 0)) :
      IsPresentableQuasicategory.{u, u + 1} (pullbackSquareObj p q hp a).1 := by
    obtain ⟨⟨a₁, a₂⟩⟩ := a
    fin_cases a₁ <;> fin_cases a₂
    exacts [(ha rfl).elim, hB, hX, hY]
  have hmap {a b : SquarePoset.{u + 2}} (h : a ≤ b) (ha : a.down ≠ (0, 0)) :
      haveI := (pullbackSquareObj p q hp a).2
      haveI := (pullbackSquareObj p q hp b).2
      ∃ F, IsQuasicategoryLeftAdjoint F (pullbackSquareMap p q hp h) := by
    obtain ⟨⟨a₁, a₂⟩⟩ := a
    obtain ⟨⟨b₁, b₂⟩⟩ := b
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first
      | exact (not_le_squarePoset (by decide) h).elim
      | exact (ha rfl).elim
      | exact hid _
      | exact hpR
      | exact hqR
  have hbase {a b : SquarePoset.{u + 2}} (h : a ≤ b) (ha : a.down ≠ (0, 0))
      (hb : b.down ≠ (0, 0)) :
      SSet.yonedaEquiv ((catInfinity.edgeEquiv _ _).symm (pullbackSquareMap p q hp h)).val ∈
        prR.{u}.obj (op ⦋1⦌) :=
    mem_prR (hobj a ha) (hobj b hb) _ (hmap h ha)
  let c := largeCatInfinityPullbackCone p q hp
  have : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 2}) := by
    rintro ⟨_⟩
    infer_instance
  have hr : Subcomplex.range c ≤ prR.{u} := by
    refine (isClosedUnderSmallLimitDiagrams_prR (K := (Λ[2, 2] : SSet.{u + 2})) c ?_
      (isLimitDiagram_largeCatInfinityPullbackCone p q hp)).1
    refine isEdgeDeterminedSubcomplex_prR _ fun e ↦ ?_
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    let z : ComposableArrows CospanPoset.{u + 2} 1 :=
      SSet.yonedaEquiv (e ≫ horn22IsoNerveCospan.hom)
    have hz : SSet.yonedaEquiv (e ≫ simplicialLeftConeDiagram.app _ ≫ c) =
        D.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE
          (show cospanPosetInclusion.obj (z.obj 0) ≤ cospanPosetInclusion.obj (z.obj 1) from
            leOfHom (cospanPosetInclusion.map (z.map' 0 1))))) := by
      have h₁ : e ≫ simplicialLeftConeDiagram.app _ ≫ c =
          (e ≫ horn22IsoNerveCospan.hom) ≫ nerveMap cospanPosetInclusion ≫ D := by
        rw [Category.assoc, ← reassoc_of% squareConeChart_base]
        rfl
      refine (congrArg SSet.yonedaEquiv h₁).trans (congrArg (D.app (op ⦋1⦌)) ?_)
      exact CategoryTheory.Functor.ext (fun t ↦ by fin_cases t <;> rfl)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    exact hz ▸ (hD _).symm ▸ hbase _ (z.obj 0).down.2 (z.obj 1).down.2
  let e := horn22LeftConeIsoSquare.{u + 2} ≪≫ squareIsoNerve
  have hc : D.app (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE h)) =
      c.app (op ⦋1⦌) (e.inv.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfLE h))) :=
    congrArg (D.app (op ⦋1⦌)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app e.inv_hom_id (op ⦋1⦌)) _).symm
  rw [← hD h, hc]
  exact hr _ ⟨_, rfl⟩

/-- Let `p : X ⟶ Y` and `q : B ⟶ Y` be right adjoint functors between presentable ∞-categories, and
let `p` be a categorical fibration. Then the pullback is presentable, and its two projections are
right adjoints. -/
theorem isPresentableQuasicategory_and_rightAdjoints_of_isPullback {P X B Y : SSet.{u + 1}}
    [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsPullback a b p q) (hp : SSet.categoricalFibrations p)
    (hX : IsPresentableQuasicategory.{u, u + 1} X) (hB : IsPresentableQuasicategory.{u, u + 1} B)
    (hY : IsPresentableQuasicategory.{u, u + 1} Y)
    (hpR : ∃ F, IsQuasicategoryLeftAdjoint F p) (hqR : ∃ F, IsQuasicategoryLeftAdjoint F q) :
    IsPresentableQuasicategory.{u, u + 1} P ∧
      (∃ F, IsQuasicategoryLeftAdjoint F a) ∧ ∃ F, IsQuasicategoryLeftAdjoint F b := by
  have := quasicategory_pullback_of_categoricalFibration p q hp
  let X' : SmallQuasicategory.{u + 1} := ⟨X, inferInstance⟩
  let B' : SmallQuasicategory.{u + 1} := ⟨B, inferInstance⟩
  let Y' : SmallQuasicategory.{u + 1} := ⟨Y, inferInstance⟩
  have h₁ := of_mem_prR _ (pullback_mem_prR (X := X') (B := B') (Y := Y') p q hp hX hB hY hpR hqR
    (show (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ≤ ⟨(1, 0)⟩ from ULift.up_le.2 (by decide)))
  have h₂ := of_mem_prR _ (pullback_mem_prR (X := X') (B := B') (Y := Y') p q hp hX hB hY hpR hqR
    (show (⟨(0, 0)⟩ : SquarePoset.{u + 2}) ≤ ⟨(0, 1)⟩ from ULift.up_le.2 (by decide)))
  obtain ⟨hP, F₁, h₁⟩ : IsPresentableQuasicategory.{u, u + 1} (pullback p q) ∧
    ∃ F, IsQuasicategoryLeftAdjoint F (pullback.fst p q) := h₁
  obtain ⟨-, F₂, h₂⟩ : IsPresentableQuasicategory.{u, u + 1} (pullback p q) ∧
    ∃ F, IsQuasicategoryLeftAdjoint F (pullback.snd p q) := h₂
  let e := sq.isoPullback
  refine ⟨hP.of_categoricalEquivalences (e := e.inv) (categoricalEquivalences.of_isIso _),
    ⟨F₁ ≫ e.inv, h₁.of_endpointIso (Iso.refl X) e ?_ ?_⟩,
    ⟨F₂ ≫ e.inv, h₂.of_endpointIso (Iso.refl B) e ?_ ?_⟩⟩
  all_goals simp [e]

end HigherAlgebra.AdjointableDiagrams
