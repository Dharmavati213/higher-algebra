module

public import HigherAlgebra.Excision.Defs
public import HigherAlgebra.Pointed.CofiberAdjunction
public import HigherAlgebra.Pointed.CofiberSequences
public import HigherAlgebra.Quasicategories.RepresentedMorphisms
public import HigherAlgebra.Quasicategories.TransformationComponents
public import HigherAlgebra.Spectra.Evaluation.Defs
public import HigherAlgebra.Stable.StableQuasicategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.EquivalencePullbackSquares
public import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
public import HigherToposTheory.Chapter7.PointedGroupEMDefinition
public import HigherToposTheory.Chapter7.PointedGroupObjects
public import HigherToposTheory.Chapter7.PointedObjects
import HigherAlgebra.Excision.ChangeOfSource
import HigherAlgebra.Excision.Cofiber
import HigherAlgebra.Excision.RightExact
import HigherAlgebra.Fibrations.CylinderLifting
import HigherAlgebra.FiniteSpaces.Colimits
import HigherAlgebra.Limits.ArrowKanExtension
import HigherAlgebra.Limits.ColimitCones
import HigherAlgebra.Limits.KanExtensionHomotopies
import HigherAlgebra.Limits.PushoutCoproduct
import HigherAlgebra.Limits.Rectangles
import HigherAlgebra.Limits.SpanExtensions
import HigherAlgebra.Pointed.FiberPullbacks
import HigherAlgebra.Pointed.SuspensionColimits
import HigherAlgebra.Pointed.ZeroObjects
import HigherAlgebra.PointedObjects.Colimits
import HigherAlgebra.PointedObjects.Free
import HigherAlgebra.Quasicategories.HomotopyExtension
import HigherAlgebra.Spectra.FiniteSpacesUniversal
import HigherAlgebra.Stable.FiniteLimits
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.LocalObjectLimits
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.PresheafToposCotensors
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.CoefficientSheafIntersection
import HigherToposTheory.Chapter7.CompactGlobalSectionsMate
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PresheafProductTopoi
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

/-!
# Free-pointing pushout squares and cofiber transposes

Auxiliary lemmas on pushout squares, cofiber transposes, and the unit and counit homotopies of
the free-pointing adjunction `C ⇄ C∗` used in `HigherAlgebra.Spectra.StableEvaluation` to prove
Higher Algebra Lemma 1.4.2.19 and Proposition 1.4.2.21.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherAlgebra.Excision HigherAlgebra.FiniteSpaces HigherAlgebra.Limits
open HigherAlgebra.Pointed HigherAlgebra.PointedObjects HigherAlgebra.Quasicategories
open HigherAlgebra.Stable
open HigherToposTheory.CoefficientSheafIntersection (functorSwapIso functorSwapIso_hom_evalAtVertex)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge isPushoutSquare_braiding_iff)
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial IsFinal
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Spectra

private abbrev Sq := (Δ[1] : SSet.{u}) ⊗ Δ[1]

/-! ### Auxiliary lemmas on pushout squares, cofibers, and adjunctions -/

theorem exists_cofiberSection {D : SSet.{u}} [D.Quasicategory] (hD : IsStable D) :
    ∃ s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u}),
      s ≫ topEdge D = 𝟙 _ := by
  obtain ⟨θ, hθ_eq, hθ_triv⟩ := exists_trivialKanFibrations_topEdge hD.1
  have htop : arrowsWithCofiber D = ⊤ := by
    refine top_le_iff.mp fun n x _ => ?_
    rw [arrowsWithCofiber, mem_fullSubcategory_obj]
    intro v
    exact (hD.2.1 _).2
  have : IsIso (arrowsWithCofiber D).ι := by rw [htop]; infer_instance
  have htriv : trivialKanFibrations (topEdge D) := by
    rw [← hθ_eq]
    exact trivialKanFibrations.comp_mem _ _ hθ_triv (trivialKanFibrations.of_isIso _)
  exact exists_section_of_trivialKanFibrations htriv

private theorem represents_const_eqToHom {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
    (hx : x = z) (hy : y = z) :
    Represents (SSet.const z) (eqToHom (congrArg HomotopyCategory.mk (hx.trans hy.symm))) := by
  cases hx; cases hy
  exact represents_const _

theorem natTransComponent_whiskerLeft_eq {L K Y : SSet.{u}} [Y.Quasicategory]
    (k : L ⟶ K) {f g : K ⟶ Y} {f' g' : L ⟶ Y} (hf : k ≫ f = f') (hg : k ≫ g = g')
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) (x : L _⦋0⦌) :
    natTransComponent (natTransWhiskerLeft k hf hg φ) x =
      eqToHom (congrArg (fun t : L ⟶ Y => HomotopyCategory.mk (t.app (op ⦋0⦌) x)) hf.symm) ≫
        natTransComponent φ (k.app (op ⦋0⦌) x) ≫
        eqToHom (congrArg (fun t : L ⟶ Y => HomotopyCategory.mk (t.app (op ⦋0⦌) x)) hg) := by
  subst hf hg
  exact (natTransComponent_whiskerLeft k φ x).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem eqToHom_homMk_eqToHom_local {C : SSet.{u}} [C.Quasicategory]
    {a b c d : C _⦋0⦌} (e₁ : Edge a b) (e₂ : Edge c d) (he : e₁.edge = e₂.edge)
    (h1 : mk a = mk c) (h2 : mk b = mk d) :
    homMk e₁ = eqToHom h1 ≫ homMk e₂ ≫ eqToHom h2.symm := by
  have ha : a = c := HomotopyCategory.objEquiv.symm.injective h1
  have hb : b = d := HomotopyCategory.objEquiv.symm.injective h2
  subst ha hb
  simpa using congrArg homMk (Edge.ext he)

theorem isPushoutSquare_of_isEquivalenceEdge_vertical {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsEquivalenceEdge (squareLeftEdge σ)) (h₁ : IsEquivalenceEdge (squareRightEdge σ)) :
    IsPushoutSquare σ := by
  rw [← isPushoutSquare_braiding_iff]
  have htop : IsEquivalenceEdge (SSet.ι₀ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) := h₀
  have hbot : IsEquivalenceEdge (SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ) := h₁
  exact (isPushoutSquare_iff_isEquivalenceEdge_ι₁ _ htop).mpr hbot

private theorem isPushoutSquare_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory]
    {σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (h : AreHomotopic σ τ) :
    IsPushoutSquare σ ↔ IsPushoutSquare τ :=
  isColimitDiagram_iff_of_areHomotopic (h.comp_left horn20RightConeIsoSquare.hom)

/-- If two edges in `(ihom Δ[1]).obj C` represent the same morphism in the homotopy category, then
the corresponding squares are homotopic, so one is a pushout square iff the other is. -/
theorem isPushoutSquare_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {a b : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} {e₁ e₂ : Edge a b}
    (he : homMk e₁ = homMk e₂) :
    IsPushoutSquare (uncurry (SSet.yonedaEquiv.symm e₁.edge)) ↔
      IsPushoutSquare (uncurry (SSet.yonedaEquiv.symm e₂.edge)) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hhom : AreHomotopic (SSet.yonedaEquiv.symm e₁.edge : (Δ[1] : SSet.{u}) ⟶ _)
      (SSet.yonedaEquiv.symm e₂.edge) := by
    rw [areHomotopic_iff_nonempty_iso]
    obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (e := e₁) (f := Edge.id b) (g := e₂) (by rw [HomotopyCategory.homMk_id, Category.comp_id, he])
    -- Build a homotopy `Δ[1] ⊗ Δ[1] ⟶ Fun(Δ[1], C)` from `e₁` to `e₂` that is constant at `0` and `1`.
    let sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
      HigherToposTheory.ordinalProductMap
        ⟨fun p : Fin 2 × Fin 2 => if p.1 = 0 then 0 else if p.2 = 0 then 1 else 2, by decide⟩ ≫
        SSet.yonedaEquiv.symm t.simplex
    have h0 : SSet.ι₀ ≫ sq = SSet.yonedaEquiv.symm e₁.edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← t.d₂, ← Equiv.apply_symm_apply SSet.yonedaEquiv t.simplex,
        ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      congr 1
      dsimp only [sq]
      rw [← Category.assoc]
      congr 1
      exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
        (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun i => by fin_cases i <;> rfl)
    have h1 : SSet.ι₁ ≫ sq = SSet.yonedaEquiv.symm e₂.edge := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← t.d₁, ← Equiv.apply_symm_apply SSet.yonedaEquiv t.simplex,
        ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      congr 1
      dsimp only [sq]
      rw [← Category.assoc]
      congr 1
      exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
        (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun i => by fin_cases i <;> rfl)
    let H : SSet.Homotopy (SSet.yonedaEquiv.symm e₁.edge) (SSet.yonedaEquiv.symm e₂.edge) :=
      { h := sq
        h₀ := h0
        h₁ := h1
        rel := ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u}))).isInitialObj
          (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    have hiso : IsIso (natTransHom H) := by
      rw [isIso_iff_isIso_natTransComponent]
      intro v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [natTransComponent_natTransHom]
      fin_cases i
      · have hconst : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ H.h =
            SSet.const a := by
          dsimp only [H, sq]
          have hmap : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫
              HigherToposTheory.ordinalProductMap
                ⟨fun p : Fin 2 × Fin 2 => if p.1 = 0 then 0 else if p.2 = 0 then 1 else 2, by decide⟩ =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          rw [← Category.assoc, hmap, SSet.const_comp]
          congr 1
          have hd2 := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ _ =>
            f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
            (show SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm t.simplex =
                SSet.yonedaEquiv.symm e₁.edge by
              apply SSet.yonedaEquiv.injective
              rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₂,
                Equiv.apply_symm_apply])
          rw [HigherAlgebra.Quasicategories.edge_app_zero] at hd2
          exact hd2
        have h0' : (SSet.yonedaEquiv.symm e₁.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a :=
          HigherAlgebra.Quasicategories.edge_app_zero e₁
        have h1' : (SSet.yonedaEquiv.symm e₂.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a :=
          HigherAlgebra.Quasicategories.edge_app_zero e₂
        have hrep : Represents (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫ H.h)
            (eqToHom (congrArg mk (h0'.trans h1'.symm))) := by
          rw [hconst]
          exact represents_const_eqToHom h0' h1'
        have heq := (hrep.unique ⟨SliceClassification.homEdge H _, SliceClassification.homEdge_yoneda H _, rfl⟩).symm
        change IsIso (homMk (SliceClassification.homEdge H (stdSimplex.obj₀Equiv.symm (0 : Fin 2))))
        rw [heq]
        infer_instance
      · have hconst : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ H.h =
            SSet.const b := by
          dsimp only [H, sq]
          have hmap : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
              HigherToposTheory.ordinalProductMap
                ⟨fun p : Fin 2 × Fin 2 => if p.1 = 0 then 0 else if p.2 = 0 then 1 else 2, by decide⟩ =
              SSet.stdSimplex.δ (0 : Fin 3) :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          rw [← Category.assoc, hmap]
          apply SSet.yonedaEquiv.injective
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, t.d₀]
          change ((ihom (Δ[1] : SSet.{u})).obj C).σ 0 b = SSet.yonedaEquiv (SSet.const b)
          exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => ((ihom (Δ[1] : SSet.{u})).obj C).map f.op b)
            (SimplexCategory.isTerminalZero.hom_ext _ _)
        have h0' : (SSet.yonedaEquiv.symm e₁.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b :=
          HigherAlgebra.Quasicategories.edge_app_one e₁
        have h1' : (SSet.yonedaEquiv.symm e₂.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b :=
          HigherAlgebra.Quasicategories.edge_app_one e₂
        have hrep : Represents (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ H.h)
            (eqToHom (congrArg mk (h0'.trans h1'.symm))) := by
          rw [hconst]
          exact represents_const_eqToHom h0' h1'
        have heq := (hrep.unique ⟨SliceClassification.homEdge H _, SliceClassification.homEdge_yoneda H _, rfl⟩).symm
        change IsIso (homMk (SliceClassification.homEdge H (stdSimplex.obj₀Equiv.symm (1 : Fin 2))))
        rw [heq]
        infer_instance
    exact ⟨asIso (natTransHom H)⟩
  exact isPushoutSquare_iff_of_areHomotopic ((areHomotopic_curry_iff _ _).mp (by
    rwa [curry_uncurry, curry_uncurry]))

/-- For the cofiber adjunction `cofiberFunctor s ⊣ G`, if the adjoint morphism `u_k : a(k) ⟶ G(b(k))`
is represented by a pushout square in `D`, then its transpose `v_k : cofib(a(k)) ⟶ b(k)` is an
isomorphism in `hD`. -/
theorem isIso_cofiber_transpose_of_isPushoutSquare {D : SSet.{u}} [D.Quasicategory]
    (hD : IsPointed D)
    {s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u})}
    (hs : s ≫ topEdge D = 𝟙 _)
    {G : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D}
    (hG : G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = 𝟙 D)
    (hG₀ : ∀ x : D _⦋0⦌, IsPointwiseLeftKan targetVertex
      ((functionSpaceVertexEquiv _ D).symm (G.app (op ⦋0⦌) x)))
    {η : AdjunctionUnitTransformation (cofiberFunctor s) G} (hη : IsCofiberUnit s η)
    {f : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌} {y : D _⦋0⦌}
    (v : mk ((cofiberFunctor s).app (op ⦋0⦌) f) ⟶ mk y)
    {e : Edge f (G.app (op ⦋0⦌) y)}
    (he : homMk e = natTransComponent (natTransHom η) f ≫ (mapHomotopyCategory G).map v)
    (hpo : IsPushoutSquare (uncurry (SSet.yonedaEquiv.symm e.edge))) :
    IsIso v := by
  have : ((ihom (Δ[1] : SSet.{u})).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  -- Represent `η_f` by a pushout square `A` and `G(v)` by a square `B`.
  obtain ⟨ev0, rfl⟩ := exists_edge_of_homotopyCategory_hom v
  let ev : Edge ((cofiberFunctor s).app (op ⦋0⦌) f) y := ev0
  let A : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    uncurry (SSet.yonedaEquiv.symm (SliceClassification.homEdge η f).edge)
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D :=
    uncurry (SSet.yonedaEquiv.symm (ev.map G).edge)
  have hA_po : IsPushoutSquare A := by
    obtain ⟨H, h₁, h₂⟩ := hη
    have hA_eq : A = (functionSpaceVertexEquiv _ D).symm ((squaresOfHomotopy η.h).app (op ⦋0⦌) f) := by
      dsimp only [A]
      rw [SliceClassification.homEdge_yoneda]
      exact (functionSpaceVertexEquiv_symm_squaresOfHomotopy η.h f).symm
    rw [hA_eq]
    refine isPushoutSquare_of_homotopy H (by change _ = fst _ _ ≫ s ≫ topEdge D; rw [h₁, hs, Category.comp_id])
      (by rw [h₂, Category.assoc]) f ?_ ?_ ?_
    · have h := ((mem_fullSubcategory_obj_zero _ _).mp (s.app (op ⦋0⦌) f).2).1
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h
      exact h.2
    · rw [squaresOfHomotopy_evalAtVertex, reassoc_of% η.h₁]
      have h := (isPointwiseLeftKan_targetVertex_iff_isZero hD _).mp
        (hG₀ ((cofiberFunctor s).app (op ⦋0⦌) f))
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h
      exact h.2
    · exact ((mem_fullSubcategory_obj_zero _ _).mp (s.app (op ⦋0⦌) f).2).2
  -- Paste `(β_ Δ[1] Δ[1]).hom ≫ A` and `(β_ Δ[1] Δ[1]).hom ≫ B`.
  have hmatch : squareRightEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ A) =
      squareLeftEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B) := by
    have h1 : squareRightEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ A) =
        (functionSpaceVertexEquiv _ D).symm (G.app (op ⦋0⦌) ((cofiberFunctor s).app (op ⦋0⦌) f)) := by
      dsimp only [A, squareRightEdge]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      rw [← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
      congr 1
      exact HigherAlgebra.Quasicategories.edge_app_one (SliceClassification.homEdge η f)
    have h2 : squareLeftEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B) =
        (functionSpaceVertexEquiv _ D).symm (G.app (op ⦋0⦌) ((cofiberFunctor s).app (op ⦋0⦌) f)) := by
      dsimp only [B, squareLeftEdge]
      rw [← Category.assoc, CartesianMonoidalCategory.lift_braiding_hom]
      rw [← LocalEquivalences.functionSpaceVertexEquiv_symm_app]
      congr 1
      exact HigherAlgebra.Quasicategories.edge_app_zero (ev.map G)
    exact h1.trans h2.symm
  obtain ⟨P, hPl, hPr⟩ := exists_rectangle ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ A)
    ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B) hmatch
  -- The outer square `(β_ Δ[1] Δ[1]).hom ≫ outerSquareInclusion ≫ P` represents `η_f ≫ G(v) = homMk e`.
  let T : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj D := curry ((β_ (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u})).hom ≫ P)
  have hT_face (i : Fin 3) (M : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
      (hM : (SSet.stdSimplex.δ i ⊗ₘ 𝟙 Δ[1]) ≫ P = M) :
      SSet.stdSimplex.δ i ≫ T = curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ M) := by
    apply uncurry_injective
    dsimp only [T]
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← hM, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ P) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hd2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ T =
      SSet.yonedaEquiv.symm (SliceClassification.homEdge η f).edge := by
    rw [hT_face 2 _ hPl, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have hd0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ T = SSet.yonedaEquiv.symm (ev.map G).edge := by
    rw [hT_face 0 _ hPr, SymmetricCategory.symmetry_assoc, curry_uncurry]
  let e_out : Edge f (G.app (op ⦋0⦌) y) :=
    Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ T))
      (by
        have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hd2
        rw [HigherAlgebra.Quasicategories.edge_app_zero] at h
        have h0 : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
            SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ SSet.stdSimplex.δ (2 : Fin 3) :=
          LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
            (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl)
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          ← Category.assoc, h0, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
        exact h)
      (by
        have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hd0
        rw [HigherAlgebra.Quasicategories.edge_app_one] at h
        have h1 : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ SSet.stdSimplex.δ (0 : Fin 3) :=
          LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
            (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl)
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          ← Category.assoc, h1, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
        exact h)
  have he_out_eq : homMk e_out = homMk e := by
    have he' : homMk e = homMk (SliceClassification.homEdge η f) ≫ homMk (ev.map G) := by
      change homMk e = natTransComponent (natTransHom η) f ≫ (mapHomotopyCategory G).map (homMk ev) at he
      rw [he, natTransComponent_natTransHom, SSet.mapHomotopyCategory_map_homMk]
      rfl
    rw [he']
    exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv T)
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd2, Equiv.apply_symm_apply])
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd0, Equiv.apply_symm_apply])
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; rfl))).symm
  have houter_eq : uncurry (SSet.yonedaEquiv.symm e_out.edge) =
      (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ P := by
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ T))) = _
    have hδ1 : (SSet.stdSimplex.δ (1 : Fin 3) ⊗ₘ 𝟙 Δ[1]) ≫ P = outerSquareInclusion ≫ P := rfl
    rw [Equiv.symm_apply_apply, hT_face 1 _ hδ1, uncurry_curry]
  have houter_po : IsPushoutSquare (outerSquareInclusion ≫ P) := by
    rw [← isPushoutSquare_braiding_iff, ← houter_eq]
    exact (isPushoutSquare_iff_of_homMk_eq he_out_eq).mpr hpo
  have hright_po : IsPushoutSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B) := by
    rw [← hPr]
    exact (isPushoutSquare_right_iff_outer_of_left P
      (hPl.symm ▸ (isPushoutSquare_braiding_iff A).mpr hA_po)).mpr houter_po
  -- Top edge of `(β_ Δ[1] Δ[1]).hom ≫ B` is `ev ≫ G ≫ ev₀` (between zero objects), bottom is `ev`.
  have htop_eq : IsEquivalenceEdge (SSet.ι₀ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B) := by
    have hside : SSet.ι₀ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B =
        SSet.yonedaEquiv.symm ev.edge ≫ G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D := by
      dsimp only [B]
      have h1 : SSet.ι₀ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      rw [← Category.assoc, h1, ← comp_evalAtVertex]
      have h2 : SSet.yonedaEquiv.symm (ev.map G).edge = SSet.yonedaEquiv.symm ev.edge ≫ G := by
        rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
      rw [h2, Category.assoc]
    rw [hside]
    have h0 (i : Fin 2) : IsFinal D ((SSet.yonedaEquiv.symm ev.edge ≫ G ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
      have hz := (isPointwiseLeftKan_targetVertex_iff_isZero hD _).mp
        (hG₀ ((SSet.yonedaEquiv.symm ev.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at hz
      exact hz.2
    have hsrc : D.δ 1 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ev.edge ≫ G ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D)) =
        (SSet.yonedaEquiv.symm ev.edge ≫ G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
        SSet.const_comp, SSet.yonedaEquiv_const]
    have htgt : D.δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ev.edge ≫ G ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D)) =
        (SSet.yonedaEquiv.symm ev.edge ≫ G ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) D).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
        SSet.const_comp, SSet.yonedaEquiv_const]
    obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr (hsrc ▸ h0 0)).isTerminal_homotopyCategory
    obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr (htgt ▸ h0 1)).isTerminal_homotopyCategory
    exact ⟨⟨t₀.from _, t₀.hom_ext _ _, t₁.hom_ext _ _⟩⟩
  have hbot_eq : IsEquivalenceEdge (SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B) :=
    (isPushoutSquare_iff_isEquivalenceEdge_ι₁ _ htop_eq).mp hright_po
  have hside1 : SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B = SSet.yonedaEquiv.symm ev.edge := by
    dsimp only [B]
    have h1 : SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [← Category.assoc, h1, ← comp_evalAtVertex]
    have h2 : SSet.yonedaEquiv.symm (ev.map G).edge = SSet.yonedaEquiv.symm ev.edge ≫ G := by
      rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
    rw [h2, Category.assoc, hG, Category.comp_id]
  rw [hside1] at hbot_eq
  have hev_hom : homMk ev =
      eqToHom (congrArg mk (by rw [Equiv.apply_symm_apply]; exact ev.src_eq.symm)) ≫
        homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ev.edge))) ≫
        eqToHom (congrArg mk (by rw [Equiv.apply_symm_apply]; exact ev.tgt_eq)) :=
    eqToHom_homMk_eqToHom_local ev (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ev.edge)))
      (Equiv.apply_symm_apply _ _).symm
      (congrArg mk (by rw [Equiv.apply_symm_apply]; exact ev.src_eq.symm))
      (congrArg mk (by rw [Equiv.apply_symm_apply]; exact ev.tgt_eq.symm))
  change IsIso (homMk ev)
  rw [hev_hom]
  have : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ev.edge)))) := hbot_eq
  infer_instance

/-- Given a pushout square `τ` and another square `σ` agreeing on the span `Λ[2, 0]`, there is a
homotopy `τ ⟶ σ` whose restriction to the span is constant. -/
private theorem exists_homotopy_of_isPushoutSquare_span {C : SSet.{u}} [C.Quasicategory]
    {τ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hτ_po : IsPushoutSquare τ)
    (hτ_span : simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ τ =
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ σ) :
    ∃ H : SSet.Homotopy τ σ,
      ∀ w : (Λ[2, 0] : SSet.{u}) _⦋0⦌,
        lift (SSet.const ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
          horn20RightConeIsoSquare.hom).app (op ⦋0⦌) w)) (𝟙 Δ[1]) ≫ H.h =
        SSet.const (τ.app (op ⦋0⦌) ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
          horn20RightConeIsoSquare.hom).app (op ⦋0⦌) w)) := by
  have : (Λ[2, 0] : SSet.{u}).Quasicategory := HigherAlgebra.Limits.Span.quasicategory_span
  let coneB := rightConeBaseObjects (Λ[2, 0] : SSet.{u})
  let bIso := rightConeBaseIso (Λ[2, 0] : SSet.{u})
  have hKan : IsPointwiseLeftKan coneB (horn20RightConeIsoSquare.hom ≫ τ) :=
    (isPointwiseLeftKan_iff_isColimitDiagram _).mpr hτ_po
  have hspan_eq : (fullSubcategory _ coneB).ι ≫ horn20RightConeIsoSquare.hom ≫ τ =
      (fullSubcategory _ coneB).ι ≫ horn20RightConeIsoSquare.hom ≫ σ := by
    apply (cancel_epi bIso.hom).mp
    calc bIso.hom ≫ (fullSubcategory _ coneB).ι ≫ horn20RightConeIsoSquare.hom ≫ τ
        = (bIso.hom ≫ (fullSubcategory _ coneB).ι) ≫ horn20RightConeIsoSquare.hom ≫ τ := by
            rw [← Category.assoc]
      _ = simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ τ := by
            rw [rightConeBaseIso_hom_ι]
      _ = simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ σ := hτ_span
      _ = (bIso.hom ≫ (fullSubcategory _ coneB).ι) ≫ horn20RightConeIsoSquare.hom ≫ σ := by
            rw [rightConeBaseIso_hom_ι]
      _ = bIso.hom ≫ (fullSubcategory _ coneB).ι ≫ horn20RightConeIsoSquare.hom ≫ σ := by
            rw [Category.assoc]
  let hH_const : SSet.Homotopy
      ((fullSubcategory _ coneB).ι ≫ horn20RightConeIsoSquare.hom ≫ τ)
      ((fullSubcategory _ coneB).ι ≫ horn20RightConeIsoSquare.hom ≫ σ) :=
    { h := fst _ _ ≫ (fullSubcategory _ coneB).ι ≫ horn20RightConeIsoSquare.hom ≫ τ
      h₀ := by
        rw [← Category.assoc, SSet.ι₀, CartesianMonoidalCategory.lift_fst, Category.id_comp]
        rfl
      h₁ := by
        rw [← Category.assoc, SSet.ι₁, CartesianMonoidalCategory.lift_fst, Category.id_comp, hspan_eq]
        rfl
      rel := ((Subcomplex.isInitialBot (X := (fullSubcategory _ coneB : SSet.{u}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have : (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).Quasicategory :=
    HigherToposTheory.quasicategory_simplicialJoin _ _
  obtain ⟨Hcone, hHcone⟩ : ∃ Hcone : SSet.Homotopy (horn20RightConeIsoSquare.hom ≫ τ)
      (horn20RightConeIsoSquare.hom ≫ σ),
      (fullSubcategory _ coneB).ι ▷ Δ[1] ≫ Hcone.h = hH_const.h := by
    have := quasicategory_ihom (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})) C
    have := quasicategory_ihom (fullSubcategory _ coneB : SSet.{u}) C
    let p := (pre (fullSubcategory _ coneB).ι).app C
    let e₀ : Edge (functionSpaceVertexEquiv _ C ((fullSubcategory _ coneB).ι ≫
        horn20RightConeIsoSquare.hom ≫ τ))
      (functionSpaceVertexEquiv _ C ((fullSubcategory _ coneB).ι ≫
        horn20RightConeIsoSquare.hom ≫ σ)) :=
      Edge.mk (SSet.yonedaEquiv (curry hH_const.h))
        (by
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
            SSet.const_comp, SSet.yonedaEquiv_const,
            HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
          exact congrArg _ hH_const.h₀)
        (by
          rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
            SSet.const_comp, SSet.yonedaEquiv_const,
            HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
          exact congrArg _ hH_const.h₁)
    let d : Edge (p.app _ (functionSpaceVertexEquiv _ C (horn20RightConeIsoSquare.hom ≫ τ)))
        (p.app _ (functionSpaceVertexEquiv _ C (horn20RightConeIsoSquare.hom ≫ σ))) :=
      Edge.mk e₀.edge (e₀.src_eq.trans (functionSpaceVertexEquiv_pre _ _).symm)
        (e₀.tgt_eq.trans (functionSpaceVertexEquiv_pre _ _).symm)
    obtain ⟨φ, hφ⟩ :=
      (HigherToposTheory.CompactGlobalSectionsMate.bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan
        coneB _ _ hKan).2 (homMk d)
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    have : InnerFibration p := ((SSet.quasicategoryIsofibrations_iff _).1
      (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono _ C)).1
    obtain ⟨e', he', -⟩ :=
      LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration p e d hφ
    let Hc : SSet.Homotopy (horn20RightConeIsoSquare.hom ≫ τ)
        (horn20RightConeIsoSquare.hom ≫ σ) :=
      { h := uncurry (SSet.yonedaEquiv.symm e'.edge)
        h₀ := (functionSpaceVertexEquiv _ C).injective (by
          have hι : SSet.ι₀ = lift (𝟙 (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})))
              (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          change functionSpaceVertexEquiv _ C (SSet.ι₀ ≫ uncurry (SSet.yonedaEquiv.symm e'.edge)) =
            functionSpaceVertexEquiv _ C (horn20RightConeIsoSquare.hom ≫ τ)
          rw [hι, ← HigherToposTheory.PresheafToposCotensors.curry_app_vertex, curry_uncurry]
          exact HigherAlgebra.Quasicategories.edge_app_zero e')
        h₁ := (functionSpaceVertexEquiv _ C).injective (by
          have hι : SSet.ι₁ = lift (𝟙 (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})))
              (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          change functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ uncurry (SSet.yonedaEquiv.symm e'.edge)) =
            functionSpaceVertexEquiv _ C (horn20RightConeIsoSquare.hom ≫ σ)
          rw [hι, ← HigherToposTheory.PresheafToposCotensors.curry_app_vertex, curry_uncurry]
          exact HigherAlgebra.Quasicategories.edge_app_one e')
        rel := ((Subcomplex.isInitialBot (X := simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}))).isInitialObj
          (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    refine ⟨Hc, ?_⟩
    dsimp only [Hc]
    rw [← uncurry_pre_app, SSet.yonedaEquiv_symm_comp]
    refine (congrArg (fun z : Edge _ _ => uncurry (SSet.yonedaEquiv.symm z.edge)) he').trans ?_
    exact (congrArg uncurry (Equiv.symm_apply_apply SSet.yonedaEquiv (curry hH_const.h))).trans
      (uncurry_curry _)
  let H : SSet.Homotopy τ σ :=
    { h := horn20RightConeIsoSquare.inv ▷ Δ[1] ≫ Hcone.h
      h₀ := by
        change SSet.ι₀ ≫ _ = τ
        have h : SSet.ι₀ ≫ horn20RightConeIsoSquare.inv ▷ Δ[1] =
            horn20RightConeIsoSquare.inv ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
        rw [← Category.assoc, h, Category.assoc, Hcone.h₀, Iso.inv_hom_id_assoc]
      h₁ := by
        change SSet.ι₁ ≫ _ = σ
        have h : SSet.ι₁ ≫ horn20RightConeIsoSquare.inv ▷ Δ[1] =
            horn20RightConeIsoSquare.inv ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
        rw [← Category.assoc, h, Category.assoc, Hcone.h₁, Iso.inv_hom_id_assoc]
      rel := ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u}) ⊗ Δ[1])).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  refine ⟨H, fun w => ?_⟩
  have hfac : lift (SSet.const ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
      horn20RightConeIsoSquare.hom).app (op ⦋0⦌) w)) (𝟙 Δ[1]) ≫
      horn20RightConeIsoSquare.inv ▷ Δ[1] =
      lift (SSet.const (bIso.hom.app (op ⦋0⦌) w)) (𝟙 Δ[1]) ≫
      (fullSubcategory _ coneB).ι ▷ Δ[1] := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
      congr 1
      have h1 : ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom) ≫
          horn20RightConeIsoSquare.inv).app (op ⦋0⦌) w =
          (bIso.hom ≫ (fullSubcategory _ coneB).ι).app (op ⦋0⦌) w := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, rightConeBaseIso_hom_ι]
      exact h1
    · simp
  dsimp only [H]
  rw [← Category.assoc, hfac, Category.assoc, hHcone]
  dsimp only [hH_const]
  rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp]
  congr 1
  change ((bIso.hom ≫ (fullSubcategory _ coneB).ι) ≫ horn20RightConeIsoSquare.hom ≫ τ).app (op ⦋0⦌) w = _
  rw [rightConeBaseIso_hom_ι]
  rfl

private theorem isIso_natTransComponent_freePointing_unit_square {C : SSet.{u}} [C.Quasicategory]
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    {η : AdjunctionUnitTransformation f (pointedObjectsTarget C)} (hη : η.IsUnit)
    (x : C _⦋0⦌) (σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h00 : IsInitial C (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = x)
    (h10 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = (f ≫ pointedObjectsTarget C).app (op ⦋0⦌) x)
    (r_pt : (pointedObjects C : SSet.{u}) _⦋0⦌)
    (hr_pt : r_pt.val = functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (squareRightEdge σ))
    (hr_iso : ∃ e : HomotopyCategory.mk r_pt ≅ HomotopyCategory.mk (f.app (op ⦋0⦌) x),
      (mapHomotopyCategory (pointedObjectsTarget C)).map e.hom =
        eqToHom (by
          have hTr : (pointedObjectsTarget C).app (op ⦋0⦌) r_pt =
              σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
            change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) r_pt.val = _
            rw [hr_pt, evalAtVertex_app_functionSpaceVertexEquiv]; rfl
          exact congrArg HomotopyCategory.mk (hTr.trans h11)))
    (hbot : Represents (squareBottomEdge σ)
      (eqToHom (congrArg HomotopyCategory.mk h01) ≫ natTransComponent (natTransHom η) x ≫
        eqToHom (congrArg HomotopyCategory.mk h11.symm)))
    (hτ_po : IsPushoutSquare τ)
    (H : SSet.Homotopy τ σ)
    (hτ00 : τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0))
    (hτ10 : τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0))
    (hτ01 : τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1))
    (hH10 : natTransComponent (natTransHom H) (squareShapeVertex 1 0) = eqToHom (congrArg mk hτ10))
    (hH01 : natTransComponent (natTransHom H) (squareShapeVertex 0 1) = eqToHom (congrArg mk hτ01)) :
    IsIso (natTransComponent (natTransHom H) (squareShapeVertex 1 1)) := by
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  let T : P ⟶ C := pointedObjectsTarget C
  have : P.Quasicategory := inferInstance
  let y := τ.app (op ⦋0⦌) (squareShapeVertex 1 1)
  let k : mk y ⟶ mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    natTransComponent (natTransHom H) (squareShapeVertex 1 1)
  -- Build pointed object `y_pt` (right edge of `τ`).
  have hy_mem : functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (squareRightEdge τ) ∈
      (pointedObjects C).obj (op ⦋0⦌) :=
    (PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff _).mpr (by
      change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ C (squareRightEdge τ)))
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact hτ10.symm ▸ h10)
  let y_pt : P _⦋0⦌ := ⟨functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (squareRightEdge τ), hy_mem⟩
  obtain ⟨er, her⟩ := hr_iso
  -- Restrict `H` to the right edge to get a morphism `k_P : y_pt ⟶ r_pt` in `hP` with `T(k_P) = k`.
  let rightIncl : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])
  let H_right : SSet.Homotopy (squareRightEdge τ) (squareRightEdge σ) :=
    SliceClassification.homotopyPrecomp rightIncl H
  have hH_right_mem : Subcomplex.range (curry H_right.h) ≤ pointedObjects C := by
    rw [HigherToposTheory.pointedObjects_eq_fullSubcategory]
    refine range_le_fullSubcategory_of_vertices _ _ fun v => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have h0 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        H_right.h = squareRightEdge τ := H_right.h₀
    have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        H_right.h = squareRightEdge σ := H_right.h₁
    have hmem : (curry H_right.h).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) ∈
        (pointedObjects C).obj (op ⦋0⦌) :=
      (PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff _).mpr (by
        change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
          ((curry H_right.h).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
        rw [HigherToposTheory.PresheafToposCotensors.curry_app_vertex,
          evalAtVertex_app_functionSpaceVertexEquiv]
        fin_cases i
        · change IsFinal C ((lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H_right.h).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))
          rw [h0]; exact hτ10.symm ▸ h10
        · change IsFinal C ((lift (𝟙 (Δ[1] : SSet.{u}))
            (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H_right.h).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))
          rw [h1]; exact h10)
    rw [HigherToposTheory.pointedObjects_eq_fullSubcategory] at hmem
    exact (mem_fullSubcategory_obj_zero
      (fun x => stronglyFinal C ((mapHomotopyCategory
        (LeanFormalizations.Quasicategories.arrowEndpoint C 0)).obj x)) _).mp hmem
  let eP_map : (Δ[1] : SSet.{u}) ⟶ P := Subcomplex.lift (curry H_right.h) hH_right_mem
  have heP_src : eP_map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y_pt := by
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Subcomplex.lift_ι (curry H_right.h) hH_right_mem) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    exact h.trans ((HigherToposTheory.PresheafToposCotensors.curry_app_vertex _ _).trans
      (congrArg (functionSpaceVertexEquiv _ C) H_right.h₀))
  have heP_tgt : eP_map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = r_pt := by
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Subcomplex.lift_ι (curry H_right.h) hH_right_mem) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1)
    exact h.trans (((HigherToposTheory.PresheafToposCotensors.curry_app_vertex _ _).trans
      (congrArg (functionSpaceVertexEquiv _ C) H_right.h₁)).trans hr_pt.symm)
  let k_P_edge : Edge y_pt r_pt :=
    Edge.mk (SSet.yonedaEquiv eP_map)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
        exact heP_src)
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
        exact heP_tgt)
  let k_P : mk y_pt ⟶ mk r_pt := homMk k_P_edge
  have hT_ypt_v : T.app (op ⦋0⦌) y_pt = y := rfl
  have hT_rpt_v : T.app (op ⦋0⦌) r_pt = σ.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C).app (op ⦋0⦌) r_pt.val = _
    rw [hr_pt, evalAtVertex_app_functionSpaceVertexEquiv]; rfl
  have hT_ypt : (mapHomotopyCategory T).obj (mk y_pt) = mk y := congrArg mk hT_ypt_v
  have hT_rpt : (mapHomotopyCategory T).obj (mk r_pt) =
      mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := congrArg mk hT_rpt_v
  have hT_fx : (mapHomotopyCategory T).obj (mk (f.app (op ⦋0⦌) x)) =
      mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) := congrArg mk h11.symm
  have hTk_P' : (mapHomotopyCategory T).map k_P = eqToHom hT_ypt ≫ k ≫ eqToHom hT_rpt.symm := by
    have hT_edge : (k_P_edge.map T).edge = (SliceClassification.homEdge H (squareShapeVertex 1 1)).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv eP_map) ≫ T = _
      rw [Equiv.symm_apply_apply]
      change (eP_map ≫ (pointedObjects C).ι) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = _
      rw [Subcomplex.lift_ι, comp_evalAtVertex, uncurry_curry]
      exact (SliceClassification.homEdge_yoneda H (squareShapeVertex 1 1)).symm
    dsimp only [k, k_P]
    rw [SSet.mapHomotopyCategory_map_homMk, natTransComponent_natTransHom]
    exact eqToHom_homMk_eqToHom_local (k_P_edge.map T) (SliceClassification.homEdge H (squareShapeVertex 1 1))
      hT_edge hT_ypt hT_rpt
  have her' : (mapHomotopyCategory T).map er.hom = eqToHom (hT_rpt.trans hT_fx.symm) := her
  -- Obtain binary cofan colimit in `hC` for `τ`.
  let mkSqEdge : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) {u v : C _⦋0⦌},
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = u →
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v → Edge u v := fun f {u v} hu hv =>
    Edge.mk (SSet.yonedaEquiv f)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
        SSet.const_comp, SSet.yonedaEquiv_const]; exact hu)
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
        SSet.const_comp, SSet.yonedaEquiv_const]; exact hv)
  let e00_01 : Edge (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)) (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) :=
    mkSqEdge (squareLeftEdge τ) rfl rfl
  let e00_10 : Edge (τ.app (op ⦋0⦌) (squareShapeVertex 0 0)) (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) :=
    mkSqEdge (squareTopEdge τ) rfl rfl
  let ea : Edge (τ.app (op ⦋0⦌) (squareShapeVertex 0 1)) y :=
    mkSqEdge (squareBottomEdge τ) rfl rfl
  let eb : Edge (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) y :=
    mkSqEdge (squareRightEdge τ) rfl rfl
  have hside_τ : IsSquareWithSides τ e00_10 e00_01 eb ea :=
    ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
      Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _⟩
  obtain ⟨hcofan⟩ := nonempty_isColimit_binaryCofan hτ_po hside_τ (hτ00.symm ▸ h00)
  let hh : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := H.h
  have hH0 : SSet.ι₀ ≫ hh = τ := H.h₀
  have hH1 : SSet.ι₁ ≫ hh = σ := H.h₁
  -- Compatibility `homMk ea ≫ k = η_x` and `homMk eb ≫ k = b_σ`.
  have hea_k : homMk ea ≫ k =
      eqToHom (congrArg mk (hτ01.trans h01)) ≫ natTransComponent (natTransHom η) x ≫
        eqToHom (congrArg mk h11.symm) := by
    have hcomm := comp_eq_comp_of_homotopy hh (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
      (f := homMk ea)
      (f' := eqToHom (congrArg mk h01) ≫ natTransComponent (natTransHom η) x ≫
        eqToHom (congrArg mk h11.symm))
      (φ := eqToHom (congrArg mk hτ01)) (ψ := k)
      (by
        refine ⟨ea, ?_, rfl⟩
        rw [hH0]; exact Equiv.symm_apply_apply _ _)
      (by
        rw [hH1]; exact hbot)
      (by
        have h1 := hH01
        rw [natTransComponent_natTransHom] at h1
        exact ⟨SliceClassification.homEdge H (squareShapeVertex 0 1),
          SliceClassification.homEdge_yoneda H _, h1⟩)
      (by
        exact ⟨SliceClassification.homEdge H (squareShapeVertex 1 1),
          SliceClassification.homEdge_yoneda H _, (natTransComponent_natTransHom H _).symm⟩)
    simpa [Category.assoc] using hcomm
  let eb_σ : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
    mkSqEdge (squareRightEdge σ) rfl rfl
  have heb_k : homMk eb ≫ k = eqToHom (congrArg mk hτ10) ≫ homMk eb_σ := by
    exact comp_eq_comp_of_homotopy hh rightIncl
      (f := homMk eb) (f' := homMk eb_σ)
      (φ := eqToHom (congrArg mk hτ10)) (ψ := k)
      (⟨eb, by rw [hH0]; exact Equiv.symm_apply_apply _ _, rfl⟩)
      (⟨eb_σ, by rw [hH1]; exact Equiv.symm_apply_apply _ _, rfl⟩)
      (⟨SliceClassification.homEdge H (squareShapeVertex 1 0),
        SliceClassification.homEdge_yoneda H _, by rw [← natTransComponent_natTransHom, hH10]⟩)
      (⟨SliceClassification.homEdge H (squareShapeVertex 1 1),
        SliceClassification.homEdge_yoneda H _, (natTransComponent_natTransHom H _).symm⟩)
  -- Use `adj : mapHomotopyCategory f ⊣ mapHomotopyCategory T` to build the inverse `m_P : f(x) ⟶ y_pt`.
  obtain ⟨adj, hadj_unit, -⟩ := exists_adjunction_natTransComponent hη
  let a' : mk x ⟶ (mapHomotopyCategory T).obj (mk y_pt) :=
    eqToHom (congrArg mk (hτ01.trans h01).symm) ≫ homMk ea ≫ eqToHom hT_ypt.symm
  have hf_obj : (mapHomotopyCategory f).obj (mk x) = mk (f.app (op ⦋0⦌) x) := rfl
  let m_P₀ : (mapHomotopyCategory f).obj (mk x) ⟶ mk y_pt :=
    (adj.homEquiv (mk x) (mk y_pt)).symm a'
  let m_P : mk (f.app (op ⦋0⦌) x) ⟶ mk y_pt := m_P₀
  have hm_adj : natTransComponent (natTransHom η) x ≫ (mapHomotopyCategory T).map m_P = a' := by
    have h1 := (adj.homEquiv (mk x) (mk y_pt)).apply_symm_apply a'
    have h2 := adj.homEquiv_unit (X := mk x) (Y := mk y_pt) (f := m_P₀)
    rw [hadj_unit x] at h2
    exact h2.symm.trans h1
  -- Show `m_P ≫ k_P ≫ er.hom = 𝟙 (f x)` using the adjunction bijection.
  have hmk_P : m_P ≫ k_P ≫ er.hom = 𝟙 (mk (f.app (op ⦋0⦌) x)) := by
    let g₁ : (mapHomotopyCategory f).obj (mk x) ⟶ (mapHomotopyCategory f).obj (mk x) :=
      m_P₀ ≫ k_P ≫ er.hom ≫ eqToHom hf_obj.symm
    let g₂ : (mapHomotopyCategory f).obj (mk x) ⟶ (mapHomotopyCategory f).obj (mk x) :=
      𝟙 ((mapHomotopyCategory f).obj (mk x))
    have hg : g₁ = g₂ := by
      apply (adj.homEquiv (mk x) ((mapHomotopyCategory f).obj (mk x))).injective
      have hL := adj.homEquiv_unit (X := mk x) (Y := (mapHomotopyCategory f).obj (mk x)) (f := g₁)
      have hR := adj.homEquiv_unit (X := mk x) (Y := (mapHomotopyCategory f).obj (mk x)) (f := g₂)
      rw [hL, hR]
      dsimp only [g₁, g₂]
      have hR1 : adj.unit.app (mk x) ≫
          (mapHomotopyCategory (pointedObjectsTarget C)).map (𝟙 ((mapHomotopyCategory f).obj (mk x))) =
          adj.unit.app (mk x) := by
        rw [CategoryTheory.Functor.map_id]; exact Category.comp_id _
      have h1 : adj.unit.app (mk x) ≫ (mapHomotopyCategory (pointedObjectsTarget C)).map m_P₀ = a' := by
        have h := (adj.homEquiv (mk x) (mk y_pt)).apply_symm_apply a'
        rw [adj.homEquiv_unit] at h
        exact h
      rw [hR1, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        ← Category.assoc (adj.unit.app (mk x)), h1, hTk_P', her', eqToHom_map]
      dsimp only [a']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (homMk ea), hea_k, hadj_unit x]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [eqToHom_trans]
      have hrr : ∀ {A : HomotopyCategory C} (h : A = A) (u : mk x ⟶ A), u ≫ eqToHom h = u := by
        intro _ _ _; simp
      exact hrr rfl (natTransComponent (natTransHom η) x)
    have h1 : g₁ = m_P ≫ k_P ≫ er.hom := by
      change m_P ≫ k_P ≫ er.hom ≫ 𝟙 _ = _
      rw [Category.comp_id]
    exact h1.symm.trans hg
  -- Hence `T(er.hom ≫ m_P)` is a two-sided inverse to `k`!
  let k_inv : mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ⟶ mk y :=
    eqToHom hT_fx.symm ≫ (mapHomotopyCategory T).map m_P ≫ eqToHom hT_ypt
  have hleft : k_inv ≫ k = 𝟙 _ := by
    have h1 := congrArg (mapHomotopyCategory T).map hmk_P
    rw [Functor.map_comp, Functor.map_comp, CategoryTheory.Functor.map_id, hTk_P', her'] at h1
    have h2 := congrArg (eqToHom hT_fx.symm ≫ · ≫ eqToHom hT_fx) h1
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp] at h2
    dsimp only [k_inv]
    simp only [Category.assoc]
    exact h2
  have hright : k ≫ k_inv = 𝟙 (mk y) := by
    refine BinaryCofan.IsColimit.hom_ext hcofan ?_ ?_
    · -- Check `homMk eb ≫ k ≫ k_inv = homMk eb` via naturality of `er.hom ≫ m_P` in `P`.
      change homMk eb ≫ k ≫ k_inv = homMk eb ≫ 𝟙 (mk y)
      rw [Category.comp_id, ← Category.assoc, heb_k, Category.assoc]
      obtain ⟨em₀, hem₀⟩ := exists_edge_of_homotopyCategory_hom (er.hom ≫ m_P)
      let em : Edge r_pt y_pt := Edge.mk em₀.edge em₀.src_eq em₀.tgt_eq
      have hem : homMk em = er.hom ≫ m_P := hem₀
      have hm_nat : homMk eb_σ ≫ k_inv = eqToHom (congrArg mk hτ10.symm) ≫ homMk eb := by
        let sq_m : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := uncurry (SSet.yonedaEquiv.symm (em.map (pointedObjects C).ι).edge)
        have htop_sq : squareTopEdge sq_m = squareRightEdge σ := by
          dsimp only [sq_m, squareTopEdge]
          have h1 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
            (SSet.yonedaEquiv.symm (em.map (pointedObjects C).ι).edge) (stdSimplex.obj₀Equiv.symm 0)
          rw [HigherAlgebra.Quasicategories.edge_app_zero (em.map (pointedObjects C).ι)] at h1
          exact h1.symm.trans (by
            change (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm r_pt.val = squareRightEdge σ
            rw [hr_pt, Equiv.symm_apply_apply])
        have hbot_sq : squareBottomEdge sq_m = squareRightEdge τ := by
          dsimp only [sq_m, squareBottomEdge]
          have h1 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
            (SSet.yonedaEquiv.symm (em.map (pointedObjects C).ι).edge) (stdSimplex.obj₀Equiv.symm 1)
          rw [HigherAlgebra.Quasicategories.edge_app_one (em.map (pointedObjects C).ι)] at h1
          exact h1.symm.trans (by
            change (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm y_pt.val = squareRightEdge τ
            exact Equiv.symm_apply_apply _ _)
        have htop_m' : IsFinal C (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := hτ10.symm ▸ h10
        obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr htop_m').isTerminal_homotopyCategory
        have hleft_m : Represents (squareLeftEdge sq_m) (eqToHom (congrArg mk hτ10.symm)) := by
          have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              squareLeftEdge sq_m = SSet.const (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
            have ha : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                squareLeftEdge sq_m = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ squareTopEdge sq_m := by
              dsimp only [squareLeftEdge, squareTopEdge]
              rw [← Category.assoc, ← Category.assoc]
              refine congrArg (· ≫ sq_m) ?_
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [ha, htop_sq]
            dsimp only [squareRightEdge]
            rw [← Category.assoc]
            have hsq : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) =
                SSet.const (squareShapeVertex 1 0) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp [squareShapeVertex, SSet.comp_const]; rfl)
            rw [hsq, SSet.const_comp]
          have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              squareLeftEdge sq_m = SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) := by
            have hb : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                squareLeftEdge sq_m = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ squareBottomEdge sq_m := by
              dsimp only [squareLeftEdge, squareBottomEdge]
              rw [← Category.assoc, ← Category.assoc]
              refine congrArg (· ≫ sq_m) ?_
              apply CartesianMonoidalCategory.hom_ext <;> simp
            rw [hb, hbot_sq]
            dsimp only [squareRightEdge]
            rw [← Category.assoc]
            have hsq : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) =
                SSet.const (squareShapeVertex 1 0) := by
              apply CartesianMonoidalCategory.hom_ext <;> (simp [squareShapeVertex, SSet.comp_const]; rfl)
            rw [hsq, SSet.const_comp]
          let e_l : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 0))
              (τ.app (op ⦋0⦌) (squareShapeVertex 1 0)) :=
            Edge.mk (SSet.yonedaEquiv (squareLeftEdge sq_m))
              (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
                h0, SSet.yonedaEquiv_const])
              (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
                h1, SSet.yonedaEquiv_const])
          exact ⟨e_l, Equiv.symm_apply_apply _ _, t₂.hom_ext _ _⟩
        have hright_m : Represents (squareRightEdge sq_m) k_inv := by
          have hreq : squareRightEdge sq_m = SSet.yonedaEquiv.symm (em.map T).edge := by
            dsimp only [sq_m, squareRightEdge]
            rw [← comp_evalAtVertex, Edge.map_edge, SSet.yonedaEquiv_symm_comp, Edge.map_edge]
            rfl
          let e_r : Edge (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) y :=
            Edge.mk (em.map T).edge ((em.map T).src_eq.trans hT_rpt_v) ((em.map T).tgt_eq.trans hT_ypt_v)
          have hkm : homMk e_r = k_inv := by
            have h1 : (mapHomotopyCategory T).map (homMk em) =
                (mapHomotopyCategory T).map er.hom ≫ (mapHomotopyCategory T).map m_P := by
              rw [hem, Functor.map_comp]
            rw [her'] at h1
            have h2 := congrArg (eqToHom hT_rpt.symm ≫ · ≫ eqToHom hT_ypt) h1
            simp only [Category.assoc, eqToHom_trans_assoc] at h2
            have h3 : homMk e_r = eqToHom hT_rpt.symm ≫ homMk (em.map T) ≫ eqToHom hT_ypt :=
              eqToHom_homMk_eqToHom_local e_r (em.map T) rfl hT_rpt.symm hT_ypt.symm
            rw [SSet.mapHomotopyCategory_map_homMk] at h2
            exact h3.trans h2
          exact ⟨e_r, hreq.symm, hkm⟩
        exact Represents.comp_eq_comp (A := sq_m)
          ⟨eb_σ, (Equiv.symm_apply_apply _ _).trans htop_sq.symm, rfl⟩
          hright_m hleft_m
          ⟨eb, (Equiv.symm_apply_apply _ _).trans hbot_sq.symm, rfl⟩
      rw [hm_nat]
      simp
    · change homMk ea ≫ k ≫ k_inv = homMk ea ≫ 𝟙 (mk y)
      dsimp only [k_inv]
      rw [Category.comp_id, ← Category.assoc, hea_k]
      simp only [Category.assoc]
      have hηm : natTransComponent (natTransHom η) x ≫
          eqToHom (congrArg mk h11.symm) ≫ eqToHom hT_fx.symm ≫
          (mapHomotopyCategory T).map m_P ≫ eqToHom hT_ypt = a' ≫ eqToHom hT_ypt := by
        have h1 : (eqToHom (congrArg mk h11.symm) ≫ eqToHom hT_fx.symm) ≫ (mapHomotopyCategory T).map m_P =
            (mapHomotopyCategory T).map m_P := by
          rw [eqToHom_trans]
          exact Category.id_comp _
        have h2 : eqToHom (congrArg mk h11.symm) ≫ eqToHom hT_fx.symm ≫
            (mapHomotopyCategory T).map m_P ≫ eqToHom hT_ypt =
            ((eqToHom (congrArg mk h11.symm) ≫ eqToHom hT_fx.symm) ≫
              (mapHomotopyCategory T).map m_P) ≫ eqToHom hT_ypt := by
          simp only [Category.assoc]
        have h3 : eqToHom (congrArg mk h11.symm) ≫ eqToHom hT_fx.symm ≫
            (mapHomotopyCategory T).map m_P ≫ eqToHom hT_ypt =
            (mapHomotopyCategory T).map m_P ≫ eqToHom hT_ypt :=
          h2.trans (congrArg (· ≫ eqToHom hT_ypt) h1)
        exact (congrArg (natTransComponent (natTransHom η) x ≫ ·) h3).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom hT_ypt) hm_adj))
      rw [hηm]
      dsimp only [a']
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
  exact ⟨k_inv, hright, hleft⟩

/-- For a left adjoint `f ⊣ T` to forgetting the basepoint on a quasicategory `C` with finite
colimits, any square in `C` with initial vertex at `00`, `x` at `01`, right edge isomorphic in
`pointedObjects C` to `f(x)` over `𝟙 (T (f x))`, and bottom edge representing `η_f(x)` is a
pushout square. -/
theorem isPushoutSquare_freePointing_unit_square {C : SSet.{u}} [C.Quasicategory]
    (hfin : AdmitsFiniteColimits C)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    {η : AdjunctionUnitTransformation f (pointedObjectsTarget C)} (hη : η.IsUnit)
    (x : C _⦋0⦌) (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h00 : IsInitial C (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)))
    (h01 : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) = x)
    (h10 : IsFinal C (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h11 : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = (f ≫ pointedObjectsTarget C).app (op ⦋0⦌) x)
    (hr_iso : ∃ e : HomotopyCategory.mk (⟨functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (squareRightEdge σ),
        (PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff _).mpr (by
          change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
            (functionSpaceVertexEquiv _ C (squareRightEdge σ)))
          rw [evalAtVertex_app_functionSpaceVertexEquiv]
          exact h10)⟩ : (pointedObjects C : SSet.{u}) _⦋0⦌) ≅
        HomotopyCategory.mk (f.app (op ⦋0⦌) x),
      (mapHomotopyCategory (pointedObjectsTarget C)).map e.hom =
        eqToHom (by
          change HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) = _
          exact congrArg HomotopyCategory.mk h11))
    (hbot : Represents (squareBottomEdge σ)
      (eqToHom (congrArg HomotopyCategory.mk h01) ≫ natTransComponent (natTransHom η) x ≫
        eqToHom (congrArg HomotopyCategory.mk h11.symm))) :
    IsPushoutSquare σ := by
  -- Construct a pushout square `τ` on the same span as `σ`.
  let spanσ : (Λ[2, 0] : SSet.{u}) ⟶ C :=
    simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ σ
  obtain ⟨cτ, hcτ_base, hcτ_colim⟩ :=
    ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).mp hfin).2 spanσ
  let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := horn20RightConeIsoSquare.inv ≫ cτ
  have hτ_po : IsPushoutSquare τ := by
    unfold IsPushoutSquare
    rwa [Iso.hom_inv_id_assoc]
  have hτ_span : simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom ≫ τ =
      spanσ := by
    dsimp only [τ]
    rw [Iso.hom_inv_id_assoc]
    exact hcτ_base
  -- Extend the constant homotopy on the span from `τ` to `σ` using left Kan extension.
  obtain ⟨H, hH_span_const⟩ := exists_homotopy_of_isPushoutSquare_span hτ_po hτ_span
  -- Compute vertices of `τ` on the span: they match `σ` strictly.
  have hτ_span_v (w : (Λ[2, 0] : SSet.{u}) _⦋0⦌) :
      τ.app (op ⦋0⦌) ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
        horn20RightConeIsoSquare.hom).app (op ⦋0⦌) w) =
      σ.app (op ⦋0⦌) ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
        horn20RightConeIsoSquare.hom).app (op ⦋0⦌) w) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hτ_span (op ⦋0⦌)) w
  have hv00 : (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
      (op ⦋0⦌) (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      squareShapeVertex 0 0 := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      HigherToposTheory.LocalMorphismClasses.horn20_base_edges.{u}.1]
    rfl
  have hv10 : (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
      (op ⦋0⦌) (SSet.horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      squareShapeVertex 1 0 := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      HigherToposTheory.LocalMorphismClasses.horn20_base_edges.{u}.1]
    rfl
  have hv01 : (simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫ horn20RightConeIsoSquare.hom).app
      (op ⦋0⦌) (SSet.horn₂₀.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      squareShapeVertex 0 1 := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      HigherToposTheory.LocalMorphismClasses.horn20_base_edges.{u}.2]
    rfl
  have hτ00 : τ.app (op ⦋0⦌) (squareShapeVertex 0 0) = σ.app (op ⦋0⦌) (squareShapeVertex 0 0) :=
    hv00 ▸ hτ_span_v _
  have hτ10 : τ.app (op ⦋0⦌) (squareShapeVertex 1 0) = σ.app (op ⦋0⦌) (squareShapeVertex 1 0) :=
    hv10 ▸ hτ_span_v _
  have hτ01 : τ.app (op ⦋0⦌) (squareShapeVertex 0 1) = σ.app (op ⦋0⦌) (squareShapeVertex 0 1) :=
    hv01 ▸ hτ_span_v _
  have hH_const_v (i j : Fin 2)
      (hconst : lift (SSet.const (squareShapeVertex i j)) (𝟙 Δ[1]) ≫ H.h =
        SSet.const (τ.app (op ⦋0⦌) (squareShapeVertex i j)))
      (heq : τ.app (op ⦋0⦌) (squareShapeVertex i j) = σ.app (op ⦋0⦌) (squareShapeVertex i j)) :
      natTransComponent (natTransHom H) (squareShapeVertex i j) = eqToHom (congrArg mk heq) := by
    rw [natTransComponent_natTransHom]
    have hrep : Represents (lift (SSet.const (squareShapeVertex i j)) (𝟙 Δ[1]) ≫ H.h)
        (eqToHom (congrArg mk heq)) := by
      rw [hconst]
      have haux : ∀ {a b : C _⦋0⦌} (h : a = b), Represents (SSet.const a) (eqToHom (congrArg mk h)) := by
        rintro a _ rfl; exact represents_const a
      exact haux heq
    exact (hrep.unique ⟨SliceClassification.homEdge H _,
      SliceClassification.homEdge_yoneda H _, rfl⟩).symm
  have hH00 : natTransComponent (natTransHom H) (squareShapeVertex 0 0) =
      eqToHom (congrArg mk hτ00) := hH_const_v 0 0 (hv00 ▸ hH_span_const _) hτ00
  have hH10 : natTransComponent (natTransHom H) (squareShapeVertex 1 0) =
      eqToHom (congrArg mk hτ10) := hH_const_v 1 0 (hv10 ▸ hH_span_const _) hτ10
  have hH01 : natTransComponent (natTransHom H) (squareShapeVertex 0 1) =
      eqToHom (congrArg mk hτ01) := hH_const_v 0 1 (hv01 ▸ hH_span_const _) hτ01
  have hk_iso : IsIso (natTransComponent (natTransHom H) (squareShapeVertex 1 1)) :=
    isIso_natTransComponent_freePointing_unit_square hη x σ τ h00 h01 h10 h11 _ rfl hr_iso hbot
      hτ_po H hτ00 hτ10 hτ01 hH10 hH01
  -- All 4 vertex components of `H` are isomorphisms, so `IsIso (natTransHom H)`.
  have hH_iso : IsIso (natTransHom H) := by
    rw [isIso_iff_isIso_natTransComponent]
    intro v
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
    have hv : v = squareShapeVertex i j := Prod.ext hi.symm hj.symm
    rw [hv]
    fin_cases i <;> fin_cases j
    · change IsIso (natTransComponent (natTransHom H) (squareShapeVertex 0 0))
      rw [hH00]; infer_instance
    · change IsIso (natTransComponent (natTransHom H) (squareShapeVertex 0 1))
      rw [hH01]; infer_instance
    · change IsIso (natTransComponent (natTransHom H) (squareShapeVertex 1 0))
      rw [hH10]; infer_instance
    · exact hk_iso
  exact (isPushoutSquare_iff_of_areHomotopic
    ((areHomotopic_iff_nonempty_iso _ _).mpr ⟨asIso (natTransHom H)⟩)).mp hτ_po

/-- Given an arrow `g : Δ[1] ⟶ C` with initial source and any arrow `h : Δ[1] ⟶ C`, every edge
`e_tgt` from `g(1)` to `h(1)` extends to an edge `g ⟶ h` in `(ihom Δ[1]).obj C` whose target
projection is strictly `e_tgt`. -/
theorem exists_arrow_edge_of_isInitial {C : SSet.{u}} [C.Quasicategory]
    {g h : (Δ[1] : SSet.{u}) ⟶ C}
    (hg : IsInitial C (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (e_tgt : Edge (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      (h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    ∃ e : Edge (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C g)
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C h),
      (e.map (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C)).edge = e_tgt.edge := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hKan : IsPointwiseLeftKan targetVertex g := (isPointwiseLeftKan_targetVertex_iff g).mpr hg
  let i := (fullSubcategory (Δ[1] : SSet.{u}) targetVertex).ι
  let hpt : (Δ[0] : SSet.{u}) ≅ (fullSubcategory (Δ[1] : SSet.{u}) targetVertex : SSet.{u}) :=
    asIso (Subcomplex.toRange (stdSimplex.δ (0 : Fin 2))) ≪≫ Subcomplex.eqToIso (by
      apply le_antisymm
      · apply range_le_fullSubcategory_of_vertices
        intro x
        apply stdSimplex.obj₀Equiv.injective
        obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
        fin_cases k; rfl
      · rintro ⟨n⟩ x hx
        rw [mem_fullSubcategory_obj] at hx
        have hv (j : Fin (n.len + 1)) : stdSimplex.asOrderHom x j = 1 :=
          congrArg stdSimplex.obj₀Equiv (hx (SimplexCategory.const ⦋0⦌ n j))
        exact ⟨(stdSimplex.isTerminalObj₀.from Δ[1]).app _ x,
          stdSimplex.ext _ _ fun j => (hv j).symm⟩)
  have hpt_ι : hpt.hom ≫ i = stdSimplex.δ (0 : Fin 2) := rfl
  let ev₁ := evalAtVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) C
  have hev₁ : ev₁ = (pre i).app C ≫ (pre hpt.hom).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C := by
    rw [pre_app_comp_evalAtVertex, pre_app_comp_evalAtVertex]
    refine congrArg (evalAtVertex · C) ?_
    change stdSimplex.obj₀Equiv.symm (1 : Fin 2) = (hpt.hom ≫ i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    rw [hpt_ι]; rfl
  have : IsIso ((pre hpt.hom).app C) := inferInstanceAs (IsIso ((internalHom.map hpt.hom.op).app C))
  have : IsIso (evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) C) :=
    PresheafProductTopoi.isIso_evalAtVertex_of_hom_ext _
      (fun a b => stdSimplex.isTerminalObj₀.hom_ext a b)
  have hbij : Function.Bijective ((mapHomotopyCategory ev₁).map
      (X := mk (functionSpaceVertexEquiv _ C g))
      (Y := mk (functionSpaceVertexEquiv _ C h))) := by
    rw [hev₁]
    have h1 := CompactGlobalSectionsMate.bijective_mapHomotopyCategory_pre_of_isPointwiseLeftKan
      targetVertex g h hKan
    have h2 : (mapHomotopyCategory ((pre hpt.hom).app C ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C)).IsEquivalence :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _)).isEquivalence_mapHomotopyCategory
    have hcomp : mapHomotopyCategory ((pre i).app C ≫ (pre hpt.hom).app C ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C) =
        mapHomotopyCategory ((pre i).app C) ⋙
          mapHomotopyCategory ((pre hpt.hom).app C ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C) :=
      congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)
    rw [hcomp]
    exact ((Functor.FullyFaithful.ofFullyFaithful
      (mapHomotopyCategory ((pre hpt.hom).app C ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C))).homEquiv.bijective).comp h1
  let d : Edge (ev₁.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C g))
      (ev₁.app (op ⦋0⦌) (functionSpaceVertexEquiv _ C h)) :=
    Edge.mk e_tgt.edge
      (e_tgt.src_eq.trans (evalAtVertex_app_functionSpaceVertexEquiv g _).symm)
      (e_tgt.tgt_eq.trans (evalAtVertex_app_functionSpaceVertexEquiv h _).symm)
  obtain ⟨φ, hφ⟩ := hbij.2 (homMk d)
  obtain ⟨e0, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  have : InnerFibration ev₁ := by
    have htr : ev₁ = (pre (SSet.stdSimplex.δ (0 : Fin 2))).app C ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C := by
      rw [pre_app_comp_evalAtVertex]; rfl
    rw [htr]
    have h1 : InnerFibration ((pre (SSet.stdSimplex.δ (0 : Fin 2))).app C) :=
      ((SSet.quasicategoryIsofibrations_iff _).1
        (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono _ C)).1
    have h2 : InnerFibration (evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) C) :=
      ⟨SSet.innerFibrations.of_isIso _⟩
    rw [SSet.innerFibration_iff] at h1 h2 ⊢
    exact MorphismProperty.comp_mem _ _ _ h1 h2
  obtain ⟨e', he', -⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration ev₁ e0 d hφ
  exact ⟨e', congrArg Edge.edge he'⟩

/-- Naturality square of the free-pointing unit `η` along a pointed arrow `a_p : t_p → c_p` is
a pushout square in `C`. -/
private theorem isPushoutSquare_freePointing_unit_naturality {C : SSet.{u}} [C.Quasicategory]
    (hfin : AdmitsFiniteColimits C)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    {η : AdjunctionUnitTransformation f (pointedObjectsTarget C)} (hη : η.IsUnit)
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    IsPushoutSquare (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val) ▷ Δ[1] ≫ η.h) := by
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  let T : P ⟶ C := pointedObjectsTarget C
  have : P.Quasicategory := inferInstance
  let a_p : (Δ[1] : SSet.{u}) ⟶ C := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val
  let t_p : C _⦋0⦌ := a_p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let c_p : C _⦋0⦌ := a_p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have ht_p_fin : IsFinal C t_p := by
    have h := PointedGroupEMDefinition.pointedObjects_source_isFinal p
    change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) p.val) at h
    have heq : (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) p.val = t_p := by
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C) p.val,
        evalAtVertex_app_functionSpaceVertexEquiv]
    exact heq ▸ h
  let B_p : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := a_p ▷ Δ[1] ≫ η.h
  show IsPushoutSquare B_p
  obtain ⟨⟨o, ho⟩, -⟩ := (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C).mp hfin
  obtain ⟨e_ot, he_ot0, he_ot1⟩ := ho.exists_hom t_p
  let g_t : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm e_ot
  have hg_t0 : g_t.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = o := by
    have h := HigherAlgebra.Quasicategories.edge_app_zero (Edge.mk e_ot he_ot0 he_ot1)
    exact h
  have hg_t1 : g_t.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t_p := by
    have h := HigherAlgebra.Quasicategories.edge_app_one (Edge.mk e_ot he_ot0 he_ot1)
    exact h
  let e_ηt : Edge (g_t.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
      (((functionSpaceVertexEquiv _ C).symm (f.app (op ⦋0⦌) t_p).val).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (SSet.yonedaEquiv (squareLeftEdge B_p))
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const, hg_t1]
        have h0 : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
            squareLeftEdge B_p = SSet.const (X := (Δ[0] : SSet.{u})) t_p := by
          dsimp only [B_p, squareLeftEdge]
          have h1 : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
              lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫
              a_p ▷ Δ[1] = SSet.const (X := (Δ[0] : SSet.{u})) t_p ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀, SSet.const_comp]; rfl
            · simp [SSet.ι₀]
          rw [← Category.assoc, ← Category.assoc, Category.assoc (SSet.const _), h1,
            Category.assoc, η.h₀, Category.comp_id]
        have h0' := congrArg SSet.yonedaEquiv h0
        rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h0')
      (by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
        have h1 : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
            squareLeftEdge B_p = SSet.const (X := (Δ[0] : SSet.{u})) ((f ≫ T).app (op ⦋0⦌) t_p) := by
          dsimp only [B_p, squareLeftEdge]
          have h2 : SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
              lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) ≫
              a_p ▷ Δ[1] = SSet.const (X := (Δ[0] : SSet.{u})) t_p ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁, SSet.const_comp]; rfl
            · simp [SSet.ι₁]
          rw [← Category.assoc, ← Category.assoc, Category.assoc (SSet.const _), h2,
            Category.assoc, η.h₁, SSet.const_comp]
        have h1' := congrArg SSet.yonedaEquiv h1
        rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h1'
        have hft : ((f ≫ T).app (op ⦋0⦌) t_p) =
            ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) t_p).val).app
              (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
          rw [← evalAtVertex_app_functionSpaceVertexEquiv
            ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) t_p).val)
            (stdSimplex.obj₀Equiv.symm 1), Equiv.apply_symm_apply]; rfl
        exact h1'.trans hft)
  obtain ⟨e_t, he_t⟩ := exists_arrow_edge_of_isInitial (hg_t0.symm ▸ ho) e_ηt
  let σ_t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := uncurry (SSet.yonedaEquiv.symm e_t.edge)
  have hσ_t_right : squareRightEdge σ_t = squareLeftEdge B_p := by
    dsimp only [σ_t, squareRightEdge]
    rw [← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, he_t]
    exact Equiv.symm_apply_apply _ _
  have hσ_t_po : IsPushoutSquare σ_t := by
    rw [← isPushoutSquare_braiding_iff]
    refine isPushoutSquare_freePointing_unit_square hfin hη t_p ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_t)
      ?_ ?_ ?_ ?_ ?_ ?_
    · have h0 : ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_t).app (op ⦋0⦌) (squareShapeVertex 0 0) = o := by
        have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
          (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 0)
        rw [HigherAlgebra.Quasicategories.edge_app_zero e_t, Equiv.symm_apply_apply] at this
        have h1 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
          k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) this
        exact h1.symm.trans hg_t0
      exact h0.symm ▸ ho
    · have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 0)
      rw [HigherAlgebra.Quasicategories.edge_app_zero e_t, Equiv.symm_apply_apply] at this
      have h1 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) this
      exact h1.symm.trans hg_t1
    · have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 1)
      rw [HigherAlgebra.Quasicategories.edge_app_one e_t, Equiv.symm_apply_apply] at this
      have h1 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) this
      have hfin_f : IsFinal C (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
          (f.app (op ⦋0⦌) t_p).val).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        have h := PointedGroupEMDefinition.pointedObjects_source_isFinal (f.app (op ⦋0⦌) t_p)
        change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
          (f.app (op ⦋0⦌) t_p).val) at h
        rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C)
          (f.app (op ⦋0⦌) t_p).val, evalAtVertex_app_functionSpaceVertexEquiv] at h
      exact h1.symm ▸ hfin_f
    · have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 1)
      rw [HigherAlgebra.Quasicategories.edge_app_one e_t, Equiv.symm_apply_apply] at this
      have h1 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) this
      have hlhs : ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) t_p).val).app
          (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (f ≫ pointedObjectsTarget C).app (op ⦋0⦌) t_p := by
        rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]; rfl
      exact h1.symm.trans hlhs
    · have hr_eq : squareRightEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_t) =
          squareBottomEdge σ_t := by
        dsimp only [squareRightEdge, squareBottomEdge]
        rw [← Category.assoc]
        congr 1
      have hr_val : functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C
          (squareRightEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_t)) = (f.app (op ⦋0⦌) t_p).val := by
        rw [hr_eq]
        have h1 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
          (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 1)
        rw [HigherAlgebra.Quasicategories.edge_app_one e_t, Equiv.symm_apply_apply] at h1
        exact (congrArg (functionSpaceVertexEquiv _ C) h1.symm).trans (Equiv.apply_symm_apply _ _)
      exact ⟨eqToIso (congrArg HomotopyCategory.mk (Subtype.ext hr_val)),
        eqToHom_map (mapHomotopyCategory (pointedObjectsTarget C))
          (congrArg HomotopyCategory.mk (Subtype.ext hr_val))⟩
    · change Represents (squareRightEdge σ_t) _
      rw [hσ_t_right]
      have hB_left : squareLeftEdge B_p =
          lift (SSet.const t_p) (𝟙 Δ[1]) ≫ η.h := by
        dsimp only [B_p, squareLeftEdge]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]; rfl
        · simp
      rw [hB_left]
      let e_B_left : Edge (((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_t).app (op ⦋0⦌) (squareShapeVertex 0 1))
          (((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_t).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
        Edge.mk (SliceClassification.homEdge η t_p).edge
          ((SliceClassification.homEdge η t_p).src_eq.trans (by
            have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
              (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 0)
            rw [HigherAlgebra.Quasicategories.edge_app_zero e_t, Equiv.symm_apply_apply] at this
            have h1 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
              k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) this
            exact (h1.symm.trans hg_t1).symm))
          ((SliceClassification.homEdge η t_p).tgt_eq.trans (by
            have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
              (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 1)
            rw [HigherAlgebra.Quasicategories.edge_app_one e_t, Equiv.symm_apply_apply] at this
            have h1 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
              k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) this
            have hlhs : ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) t_p).val).app
                (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (f ≫ pointedObjectsTarget C).app (op ⦋0⦌) t_p := by
              rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]; rfl
            exact (h1.symm.trans hlhs).symm))
      refine ⟨e_B_left, SliceClassification.homEdge_yoneda η t_p, ?_⟩
      rw [natTransComponent_natTransHom]
      exact eqToHom_homMk_eqToHom_local e_B_left (SliceClassification.homEdge η t_p) rfl _ (by
        have h := LocalEquivalences.functionSpaceVertexEquiv_symm_app
          (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 1)
        rw [HigherAlgebra.Quasicategories.edge_app_one e_t, Equiv.symm_apply_apply] at h
        have h1 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
          k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h
        have hlhs : ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm (f.app (op ⦋0⦌) t_p).val).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = (f ≫ pointedObjectsTarget C).app (op ⦋0⦌) t_p := by
          rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]; rfl
        exact congrArg mk (h1.symm.trans hlhs))
  obtain ⟨R₁, hR₁l, hR₁r⟩ := exists_rectangle σ_t B_p hσ_t_right
  have hR₁_outer : IsPushoutSquare (outerSquareInclusion ≫ R₁) := by
    rw [← isPushoutSquare_braiding_iff]
    -- The bottom edge of `outerSquareInclusion ≫ R₁` is isomorphic in `P` to `f(c_p)` over `𝟙`.
    have h00_R1 : ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁).app (op ⦋0⦌)
        (squareShapeVertex 0 0) = o := by
      have h1 : (outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 0 0) =
          (leftSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 0 0) := rfl
      rw [show ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁).app (op ⦋0⦌)
          (squareShapeVertex 0 0) = (outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 0 0) from rfl,
        h1, hR₁l]
      have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 0)
      rw [HigherAlgebra.Quasicategories.edge_app_zero e_t, Equiv.symm_apply_apply] at this
      have h2 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) this
      exact h2.symm.trans hg_t0
    have h01_R1 : ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁).app (op ⦋0⦌)
        (squareShapeVertex 0 1) = c_p := by
      have h1 : (outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 1 0) =
          (rightSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 1 0) := rfl
      change (outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 1 0) = c_p
      rw [h1, hR₁r]
      have h2 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 1 0) ≫ B_p =
          SSet.const (X := (Δ[0] : SSet.{u})) c_p := by
        dsimp only [B_p]
        have h3 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 1 0) ≫ a_p ▷ Δ[1] =
            SSet.const (X := (Δ[0] : SSet.{u})) c_p ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₀, SSet.const_comp]; rfl
          · simp [SSet.ι₀, SSet.const_comp]; rfl
        rw [← Category.assoc, h3, Category.assoc, η.h₀, Category.comp_id]
      have h2' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ C =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h2
      simpa [SSet.const_comp] using h2'
    have h10_R1 : IsFinal C (((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁).app (op ⦋0⦌)
        (squareShapeVertex 1 0)) := by
      have h1 : (outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 0 1) =
          (leftSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 0 1) := rfl
      change IsFinal C ((outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 0 1))
      rw [h1, hR₁l]
      have := LocalEquivalences.functionSpaceVertexEquiv_symm_app
        (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 1)
      rw [HigherAlgebra.Quasicategories.edge_app_one e_t, Equiv.symm_apply_apply] at this
      have h2 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ C =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) this
      have hfin_f : IsFinal C (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm
          (f.app (op ⦋0⦌) t_p).val).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
        have h := PointedGroupEMDefinition.pointedObjects_source_isFinal (f.app (op ⦋0⦌) t_p)
        change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
          (f.app (op ⦋0⦌) t_p).val) at h
        rwa [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C)
          (f.app (op ⦋0⦌) t_p).val, evalAtVertex_app_functionSpaceVertexEquiv] at h
      exact h2.symm ▸ hfin_f
    have h11_R1 : ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁).app (op ⦋0⦌)
        (squareShapeVertex 1 1) = (f ≫ T).app (op ⦋0⦌) c_p := by
      have h1 : (outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 1 1) =
          (rightSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 1 1) := rfl
      change (outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 1 1) = _
      rw [h1, hR₁r]
      have h2 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 1 1) ≫ B_p =
          SSet.const (X := (Δ[0] : SSet.{u})) ((f ≫ T).app (op ⦋0⦌) c_p) := by
        dsimp only [B_p]
        have h3 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 1 1) ≫ a_p ▷ Δ[1] =
            SSet.const (X := (Δ[0] : SSet.{u})) c_p ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁, SSet.const_comp]; rfl
          · simp [SSet.ι₁, SSet.const_comp]; rfl
        rw [← Category.assoc, h3, Category.assoc, η.h₁, SSet.const_comp]
      have h2' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ C =>
        k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h2
      simpa [SSet.const_comp] using h2'
    refine isPushoutSquare_freePointing_unit_square hfin hη c_p
      ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁)
      (h00_R1.symm ▸ ho) h01_R1 h10_R1 h11_R1 ?_ ?_
    · -- Construct the isomorphism in `P` from `squareBottomEdge (outerSquareInclusion ≫ R₁)` to `f(c_p)` over `𝟙`.
      let r_out : P _⦋0⦌ := ⟨functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C
        (squareBottomEdge (outerSquareInclusion ≫ R₁)),
        (PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff _).mpr (by
          change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
            (functionSpaceVertexEquiv _ C (squareBottomEdge (outerSquareInclusion ≫ R₁))))
          rw [evalAtVertex_app_functionSpaceVertexEquiv]
          exact h10_R1)⟩
      -- The triangle `Δ[2] ⟶ C` at the bottom of `R₁` (`j = 1`) has faces `d₂ = f(t_p)`, `d₀ = T(f(a_p))`, `d₁ = r_out`.
      let tri_R1 : (Δ[2] : SSet.{u}) ⟶ C :=
        lift (𝟙 Δ[2]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ R₁
      let m_tri : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
        HigherToposTheory.ordinalProductMap
          ⟨fun q : Fin 2 × Fin 2 => if q.1 = 0 then 0 else if q.2 = 0 then 1 else 2, by decide⟩
      have hm_tri_mem : Subcomplex.range (curry (m_tri ≫ tri_R1)) ≤ pointedObjects C := by
        rw [pointedObjects_eq_fullSubcategory]
        refine range_le_fullSubcategory_of_vertices _ _ fun v => ?_
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
        have hmem : (curry (m_tri ≫ tri_R1)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) ∈
            (pointedObjects C).obj (op ⦋0⦌) :=
          (PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff _).mpr (by
            change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌)
              ((curry (m_tri ≫ tri_R1)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
            rw [HigherToposTheory.PresheafToposCotensors.curry_app_vertex,
              evalAtVertex_app_functionSpaceVertexEquiv]
            fin_cases i <;> exact h10_R1)
        rw [pointedObjects_eq_fullSubcategory] at hmem
        exact (mem_fullSubcategory_obj_zero
          (fun x => stronglyFinal C
            ((mapHomotopyCategory (LeanFormalizations.Quasicategories.arrowEndpoint C 0)).obj x))
          _).mp hmem
      let e1_P : (Δ[1] : SSet.{u}) ⟶ P := Subcomplex.lift (curry (m_tri ≫ tri_R1)) hm_tri_mem
      have he1_src : e1_P.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = f.app (op ⦋0⦌) t_p := by
        apply Subtype.ext
        change (e1_P ≫ (pointedObjects C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Subcomplex.lift_ι (curry (m_tri ≫ tri_R1)) hm_tri_mem) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
        rw [h, HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        have hd2 : SSet.ι₀ ≫ m_tri ≫ tri_R1 = squareBottomEdge σ_t := by
          have hm : SSet.ι₀ ≫ m_tri = SSet.stdSimplex.δ (2 : Fin 3) :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          rw [← Category.assoc, hm, ← hR₁l]
          rfl
        change functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₀ ≫ m_tri ≫ tri_R1) = _
        rw [hd2]
        have h1 := LocalEquivalences.functionSpaceVertexEquiv_symm_app
          (SSet.yonedaEquiv.symm e_t.edge) (stdSimplex.obj₀Equiv.symm 1)
        rw [HigherAlgebra.Quasicategories.edge_app_one e_t, Equiv.symm_apply_apply] at h1
        exact (congrArg (functionSpaceVertexEquiv _ C) h1.symm).trans (Equiv.apply_symm_apply _ _)
      have he1_tgt : e1_P.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = r_out := by
        apply Subtype.ext
        change (e1_P ≫ (pointedObjects C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Subcomplex.lift_ι (curry (m_tri ≫ tri_R1)) hm_tri_mem) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 1)
        rw [h, HigherToposTheory.PresheafToposCotensors.curry_app_vertex]
        have hd1 : SSet.ι₁ ≫ m_tri ≫ tri_R1 = squareBottomEdge (outerSquareInclusion ≫ R₁) := by
          have hm : SSet.ι₁ ≫ m_tri = SSet.stdSimplex.δ (1 : Fin 3) :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          rw [← Category.assoc, hm]
          rfl
        change functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C (SSet.ι₁ ≫ m_tri ≫ tri_R1) = _
        rw [hd1]
      have he1_T : e1_P ≫ T = a_p ≫ f ≫ T := by
        change (e1_P ≫ (pointedObjects C).ι) ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = _
        rw [Subcomplex.lift_ι, comp_evalAtVertex, uncurry_curry]
        have hd0 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫ m_tri =
            SSet.stdSimplex.δ (0 : Fin 3) :=
          LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
            (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
        rw [← Category.assoc, hd0]
        have hbot : SSet.stdSimplex.δ (0 : Fin 3) ≫ tri_R1 = squareBottomEdge B_p := by
          rw [← hR₁r]; rfl
        rw [hbot]
        dsimp only [B_p, squareBottomEdge]
        have hfac : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
            a_p ▷ Δ[1] = a_p ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
        rw [← Category.assoc, hfac, Category.assoc, η.h₁]
      -- Since `T : P ⟶ C` is a left fibration, lift the horn `Λ[2, 0]` (`e1_P` and `a_p ≫ f`) over `a_p ≫ f ≫ T` + `id`!
      have hleft_fib : IsLeftFibration T := isLeftFibration_pointedObjectsTarget ⟨t_p, ht_p_fin⟩
      have hmatch_horn : SSet.stdSimplex.δ (1 : Fin 2) ≫ e1_P =
          SSet.stdSimplex.δ (1 : Fin 2) ≫ a_p ≫ f := by
        rw [SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, he1_src, ← Category.assoc,
          SSet.const_comp, SSet.const_comp]
      let horn_P : (Λ[2, 0] : SSet.{u}) ⟶ P :=
        SSet.horn₂₀.isPushout.desc e1_P (a_p ≫ f) hmatch_horn
      have hhorn_inl : SSet.horn₂₀.ι₀₁ ≫ horn_P = e1_P :=
        SSet.horn₂₀.isPushout.inl_desc _ _ _
      have hhorn_inr : SSet.horn₂₀.ι₀₂ ≫ horn_P = a_p ≫ f :=
        SSet.horn₂₀.isPushout.inr_desc _ _ _
      let base_C : (Δ[2] : SSet.{u}) ⟶ C :=
        SSet.stdSimplex.σ (1 : Fin 2) ≫ a_p ≫ f ≫ T
      have hsq_lf : CommSq horn_P (SSet.horn 2 (0 : Fin 3)).ι T base_C := by
        constructor
        apply SSet.horn₂₀.isPushout.hom_ext
        · rw [← Category.assoc, hhorn_inl, he1_T, ← Category.assoc, SSet.horn₂₀.ι₀₁,
            ← Category.assoc, SSet.horn.ι_ι]
          dsimp only [base_C]
          rw [← Category.assoc]
          have hδσ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          rw [hδσ, Category.id_comp, Category.assoc]
        · rw [← Category.assoc, hhorn_inr, Category.assoc, ← Category.assoc, SSet.horn₂₀.ι₀₂,
            ← Category.assoc, SSet.horn.ι_ι]
          dsimp only [base_C]
          rw [← Category.assoc]
          have hδσ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          rw [hδσ, Category.id_comp, Category.assoc]
      obtain ⟨tri_P, htri_l, htri_r⟩ :=
        ((hleft_fib 1 (0 : Fin 3) (by decide)).sq_hasLift hsq_lf).exists_lift
      -- The `δ 0` face of `tri_P` is an edge `r_out ⟶ f(c_p)` in `P` whose `T`-image is constant `𝟙 (T (f c_p))`!
      let e_iso_P : Edge r_out (f.app (op ⦋0⦌) c_p) :=
        Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ tri_P))
          (by
            rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
                SSet.stdSimplex.δ (0 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
                SSet.horn₂₀.ι₀₁ ≫ (SSet.horn 2 (0 : Fin 3)).ι from by
                  rw [SSet.horn₂₀.ι₀₁, SSet.horn.ι_ι]
                  exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                    (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl),
              Category.assoc, Category.assoc, htri_l, hhorn_inl,
              SSet.const_comp, SSet.yonedaEquiv_const, he1_tgt])
          (by
            rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
              ← Category.assoc, show SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
                SSet.stdSimplex.δ (0 : Fin 3) = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
                SSet.horn₂₀.ι₀₂ ≫ (SSet.horn 2 (0 : Fin 3)).ι from by
                  rw [SSet.horn₂₀.ι₀₂, SSet.horn.ι_ι]
                  exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                    (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl),
              Category.assoc, Category.assoc, htri_l, hhorn_inr,
              SSet.const_comp, SSet.yonedaEquiv_const]
            rfl)
      have he_iso_T : (mapHomotopyCategory T).map (homMk e_iso_P) =
          eqToHom (congrArg mk h11_R1) := by
        have hT_const : SSet.yonedaEquiv.symm (e_iso_P.map T).edge =
            SSet.const ((f ≫ T).app (op ⦋0⦌) c_p) := by
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
          change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ tri_P)) ≫ T = _
          rw [Equiv.symm_apply_apply, Category.assoc, htri_r]
          dsimp only [base_C]
          have h01 : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
              SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          rw [← Category.assoc, h01, SSet.const_comp]
          rfl
        have hrep : Represents (SSet.yonedaEquiv.symm (e_iso_P.map T).edge)
            (eqToHom (congrArg mk h11_R1)) := by
          rw [hT_const]
          exact represents_const_eqToHom h11_R1 rfl
        exact (hrep.unique ⟨e_iso_P.map T, rfl, (SSet.mapHomotopyCategory_map_homMk T e_iso_P).symm⟩).symm
      -- Every edge in `P` whose `T`-image is an isomorphism is an isomorphism (since `T` is a left fibration).
      have hiso_P : IsIso (homMk e_iso_P) := by
        apply isIso_homMk_of_isLeftFibration T hleft_fib
        have hmap_eq : homMk (e_iso_P.map T) = eqToHom (congrArg mk h11_R1) :=
          (SSet.mapHomotopyCategory_map_homMk T e_iso_P).symm.trans he_iso_T
        rw [hmap_eq]
        exact inferInstanceAs (IsIso (eqToHom (congrArg mk h11_R1)))
      exact ⟨@asIso _ _ _ _ (homMk e_iso_P) hiso_P, he_iso_T⟩
    · change Represents (squareRightEdge (outerSquareInclusion ≫ R₁)) _
      have hr : squareRightEdge (outerSquareInclusion ≫ R₁) = squareRightEdge B_p := by
        rw [← hR₁r]; rfl
      rw [hr]
      have hB_right : squareRightEdge B_p = lift (SSet.const c_p) (𝟙 Δ[1]) ≫ η.h := by
        dsimp only [B_p, squareRightEdge]
        rw [← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.const_comp]; rfl
        · simp
      rw [hB_right]
      let e_B_right : Edge (((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 0 1))
          (((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ outerSquareInclusion ≫ R₁).app (op ⦋0⦌) (squareShapeVertex 1 1)) :=
        Edge.mk (SliceClassification.homEdge η c_p).edge
          ((SliceClassification.homEdge η c_p).src_eq.trans h01_R1.symm)
          ((SliceClassification.homEdge η c_p).tgt_eq.trans h11_R1.symm)
      refine ⟨e_B_right, SliceClassification.homEdge_yoneda η c_p, ?_⟩
      rw [natTransComponent_natTransHom]
      exact eqToHom_homMk_eqToHom_local e_B_right (SliceClassification.homEdge η c_p) rfl
        (congrArg mk h01_R1) (congrArg mk h11_R1)
  exact hR₁r ▸ (isPushoutSquare_right_iff_outer_of_left R₁ (hR₁l.symm ▸ hσ_t_po)).mpr hR₁_outer

/-- For a pointed object `p` of `C`, any square `σ_P : Q ⟶ P` whose top edge is `f(p)`, bottom edge
is `0_P → p`, and right edge represents the counit `ε_f(p) : f(T(p)) ⟶ p` is a pushout square
in `P = pointedObjects C`. -/
private theorem isPushoutSquare_freePointing_counit_square {C : SSet.{u}} [C.Quasicategory]
    (hfin : AdmitsFiniteColimits C) (hC_final : ∃ t, IsFinal C t)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    {η : AdjunctionUnitTransformation f (pointedObjectsTarget C)} (hη : η.IsUnit)
    (p : (pointedObjects C : SSet.{u}) _⦋0⦌)
    (σ_P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjects C : SSet.{u}))
    (htop : squareTopEdge σ_P =
      (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val ≫ f)
    (h01 : IsZero (pointedObjects C : SSet.{u}) (σ_P.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (h11 : σ_P.app (op ⦋0⦌) (squareShapeVertex 1 1) = p)
    (hright : Represents (squareRightEdge σ_P)
      (eqToHom (by
        have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ =>
          g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) htop
        have h1 : (squareTopEdge σ_P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            σ_P.app (op ⦋0⦌) (squareShapeVertex 1 0) := rfl
        have h2 : (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val) ≫ f).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1) =
            f.app (op ⦋0⦌) ((pointedObjectsTarget C).app (op ⦋0⦌) p) := by
          change f.app (op ⦋0⦌) (((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
          rw [← evalAtVertex_app_functionSpaceVertexEquiv
            ((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val) (stdSimplex.obj₀Equiv.symm 1),
            Equiv.apply_symm_apply]
          rfl
        exact congrArg HomotopyCategory.mk (h1.symm.trans (h.trans h2))) ≫
        natTransComponent hη.counit p ≫ eqToHom (congrArg HomotopyCategory.mk h11.symm))) :
    IsPushoutSquare σ_P := by
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  let T : P ⟶ C := pointedObjectsTarget C
  have : P.Quasicategory := inferInstance
  rw [isPushoutSquare_iff_pointedObjectsTarget hC_final σ_P]
  let a_p : (Δ[1] : SSet.{u}) ⟶ C := (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val
  let t_p : C _⦋0⦌ := a_p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let c_p : C _⦋0⦌ := a_p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have ht_p_fin : IsFinal C t_p := by
    have h := PointedGroupEMDefinition.pointedObjects_source_isFinal p
    change IsFinal C ((evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) p.val) at h
    have heq : (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) p.val = t_p := by
      rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C) p.val,
        evalAtVertex_app_functionSpaceVertexEquiv]
    exact heq ▸ h
  have hc_p_eq : c_p = T.app (op ⦋0⦌) p := by
    dsimp only [c_p, a_p, T]
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    rfl
  let B_p : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := a_p ▷ Δ[1] ≫ η.h
  have hB_po : IsPushoutSquare B_p := isPushoutSquare_freePointing_unit_naturality hfin hη p
  -- Step 2: Paste `(β_ Δ[1] Δ[1]).hom ≫ B_p` and `(β_ Δ[1] Δ[1]).hom ≫ (σ_P ≫ T)`.
  have hmatch₂ : squareRightEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B_p) =
      squareLeftEdge ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_P ≫ T) := by
    change squareBottomEdge B_p = squareTopEdge (σ_P ≫ T)
    rw [show squareTopEdge (σ_P ≫ T) = squareTopEdge σ_P ≫ T from rfl, htop]
    dsimp only [B_p, squareBottomEdge]
    have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
        a_p ▷ Δ[1] = a_p ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [← Category.assoc, h1, Category.assoc, η.h₁]
    rfl
  obtain ⟨R₂, hR₂l, hR₂r⟩ := exists_rectangle ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ B_p)
    ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ σ_P ≫ T) hmatch₂
  have hR₂_outer : IsPushoutSquare (outerSquareInclusion ≫ R₂) := by
    -- Top edge of `outerSquareInclusion ≫ R₂` goes from `t_p` (final) to `T(σ_P(0,1))` (final!).
    have htop_eq : IsEquivalenceEdge (SSet.ι₀ ≫ outerSquareInclusion ≫ R₂) := by
      have h0 : (SSet.ι₀ ≫ outerSquareInclusion ≫ R₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t_p := by
        have h := congrArg (fun k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
          k.app (op ⦋0⦌) (squareShapeVertex 0 0)) hR₂l
        change (outerSquareInclusion ≫ R₂).app (op ⦋0⦌) (squareShapeVertex 0 0) = t_p
        have h' : (outerSquareInclusion ≫ R₂).app (op ⦋0⦌) (squareShapeVertex 0 0) =
            (leftSquareInclusion ≫ R₂).app (op ⦋0⦌) (squareShapeVertex 0 0) := rfl
        rw [h', h]
        have h2 : (SSet.const (squareShapeVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ B_p =
            SSet.const t_p := by
          dsimp only [B_p]
          have h3 : (SSet.const (squareShapeVertex 0 0) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫
              a_p ▷ Δ[1] = (SSet.const t_p : (Δ[0] : SSet.{u}) ⟶ C) ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀, SSet.const_comp]; rfl
            · simp [SSet.ι₀, SSet.const_comp]; rfl
          rw [← Category.assoc, h3, Category.assoc, η.h₀, Category.comp_id]
        have h2' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ C =>
          k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h2
        change B_p.app (op ⦋0⦌) (squareShapeVertex 0 0) = t_p
        simpa [SSet.const_comp] using h2'
      have h1 : IsFinal C ((SSet.ι₀ ≫ outerSquareInclusion ≫ R₂).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1)) := by
        have h := congrArg (fun k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
          k.app (op ⦋0⦌) (squareShapeVertex 1 0)) hR₂r
        change IsFinal C ((outerSquareInclusion ≫ R₂).app (op ⦋0⦌) (squareShapeVertex 1 0))
        have h' : (outerSquareInclusion ≫ R₂).app (op ⦋0⦌) (squareShapeVertex 1 0) =
            (rightSquareInclusion ≫ R₂).app (op ⦋0⦌) (squareShapeVertex 1 0) := rfl
        rw [h', h]
        exact (isFinal_pointedObjects_iff (σ_P.app (op ⦋0⦌) (squareShapeVertex 0 1))).mp h01.2
      have hsrc : C.δ 1 (SSet.yonedaEquiv (SSet.ι₀ ≫ outerSquareInclusion ≫ R₂)) = t_p := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
        exact h0
      have htgt : C.δ 0 (SSet.yonedaEquiv (SSet.ι₀ ≫ outerSquareInclusion ≫ R₂)) =
          (SSet.ι₀ ≫ outerSquareInclusion ≫ R₂).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
      obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr (hsrc ▸ ht_p_fin)).isTerminal_homotopyCategory
      obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr (htgt ▸ h1)).isTerminal_homotopyCategory
      exact ⟨⟨t₀.from _, t₀.hom_ext _ _, t₁.hom_ext _ _⟩⟩
    -- Bottom edge of `outerSquareInclusion ≫ R₂` is `η_{c_p} ≫ T(ε_f(p)) = 𝟙 c_p` (triangle identity!).
    have hbot_eq : IsEquivalenceEdge (SSet.ι₁ ≫ outerSquareInclusion ≫ R₂) := by
      let tri_bot : (Δ[2] : SSet.{u}) ⟶ C :=
        lift (𝟙 Δ[2]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ R₂
      have hd2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ tri_bot = squareRightEdge B_p := by
        have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ tri_bot =
            squareBottomEdge (leftSquareInclusion ≫ R₂) := rfl
        rw [h, hR₂l]; rfl
      have hd0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ tri_bot = squareRightEdge σ_P ≫ T := by
        have h : SSet.stdSimplex.δ (0 : Fin 3) ≫ tri_bot =
            squareBottomEdge (rightSquareInclusion ≫ R₂) := rfl
        rw [h, hR₂r]; rfl
      have hd1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ tri_bot = SSet.ι₁ ≫ outerSquareInclusion ≫ R₂ := rfl
      obtain ⟨adj, hadj_u, hadj_c⟩ := exists_adjunction_natTransComponent hη
      have htri_comp : Represents (SSet.ι₁ ≫ outerSquareInclusion ≫ R₂)
          (eqToHom (congrArg HomotopyCategory.mk hc_p_eq) ≫ 𝟙 (HomotopyCategory.mk (T.app (op ⦋0⦌) p)) ≫
            eqToHom (congrArg HomotopyCategory.mk (congrArg (T.app (op ⦋0⦌)) h11.symm))) := by
        have hmid_eq : T.app (op ⦋0⦌) (σ_P.app (op ⦋0⦌) (squareShapeVertex 1 0)) =
            T.app (op ⦋0⦌) (f.app (op ⦋0⦌) (T.app (op ⦋0⦌) p)) := by
          have h := congrArg (fun g : (Δ[1] : SSet.{u}) ⟶ _ =>
            T.app (op ⦋0⦌) (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) htop
          have h1 : T.app (op ⦋0⦌) ((squareTopEdge σ_P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
              T.app (op ⦋0⦌) (σ_P.app (op ⦋0⦌) (squareShapeVertex 1 0)) := rfl
          have h2 : T.app (op ⦋0⦌) ((((functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm p.val) ≫ f).app
              (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
              T.app (op ⦋0⦌) (f.app (op ⦋0⦌) (T.app (op ⦋0⦌) p)) :=
            congrArg (fun z => T.app (op ⦋0⦌) (f.app (op ⦋0⦌) z)) hc_p_eq
          exact h1.symm.trans (h.trans h2)
        have hcomp_η : Represents (squareRightEdge B_p)
            (eqToHom (congrArg HomotopyCategory.mk hc_p_eq) ≫
              natTransComponent (natTransHom η) (T.app (op ⦋0⦌) p) ≫
              eqToHom (congrArg HomotopyCategory.mk hmid_eq.symm)) := by
          have hB_r : squareRightEdge B_p = lift (SSet.const c_p) (𝟙 Δ[1]) ≫ η.h := by
            dsimp only [B_p, squareRightEdge]
            rw [← Category.assoc]; congr 1
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.const_comp]; rfl
            · simp
          rw [hB_r]
          refine ⟨Edge.mk (SliceClassification.homEdge η c_p).edge
            (SliceClassification.homEdge η c_p).src_eq
            ((SliceClassification.homEdge η c_p).tgt_eq.trans
              ((congrArg (fun z => (f ≫ T).app (op ⦋0⦌) z) hc_p_eq).trans hmid_eq.symm)),
            SliceClassification.homEdge_yoneda η c_p, ?_⟩
          have hgen (x y : C _⦋0⦌) (hxy : x = y) :
              homMk (Edge.mk (SliceClassification.homEdge η x).edge
                (SliceClassification.homEdge η x).src_eq
                ((SliceClassification.homEdge η x).tgt_eq.trans
                  (congrArg (fun z => (f ≫ T).app (op ⦋0⦌) z) hxy))) =
              eqToHom (congrArg HomotopyCategory.mk hxy) ≫
                natTransComponent (natTransHom η) y := by
            subst hxy
            simp only [eqToHom_refl, Category.id_comp, natTransComponent_natTransHom]
            exact congrArg homMk (Edge.ext rfl)
          have h3 := hgen c_p (T.app (op ⦋0⦌) p) hc_p_eq
          have h4 : homMk (Edge.mk (SliceClassification.homEdge η c_p).edge
                (SliceClassification.homEdge η c_p).src_eq
                ((SliceClassification.homEdge η c_p).tgt_eq.trans
                  ((congrArg (fun z => (f ≫ T).app (op ⦋0⦌) z) hc_p_eq).trans hmid_eq.symm))) =
              homMk (Edge.mk (SliceClassification.homEdge η c_p).edge
                (SliceClassification.homEdge η c_p).src_eq
                ((SliceClassification.homEdge η c_p).tgt_eq.trans
                  (congrArg (fun z => (f ≫ T).app (op ⦋0⦌) z) hc_p_eq))) ≫
              eqToHom (congrArg HomotopyCategory.mk hmid_eq.symm) := by
            have h := eqToHom_homMk_eqToHom_local
              (Edge.mk (SliceClassification.homEdge η c_p).edge
                (SliceClassification.homEdge η c_p).src_eq
                ((SliceClassification.homEdge η c_p).tgt_eq.trans
                  ((congrArg (fun z => (f ≫ T).app (op ⦋0⦌) z) hc_p_eq).trans hmid_eq.symm)))
              (Edge.mk (SliceClassification.homEdge η c_p).edge
                (SliceClassification.homEdge η c_p).src_eq
                ((SliceClassification.homEdge η c_p).tgt_eq.trans
                  (congrArg (fun z => (f ≫ T).app (op ⦋0⦌) z) hc_p_eq)))
              rfl rfl (congrArg HomotopyCategory.mk hmid_eq)
            simpa only [eqToHom_refl, Category.id_comp] using h
          rw [h4, h3, Category.assoc]
        have hcomp_ε : Represents (squareRightEdge σ_P ≫ T)
            (eqToHom (congrArg HomotopyCategory.mk hmid_eq) ≫
              (mapHomotopyCategory T).map (natTransComponent hη.counit p) ≫
              eqToHom (congrArg HomotopyCategory.mk (congrArg (T.app (op ⦋0⦌)) h11.symm))) := by
          obtain ⟨er, her1, her2⟩ := hright
          refine ⟨er.map T, by rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, her1], ?_⟩
          change (mapHomotopyCategory T).map (homMk er) = _
          rw [her2, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
          rfl
        obtain ⟨e2, he2_1, he2_2⟩ := hcomp_η
        obtain ⟨e0, he0_1, he0_2⟩ := hcomp_ε
        let e1 : Edge c_p (T.app (op ⦋0⦌) (σ_P.app (op ⦋0⦌) (squareShapeVertex 1 1))) :=
          Edge.mk (SSet.yonedaEquiv (SSet.ι₁ ≫ outerSquareInclusion ≫ R₂))
            (by
              have h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
                  SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) :=
                LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                  (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j; rfl)
              rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hd1, ← Category.assoc, h0, Category.assoc,
                hd2, ← he2_1, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e2.src_eq])
            (by
              have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
                  SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) :=
                LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                  (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j; rfl)
              rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hd1, ← Category.assoc, h1, Category.assoc,
                hd0, ← he0_1, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e0.tgt_eq])
        have hmul : homMk e2 ≫ homMk e0 = homMk e1 :=
          HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv tri_bot)
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd2, ← he2_1, Equiv.apply_symm_apply])
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd0, ← he0_1, Equiv.apply_symm_apply])
            (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd1]; rfl))
        refine ⟨e1, Equiv.symm_apply_apply _ _, ?_⟩
        rw [← hmul, he2_2, he0_2]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        have htri := adj.right_triangle_components (HomotopyCategory.mk p)
        change adj.unit.app (HomotopyCategory.mk (T.app (op ⦋0⦌) p)) ≫
          (mapHomotopyCategory T).map (adj.counit.app (HomotopyCategory.mk p)) = 𝟙 _ at htri
        rw [hadj_u, hadj_c] at htri
        have htri' : natTransComponent (natTransHom η) (T.app (op ⦋0⦌) p) ≫
            (mapHomotopyCategory T).map (natTransComponent hη.counit p) = 𝟙 _ := htri
        have hres : (natTransComponent (natTransHom η) (T.app (op ⦋0⦌) p) ≫
            (mapHomotopyCategory T).map (natTransComponent hη.counit p)) ≫
            eqToHom (congrArg mk (congrArg (T.app (op ⦋0⦌)) h11.symm)) =
            eqToHom (congrArg mk (congrArg (T.app (op ⦋0⦌)) h11.symm)) := by
          rw [htri']
          change 𝟙 _ ≫ eqToHom _ = eqToHom _
          exact Category.id_comp _
        exact congrArg (eqToHom (congrArg mk hc_p_eq) ≫ ·) ((Category.assoc _ _ _).symm.trans hres)
      obtain ⟨e1, he1_1, he1_2⟩ := htri_comp
      have : IsIso (homMk e1) := by rw [he1_2]; infer_instance
      have hsrc : C.δ 1 (SSet.yonedaEquiv (SSet.ι₁ ≫ outerSquareInclusion ≫ R₂)) = c_p := by
        rw [← he1_1, Equiv.apply_symm_apply, e1.src_eq]
      have htgt : C.δ 0 (SSet.yonedaEquiv (SSet.ι₁ ≫ outerSquareInclusion ≫ R₂)) =
          T.app (op ⦋0⦌) (σ_P.app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
        rw [← he1_1, Equiv.apply_symm_apply, e1.tgt_eq]
      have heq : homMk (Edge.mk' (SSet.yonedaEquiv (SSet.ι₁ ≫ outerSquareInclusion ≫ R₂))) =
          eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk e1 ≫
            eqToHom (congrArg HomotopyCategory.mk htgt.symm) :=
        eqToHom_homMk_eqToHom_local _ _ (by rw [← he1_1, Equiv.apply_symm_apply]; rfl)
          (congrArg HomotopyCategory.mk hsrc) (congrArg HomotopyCategory.mk htgt)
      change IsIso (homMk (Edge.mk' _))
      rw [heq]
      infer_instance
    exact (isPushoutSquare_iff_isEquivalenceEdge_ι₁ _ htop_eq).mpr hbot_eq
  rw [← isPushoutSquare_braiding_iff, ← hR₂r]
  exact (isPushoutSquare_right_iff_outer_of_left R₂
    (hR₂l.symm ▸ (isPushoutSquare_braiding_iff B_p).mpr hB_po)).mpr hR₂_outer

/-- A homotopy inside `arrowsFromZero D` whose target-evaluation is constant at every vertex is
an isomorphism in the homotopy category of functors into `Fun(Δ[1], D)`. -/
theorem isIso_natTransHom_of_arrowsFromZero_lift {K D : SSet.{u}} [D.Quasicategory]
    (hD_pt : IsPointed D)
    {bBase : K ⟶ D} {aSub bSub : K ⟶ (arrowsFromZero D : SSet.{u})}
    {a b : K ⟶ (ihom (Δ[1] : SSet.{u})).obj D}
    (ha_eq : aSub ≫ (arrowsFromZero D).ι = a)
    (hb_eq : bSub ≫ (arrowsFromZero D).ι = b)
    (ha_ev1 : a ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = bBase)
    (hb_ev1 : b ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = bBase)
    {k : K ⊗ (Δ[1] : SSet.{u}) ⟶ (arrowsFromZero D : SSet.{u})}
    (hk₀ : SSet.ι₀ ≫ k = aSub) (hk₁ : SSet.ι₁ ≫ k = bSub)
    (hk_ev1 : k ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D =
      fst K Δ[1] ≫ aSub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D)
    (H : SSet.Homotopy a b) (hH : H.h = k ≫ (arrowsFromZero D).ι) :
    IsIso (natTransHom H) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj D).Quasicategory := quasicategory_ihom _ _
  have : ((arrowsFromZero D : SSet.{u})).Quasicategory :=
    HigherToposTheory.fullSubcategory_quasicategory _
  rw [isIso_iff_isIso_natTransComponent]
  intro v
  have hcat : SimplicialMap.IsCategoricalEquivalence ((arrowsFromZero D).ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalence_of_rlp_monomorphisms (by
        rw [SSet.rlp_monomorphisms]; exact trivialKanFibrations_arrowsFromZero hD_pt))
  have : (mapHomotopyCategory ((arrowsFromZero D).ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D)).IsEquivalence :=
    hcat.isEquivalence_mapHomotopyCategory
  let H_sub : SSet.Homotopy aSub bSub :=
    { h := k, h₀ := hk₀, h₁ := hk₁,
      rel := ((Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  have h1_eq : aSub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = bBase := by
    rw [← Category.assoc, ha_eq, ha_ev1]
  have h2_eq : bSub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = bBase := by
    rw [← Category.assoc, hb_eq, hb_ev1]
  have : IsIso (homMk (SliceClassification.homEdge H_sub v)) := by
    have hconst : lift (SSet.const v) (𝟙 Δ[1]) ≫ H_sub.h ≫ (arrowsFromZero D).ι ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D = SSet.const (bBase.app (op ⦋0⦌) v) := by
      dsimp only [H_sub]
      rw [hk_ev1, ← Category.assoc, CartesianMonoidalCategory.lift_fst, h1_eq, SSet.const_comp]
    have h1 : (aSub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app
        (op ⦋0⦌) v = bBase.app (op ⦋0⦌) v :=
      congrArg (fun t : K ⟶ D => t.app (op ⦋0⦌) v) h1_eq
    have h2 : (bSub ≫ (arrowsFromZero D).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app
        (op ⦋0⦌) v = bBase.app (op ⦋0⦌) v :=
      congrArg (fun t : K ⟶ D => t.app (op ⦋0⦌) v) h2_eq
    have hrep : Represents (lift (SSet.const v) (𝟙 Δ[1]) ≫ H_sub.h ≫ (arrowsFromZero D).ι ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D) (eqToHom (congrArg mk (h1.trans h2.symm))) := by
      rw [hconst]
      exact represents_const_eqToHom h1 h2
    have hrep2 : Represents (lift (SSet.const v) (𝟙 Δ[1]) ≫ H_sub.h ≫ (arrowsFromZero D).ι ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D)
        ((mapHomotopyCategory ((arrowsFromZero D).ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D)).map
          (homMk (SliceClassification.homEdge H_sub v))) := by
      refine ⟨(SliceClassification.homEdge H_sub v).map ((arrowsFromZero D).ι ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D), ?_,
        (SSet.mapHomotopyCategory_map_homMk _ _).symm⟩
      change SSet.yonedaEquiv.symm (((arrowsFromZero D).ι ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D).app (op ⦋1⦌)
        (SliceClassification.homEdge H_sub v).edge) = _
      rw [← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda, Category.assoc]
    have : IsIso ((mapHomotopyCategory ((arrowsFromZero D).ι ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D)).map
        (homMk (SliceClassification.homEdge H_sub v))) := by
      rw [← hrep.unique hrep2]
      exact inferInstanceAs (IsIso (eqToHom (congrArg mk (h1.trans h2.symm))))
    exact isIso_of_reflects_iso _ (mapHomotopyCategory ((arrowsFromZero D).ι ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm 1) D))
  have h_map_iso : IsIso ((mapHomotopyCategory (arrowsFromZero D).ι).map
      (homMk (SliceClassification.homEdge H_sub v))) := Functor.map_isIso _ _
  rw [natTransComponent_natTransHom]
  have heq_src : a.app (op ⦋0⦌) v = (arrowsFromZero D).ι.app (op ⦋0⦌) (aSub.app (op ⦋0⦌) v) :=
    (congrArg (fun t : K ⟶ (ihom (Δ[1] : SSet.{u})).obj D => t.app (op ⦋0⦌) v) ha_eq).symm
  have heq_tgt : (arrowsFromZero D).ι.app (op ⦋0⦌) (bSub.app (op ⦋0⦌) v) = b.app (op ⦋0⦌) v :=
    congrArg (fun t : K ⟶ (ihom (Δ[1] : SSet.{u})).obj D => t.app (op ⦋0⦌) v) hb_eq
  have heq_edge : homMk (SliceClassification.homEdge H v) =
      eqToHom (congrArg mk heq_src) ≫ (mapHomotopyCategory (arrowsFromZero D).ι).map
        (homMk (SliceClassification.homEdge H_sub v)) ≫ eqToHom (congrArg mk heq_tgt) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    refine eqToHom_homMk_eqToHom_local _ _ ?_ (congrArg mk heq_src) (congrArg mk heq_tgt.symm)
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda,
      SliceClassification.homEdge_yoneda, hH]
    exact (Category.assoc _ _ _).symm
  rw [heq_edge]
  have haux : ∀ {A B C' D' : HomotopyCategory ((ihom (Δ[1] : SSet.{u})).obj D)}
      (h1 : A = B) (f' : B ⟶ C') (_ : IsIso f') (h2 : C' = D'),
      IsIso (eqToHom h1 ≫ f' ≫ eqToHom h2) := by
    rintro _ _ _ _ rfl f' hf' rfl; simpa using hf'
  exact haux _ _ h_map_iso _

private theorem natTransComponent_cofiber_transpose {K D : SSet.{u}} [D.Quasicategory]
    {a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj D} {b : K ⟶ D}
    {s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u})}
    {G : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D}
    {η_cof : AdjunctionUnitTransformation (cofiberFunctor s) G} (hη_cof_unit : η_cof.IsUnit)
    (u : functorHomotopyObj a ⟶ functorHomotopyObj (b ≫ G)) (x : K _⦋0⦌) :
    natTransComponent (natTransWhiskerRight (cofiberFunctor s) rfl rfl u ≫
      natTransWhiskerLeft b (Category.assoc b G (cofiberFunctor s)).symm (Category.comp_id b)
        hη_cof_unit.counit) x =
    (mapHomotopyCategory (cofiberFunctor s)).map (natTransComponent u x) ≫
      natTransComponent hη_cof_unit.counit (b.app (op ⦋0⦌) x) := by
  rw [natTransComponent_comp _ _ x, natTransComponent_whiskerRight_eq,
    natTransComponent_whiskerLeft_eq]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change ((mapHomotopyCategory (cofiberFunctor s)).map (natTransComponent u x) ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id]

theorem homotopyCategory_cofiber_transpose_eq {K D : SSet.{u}} [D.Quasicategory]
    {a : K ⟶ (ihom (Δ[1] : SSet.{u})).obj D} {b : K ⟶ D}
    {s : (ihom (Δ[1] : SSet.{u})).obj D ⟶ (cofiberSequences D : SSet.{u})}
    {G : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D}
    {η_cof : AdjunctionUnitTransformation (cofiberFunctor s) G} (hη_cof_unit : η_cof.IsUnit)
    (u : functorHomotopyObj a ⟶ functorHomotopyObj (b ≫ G)) (x : K _⦋0⦌) :
    natTransComponent u x =
    natTransComponent (natTransHom η_cof) (a.app (op ⦋0⦌) x) ≫
      (mapHomotopyCategory G).map
        (natTransComponent (natTransWhiskerRight (cofiberFunctor s) rfl rfl u ≫
          natTransWhiskerLeft b (Category.assoc b G (cofiberFunctor s)).symm (Category.comp_id b)
            hη_cof_unit.counit) x) := by
  obtain ⟨adj_c, hadj_cu, hadj_cc⟩ := exists_adjunction_natTransComponent hη_cof_unit
  let ux : mk (a.app (op ⦋0⦌) x) ⟶ (mapHomotopyCategory G).obj (mk (b.app (op ⦋0⦌) x)) :=
    natTransComponent u x
  have htri : ux =
      adj_c.unit.app (mk (a.app (op ⦋0⦌) x)) ≫
        (mapHomotopyCategory G).map
          ((mapHomotopyCategory (cofiberFunctor s)).map ux ≫
            adj_c.counit.app (mk (b.app (op ⦋0⦌) x))) := by
    have h1 := ((adj_c.homEquiv (mk (a.app (op ⦋0⦌) x)) (mk (b.app (op ⦋0⦌) x))).apply_symm_apply ux).symm
    rw [adj_c.homEquiv_unit, adj_c.homEquiv_counit] at h1
    exact h1
  rw [hadj_cu, hadj_cc] at htri
  exact htri.trans (congrArg _ (congrArg _ (natTransComponent_cofiber_transpose hη_cof_unit u x).symm))

theorem uncurry_whiskerRight_Hγ_aux {P E : SSet.{u}}
    (Hγh : ((Δ[1] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ P) (v : (P ⊗ E) _⦋0⦌)
    (p : P _⦋0⦌) (Fv : E _⦋0⦌)
    (hp : (fst P E).app (op ⦋0⦌) v = p) (hFv : (snd P E).app (op ⦋0⦌) v = Fv) :
    (((((((Δ[1] : SSet.{u}) ◁ lift (SSet.const v) (𝟙 Δ[1])) ≫
      (α_ (Δ[1] : SSet.{u}) (P ⊗ E) (Δ[1] : SSet.{u})).inv) ≫
      ((α_ (Δ[1] : SSet.{u}) P E).inv ▷ Δ[1])) ≫
      (α_ ((Δ[1] : SSet.{u}) ⊗ P) E (Δ[1] : SSet.{u})).hom) ≫
      (((Δ[1] : SSet.{u}) ⊗ P) ◁ (β_ E (Δ[1] : SSet.{u})).hom)) ≫
      (α_ ((Δ[1] : SSet.{u}) ⊗ P) (Δ[1] : SSet.{u}) E).inv) ≫
      (Hγh ▷ E) =
    lift (lift (lift (fst _ _) (SSet.const p)) (snd _ _) ≫ Hγh) (SSet.const Fv) := by
  have hc1 : SSet.const (X := (Δ[1] : SSet.{u}) ⊗ Δ[1]) v ≫ fst P E = SSet.const p := by
    rw [SSet.const_comp, hp]
  have hc2 : SSet.const (X := (Δ[1] : SSet.{u}) ⊗ Δ[1]) v ≫ snd P E = SSet.const Fv := by
    rw [SSet.const_comp, hFv]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ Hγh) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
        exact congrArg SSet.const hp
    · simp
  · simp
    exact congrArg SSet.const hFv

theorem uncurry_whiskerRight_UC_aux {C R : SSet.{u}}
    (U_C : (Δ[1] : SSet.{u}) ⊗ C ⊗ Δ[1] ⟶ C) (v : (C ⊗ R) _⦋0⦌)
    (c : C _⦋0⦌) (Fv : R _⦋0⦌)
    (hc : (fst C R).app (op ⦋0⦌) v = c) (hFv : (snd C R).app (op ⦋0⦌) v = Fv) :
    (((((((((Δ[1] : SSet.{u}) ◁ lift (SSet.const v) (𝟙 Δ[1])) ≫
      (α_ (Δ[1] : SSet.{u}) (C ⊗ R) (Δ[1] : SSet.{u})).inv) ≫
      ((α_ (Δ[1] : SSet.{u}) C R).inv ▷ Δ[1])) ≫
      (α_ ((Δ[1] : SSet.{u}) ⊗ C) R (Δ[1] : SSet.{u})).hom) ≫
      (((Δ[1] : SSet.{u}) ⊗ C) ◁ (β_ R (Δ[1] : SSet.{u})).hom)) ≫
      (α_ ((Δ[1] : SSet.{u}) ⊗ C) (Δ[1] : SSet.{u}) R).inv) ≫
      ((α_ (Δ[1] : SSet.{u}) C (Δ[1] : SSet.{u})).hom ▷ R)) ≫
      (U_C ▷ R)) =
    lift (lift (fst _ _) (lift (SSet.const c) (snd _ _)) ≫ U_C) (SSet.const Fv) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ U_C) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simp
        exact congrArg SSet.const hc
      · simp
  · simp
    exact congrArg SSet.const hFv

private theorem represents_cast {C : SSet.{u}} [C.Quasicategory]
    {e₁ e₂ : (Δ[1] : SSet.{u}) ⟶ C} (he : e₁ = e₂)
    {a₁ b₁ a₂ b₂ : C _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f : mk a₁ ⟶ mk b₁} {g : mk a₂ ⟶ mk b₂}
    (hfg : eqToHom (congrArg mk ha.symm) ≫ f ≫ eqToHom (congrArg mk hb) = g)
    (h : Represents e₁ f) : Represents e₂ g := by
  subst he ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hfg
  exact hfg ▸ h

private theorem exists_freePointing_delta
    {C : SSet.{u}} [C.Quasicategory]
    (hC_final : ∃ t, IsFinal C t) :
    let P : SSet.{u} := (pointedObjects C : SSet.{u})
    let T : P ⟶ C := pointedObjectsTarget C
    ∃ (i_P : P ⟶ (ihom (Δ[1] : SSet.{u})).obj P)
      (δ : functorHomotopyObj (uncurry (pointedObjects C).ι) ⟶
        functorHomotopyObj (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T))),
      i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) P = 𝟙 P ∧
      (∀ p : P _⦋0⦌, IsZero P ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p)) ∧
      (∀ p : P _⦋0⦌,
        ∃ (heq : (uncurry (pointedObjects C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p) =
            (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p)),
          natTransComponent δ (stdSimplex.obj₀Equiv.symm 1, p) = eqToHom (congrArg mk heq)) := by
  intro P T
  have : P.Quasicategory := inferInstance
  have hP_pt : IsPointed P := exists_isZeroObject_pointedObjects hC_final
  · -- Construct `i_P : P ⟶ (ihom Δ[1]).obj P` (arrows `0_P → p`).
    obtain ⟨rP, hrP⟩ := exists_section_of_trivialKanFibrations (trivialKanFibrations_arrowsFromZero hP_pt)
    let i_P : P ⟶ (ihom (Δ[1] : SSet.{u})).obj P := rP ≫ (arrowsFromZero P).ι
    have hi_P : i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) P = 𝟙 P := by
      dsimp only [i_P]; rw [Category.assoc, hrP]
    have hi_P₀ (p : P _⦋0⦌) : IsZero P ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p) := by
      have h := (isPointwiseLeftKan_targetVertex_iff_isZero hP_pt _).mp
        ((mem_fullSubcategory_obj_zero _ _).mp (rP.app (op ⦋0⦌) p).2)
      rwa [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply] at h
    -- Construct `δ : uncurry (pointedObjects C).ι ≅ uncurry (i_P ≫ (ihom Δ[1]).map T)` in `h(Fun(Δ[1] ⊗ P, C))` with `ev₁ = 𝟙 T`.
    let S_C : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ P) ⟶ C :=
      uncurry (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι))
    let m₁ : ((Δ[1] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ P) :=
      lift (fst _ _ ≫ fst _ _)
        (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
            HigherToposTheory.ordinalProductMap
              ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩)
          (fst _ _ ≫ snd _ _))
    let m₂ : ((Δ[1] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ P) :=
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
          HigherToposTheory.ordinalProductMap
            ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩)
        (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _))
    let diag : (Δ[1] : SSet.{u}) ⊗ P ⟶ C := SSet.ι₀ ≫ m₁ ≫ S_C
    have hm₁_0 : SSet.ι₀ ≫ m₁ ≫ S_C = diag := rfl
    have hm₂_0 : SSet.ι₀ ≫ m₂ ≫ S_C = diag := by
      dsimp only [diag]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · have hmax : lift (fst (Δ[1] : SSet.{u}) P) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
            HigherToposTheory.ordinalProductMap
              ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ =
            fst (Δ[1] : SSet.{u}) P := by
          have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
              HigherToposTheory.ordinalProductMap
                ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ = 𝟙 Δ[1] :=
            LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
              (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
          have h2 : lift (fst (Δ[1] : SSet.{u}) P) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
              fst (Δ[1] : SSet.{u}) P ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [h2, Category.assoc, h1, Category.comp_id]
        have hlift0 : SSet.ι₀ ≫ lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst _ _) (snd _ _) =
            lift (fst (Δ[1] : SSet.{u}) P) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
        simp only [m₁, m₂, Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [reassoc_of% hlift0, hmax]
        simp [SSet.ι₀]
      · apply CartesianMonoidalCategory.hom_ext
        · have hmax : lift (fst (Δ[1] : SSet.{u}) P) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
              HigherToposTheory.ordinalProductMap
                ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ =
              fst (Δ[1] : SSet.{u}) P := by
            have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
                HigherToposTheory.ordinalProductMap
                  ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ = 𝟙 Δ[1] :=
              LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
            have h2 : lift (fst (Δ[1] : SSet.{u}) P) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
                fst (Δ[1] : SSet.{u}) P ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
            rw [h2, Category.assoc, h1, Category.comp_id]
          have hlift0 : SSet.ι₀ ≫ lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst _ _) (snd _ _) =
              lift (fst (Δ[1] : SSet.{u}) P) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          simp only [m₁, m₂, Category.assoc, CartesianMonoidalCategory.lift_snd,
            CartesianMonoidalCategory.lift_fst]
          rw [reassoc_of% hlift0, hmax]
          simp [SSet.ι₀]
        · simp [m₁, m₂, SSet.ι₀]
    have hm₁_1 : SSet.ι₁ ≫ m₁ ≫ S_C = uncurry (pointedObjects C).ι := by
      have hmax1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
          HigherToposTheory.ordinalProductMap
            ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
        LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
      have h1 : SSet.ι₁ ≫ m₁ = (Δ[1] : SSet.{u}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 P) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [m₁, SSet.ι₁]
        · apply CartesianMonoidalCategory.hom_ext
          · have h2 : SSet.ι₁ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
                fst (Δ[1] : SSet.{u}) P ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
            simp only [m₁, Category.assoc, CartesianMonoidalCategory.lift_snd,
              CartesianMonoidalCategory.lift_fst, reassoc_of% h2, hmax1, SSet.comp_const]
            simp
          · simp [m₁, SSet.ι₁]
      rw [← Category.assoc, h1]
      dsimp only [S_C]
      rw [← uncurry_natural_left, ← comp_evalAtVertex, Category.assoc, ihom_map_comp_evalAtVertex,
        ← Category.assoc, hi_P, Category.id_comp]
    have hm₂_1 : SSet.ι₁ ≫ m₂ ≫ S_C = uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T) := by
      have hmax1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
          HigherToposTheory.ordinalProductMap
            ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
        LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
      have h1 : SSet.ι₁ ≫ m₂ = lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) := by
        apply CartesianMonoidalCategory.hom_ext
        · have h2 : SSet.ι₁ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
              fst (Δ[1] : SSet.{u}) P ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
          simp only [m₂, Category.assoc, CartesianMonoidalCategory.lift_fst, reassoc_of% h2, hmax1,
            SSet.comp_const]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [m₂, SSet.ι₁]
      rw [← Category.assoc, h1]
      dsimp only [S_C]
      rw [← comp_evalAtVertex, uncurry_natural_right, uncurry_natural_right]
      rfl
    let H₁ : SSet.Homotopy diag (uncurry (pointedObjects C).ι) :=
      { h := m₁ ≫ S_C, h₀ := hm₁_0, h₁ := hm₁_1,
        rel := ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u}) ⊗ P)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    let H₂ : SSet.Homotopy diag (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T)) :=
      { h := m₂ ≫ S_C, h₀ := hm₂_0, h₁ := hm₂_1,
        rel := ((Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u}) ⊗ P)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    have hH_const_1 {g : (Δ[1] : SSet.{u}) ⊗ P ⟶ C} (H : SSet.Homotopy diag g)
        (m : ((Δ[1] : SSet.{u}) ⊗ P) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⊗ P)
        (hH : H.h = m ≫ S_C)
        (hm1 : ∀ p : P _⦋0⦌, lift (SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌)) (𝟙 Δ[1]) ≫ m =
          SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p)) : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌))
        (p : P _⦋0⦌) :
        natTransComponent (natTransHom H) ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) =
          eqToHom (by
            let v1p : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p)
            let v11p : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ :=
              (stdSimplex.obj₀Equiv.symm (1 : Fin 2), v1p)
            have h0 : diag.app (op ⦋0⦌) v1p = S_C.app (op ⦋0⦌) v11p := by
              have heq : (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ diag =
                  SSet.const (S_C.app (op ⦋0⦌) v11p) := by
                rw [← H.h₀, ← Category.assoc, hH, ← Category.assoc]
                have hconst : ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                    lift (SSet.const v1p) (𝟙 Δ[1])) ≫ m =
                    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                      SSet.const v11p := by
                  rw [Category.assoc]; exact congrArg _ (hm1 p)
                have hsrc : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                    lift (SSet.const v1p) (𝟙 Δ[1]) = (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ SSet.ι₀ := by
                  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
                rw [hsrc, SSet.comp_const] at hconst
                rw [hconst, SSet.const_comp]
              rw [SSet.const_comp] at heq
              exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv heq).trans (SSet.yonedaEquiv_const _))
            have h1 : g.app (op ⦋0⦌) v1p = S_C.app (op ⦋0⦌) v11p := by
              have heq : (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ g =
                  SSet.const (S_C.app (op ⦋0⦌) v11p) := by
                rw [← H.h₁, ← Category.assoc, hH, ← Category.assoc]
                have hconst : ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                    lift (SSet.const v1p) (𝟙 Δ[1])) ≫ m =
                    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                      SSet.const v11p := by
                  rw [Category.assoc]; exact congrArg _ (hm1 p)
                have htgt : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                    lift (SSet.const v1p) (𝟙 Δ[1]) = (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ SSet.ι₁ := by
                  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
                rw [htgt, SSet.comp_const] at hconst
                rw [hconst, SSet.const_comp]
              rw [SSet.const_comp] at heq
              exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv heq).trans (SSet.yonedaEquiv_const _))
            exact congrArg mk (h0.trans h1.symm)) := by
      let v1p : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p)
      let v11p : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ :=
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2), v1p)
      change natTransComponent (natTransHom H) v1p = _
      rw [natTransComponent_natTransHom H v1p]
      have hcomp : lift (SSet.const v1p) (𝟙 Δ[1]) ≫ H.h = SSet.const (S_C.app (op ⦋0⦌) v11p) := by
        rw [hH, ← Category.assoc]
        have hm1' : lift (SSet.const v1p) (𝟙 Δ[1]) ≫ m = SSet.const v11p := hm1 p
        rw [hm1', SSet.const_comp]
      have h1 : diag.app (op ⦋0⦌) v1p = S_C.app (op ⦋0⦌) v11p := by
        have hc := congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ ·) hcomp
        have hsrc : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const v1p) (𝟙 Δ[1]) =
            (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
        rw [← Category.assoc, hsrc, Category.assoc, H.h₀, SSet.const_comp, SSet.comp_const] at hc
        exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const _))
      have h2 : g.app (op ⦋0⦌) v1p = S_C.app (op ⦋0⦌) v11p := by
        have hc := congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ ·) hcomp
        have htgt : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const v1p) (𝟙 Δ[1]) =
            (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
        rw [← Category.assoc, htgt, Category.assoc, H.h₁, SSet.const_comp, SSet.comp_const] at hc
        exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const _))
      have haux : ∀ {a b c : C _⦋0⦌} (hac : a = c) (hbc : b = c),
          Represents (SSet.const (X := (Δ[1] : SSet.{u})) c) (eqToHom (congrArg mk (hac.trans hbc.symm))) := by
        rintro _ _ _ rfl rfl; exact represents_const _
      have hrep : Represents (lift (SSet.const v1p) (𝟙 Δ[1]) ≫ H.h)
          (eqToHom (congrArg mk (h1.trans h2.symm))) := by
        rw [hcomp]
        exact haux h1 h2
      exact (hrep.unique ⟨SliceClassification.homEdge H _, SliceClassification.homEdge_yoneda H _, rfl⟩).symm
    have hH₁_1 : ∀ p : P _⦋0⦌,
        lift (SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌)) (𝟙 Δ[1]) ≫ m₁ =
        SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p)) : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) := by
      intro p
      have hmax : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
          HigherToposTheory.ordinalProductMap
            ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
        LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
      have harg : lift (SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌)) (𝟙 Δ[1]) ≫
          lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst Δ[1] P) (snd ((Δ[1] : SSet.{u}) ⊗ P) Δ[1]) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp; rfl
        · simp
      apply CartesianMonoidalCategory.hom_ext
      · simp [m₁]; rfl
      · apply CartesianMonoidalCategory.hom_ext
        · dsimp only [m₁]
          calc lift (SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌)) (𝟙 Δ[1]) ≫
                lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst Δ[1] P)
                  (lift (lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst Δ[1] P) (snd ((Δ[1] : SSet.{u}) ⊗ P) Δ[1]) ≫
                      HigherToposTheory.ordinalProductMap
                        ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩)
                    (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ snd Δ[1] P)) ≫
                snd (Δ[1] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ P) ≫ fst (Δ[1] : SSet.{u}) P
              = lift (SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌)) (𝟙 Δ[1]) ≫
                lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst Δ[1] P) (snd ((Δ[1] : SSet.{u}) ⊗ P) Δ[1]) ≫
                HigherToposTheory.ordinalProductMap
                  ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ := by
                simp only [CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst]
            _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
                HigherToposTheory.ordinalProductMap
                  ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ := by
                rw [← Category.assoc, harg]
            _ = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := hmax
            _ = _ := rfl
        · simp [m₁]; rfl
    have hH₂_1 : ∀ p : P _⦋0⦌,
        lift (SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌)) (𝟙 Δ[1]) ≫ m₂ =
        SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p)) : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) := by
      intro p
      have hmax : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) ≫
          HigherToposTheory.ordinalProductMap
            ⟨fun q : Fin 2 × Fin 2 => max q.1 q.2, fun _ _ h => max_le_max h.1 h.2⟩ =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
        LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
          (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun j => by fin_cases j <;> rfl)
      have harg : lift (SSet.const ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌)) (𝟙 Δ[1]) ≫
          lift (fst ((Δ[1] : SSet.{u}) ⊗ P) Δ[1] ≫ fst Δ[1] P) (snd ((Δ[1] : SSet.{u}) ⊗ P) Δ[1]) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp; rfl
        · simp
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [m₂]
        rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc, harg, hmax]
        rfl
      · apply CartesianMonoidalCategory.hom_ext <;> (simp [m₂]; rfl)
    -- Both `H₁` and `H₂` are isomorphisms in `h(Fun(Δ[1] ⊗ P, C))` (final at `i = 0`, `eqToHom` at `i = 1`).
    have hdiag0_fin (p : P _⦋0⦌) : IsFinal C (diag.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, p)) := by
      let v0p : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm (0 : Fin 2), p)
      let v00p : ((Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ :=
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2), v0p)
      have h0 : SSet.const (X := (Δ[0] : SSet.{u})) v0p ≫ diag =
          SSet.const (X := (Δ[0] : SSet.{u})) ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P ≫ (pointedObjects C).ι ≫
            evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) p) := by
        dsimp only [diag, S_C]
        have h1 : (SSet.const (X := (Δ[0] : SSet.{u})) v0p ≫ SSet.ι₀) ≫ m₁ =
            SSet.const (X := (Δ[0] : SSet.{u})) v00p := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [m₁, SSet.ι₀]; rfl
          · apply CartesianMonoidalCategory.hom_ext
            · simp [m₁, SSet.ι₀]
              exact LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
                (stdSimplex.obj₀Equiv.symm.surjective.forall.mpr fun (j : Fin 1) => by fin_cases j; rfl)
            · simp [m₁, SSet.ι₀]; rfl
        rw [← Category.assoc, ← Category.assoc, h1]
        have h2 : SSet.const (X := (Δ[0] : SSet.{u})) v00p =
            SSet.const (X := (Δ[0] : SSet.{u})) p ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
              (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 P)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.comp_const]; rfl
          · apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.comp_const]; rfl)
        rw [h2, Category.assoc]
        have h3 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
            (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 P)) ≫
            uncurry (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map (pointedObjects C).ι)) =
            i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P ≫ (pointedObjects C).ι ≫
              evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C := by
          have hfac : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
              (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 P)) =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 P) ≫
                lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [hfac, Category.assoc, ← comp_evalAtVertex, uncurry_natural_right,
            Category.assoc, ← Category.assoc (lift _ _), ← comp_evalAtVertex,
            Category.assoc, Category.assoc]
        rw [h3, SSet.const_comp]
      have h0' := congrArg SSet.yonedaEquiv h0
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h0'
      change IsFinal C (diag.app (op ⦋0⦌) v0p)
      rw [h0']
      exact PointedGroupEMDefinition.pointedObjects_source_isFinal _
    have : IsIso (natTransHom H₁) := by
      rw [isIso_iff_isIso_natTransComponent]
      intro ⟨v, p⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases i
      · change IsIso (natTransComponent (natTransHom H₁)
          ((stdSimplex.obj₀Equiv.symm (0 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌))
        have h1 : IsFinal C ((uncurry (pointedObjects C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, p)) := by
          have h := PointedGroupEMDefinition.pointedObjects_source_isFinal p
          have heq : (uncurry (pointedObjects C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, p) =
              ((pointedObjects C).ι ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) C).app (op ⦋0⦌) p := by
            have := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (pointedObjects C).ι
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌)) p).symm
          exact heq.symm ▸ h
        obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr (hdiag0_fin p)).isTerminal_homotopyCategory
        obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).mpr h1).isTerminal_homotopyCategory
        have heq : natTransComponent (natTransHom H₁)
            ((stdSimplex.obj₀Equiv.symm (0 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) =
            (t₀.uniqueUpToIso t₁).hom := t₁.hom_ext _ _
        rw [heq]; infer_instance
      · change IsIso (natTransComponent (natTransHom H₁)
          ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌))
        rw [hH_const_1 H₁ m₁ rfl hH₁_1 p]; infer_instance
    let δ : functorHomotopyObj (uncurry (pointedObjects C).ι) ⟶
        functorHomotopyObj (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T)) :=
      inv (natTransHom H₁) ≫ natTransHom H₂
    have heq_δ1 (p : P _⦋0⦌) :
        (uncurry (pointedObjects C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p) =
          (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T)).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1, p) := by
      have h1 : (uncurry (pointedObjects C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p) = T.app (op ⦋0⦌) p := by
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app
          (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (pointedObjects C).ι) (op ⦋0⦌)) p).symm
      have h2 : (uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1, p) = T.app (op ⦋0⦌) p := by
        have := ConcreteCategory.congr_hom (NatTrans.congr_app
          (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T))
          (op ⦋0⦌)) p
        rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc, hi_P, Category.id_comp] at this
        exact this.symm
      exact h1.trans h2.symm
    have hδ_1 (p : P _⦋0⦌) :
        natTransComponent δ ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) =
          eqToHom (congrArg mk (heq_δ1 p)) := by
      let v1p : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p)
      have h1 := congrArg (natTransComponent · v1p) (IsIso.hom_inv_id (natTransHom H₁))
      have hH1_c := hH_const_1 H₁ m₁ rfl hH₁_1 p
      have hH2_c := hH_const_1 H₂ m₂ rfl hH₂_1 p
      have hpf : mk (diag.app (op ⦋0⦌) v1p) = mk ((uncurry (pointedObjects C).ι).app (op ⦋0⦌) v1p) := by
        have := hH1_c
        exact congrArg mk (by
          have h1' : (uncurry (pointedObjects C).ι).app (op ⦋0⦌) v1p = T.app (op ⦋0⦌) p :=
            (ConcreteCategory.congr_hom (NatTrans.congr_app
              (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (pointedObjects C).ι) (op ⦋0⦌)) p).symm
          have h0' : (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ diag =
              (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ uncurry (pointedObjects C).ι := by
            have hm := hH₁_1 p
            have h0 := congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ ·) hm
            have h1 := congrArg ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ ·) hm
            have hs0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                lift (SSet.const v1p) (𝟙 Δ[1]) = (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ _) ≫ SSet.ι₀ := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
            have hs1 : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
                lift (SSet.const v1p) (𝟙 Δ[1]) = (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ _) ≫ SSet.ι₁ := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
            rw [← Category.assoc, hs0, SSet.const_comp] at h0
            rw [← Category.assoc, hs1, SSet.const_comp] at h1
            calc (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ diag
                = ((SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ SSet.ι₀ ≫ m₁) ≫ S_C := by
                    simp only [diag, Category.assoc]
              _ = ((SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ SSet.ι₁ ≫ m₁) ≫ S_C :=
                    congrArg (· ≫ S_C) (h0.trans h1.symm)
              _ = (SSet.const v1p : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ P) ≫ uncurry (pointedObjects C).ι := by
                    rw [Category.assoc, Category.assoc, hm₁_1]
          rw [SSet.const_comp, SSet.const_comp] at h0'
          exact (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h0').trans (SSet.yonedaEquiv_const _)))
      rw [natTransComponent_comp, natTransComponent_id] at h1
      have hH1_c' : natTransComponent (natTransHom H₁) v1p = eqToHom hpf := hH1_c
      rw [hH1_c'] at h1
      have hinv : natTransComponent (inv (natTransHom H₁)) v1p = eqToHom hpf.symm := by
        have h2 := congrArg (eqToHom hpf.symm ≫ ·) h1
        simpa using h2
      dsimp only [δ]
      change natTransComponent (inv (natTransHom H₁) ≫ natTransHom H₂) v1p = _
      change natTransComponent (natTransHom H₂) v1p = _ at hH2_c
      rw [natTransComponent_comp (inv (natTransHom H₁)) (natTransHom H₂) v1p, hinv, hH2_c, eqToHom_trans]
    exact ⟨i_P, δ, hi_P, hi_P₀, fun p => ⟨heq_δ1 p, hδ_1 p⟩⟩

private theorem natTransComponent_counit_transpose
    {K C P : SSet.{u}} [C.Quasicategory] [P.Quasicategory]
    {u₁ u₂ : K ⟶ C} {j : K ⟶ P} {f : C ⟶ P} {T : P ⟶ C}
    (hT_unc : u₂ = j ≫ T)
    (δ : functorHomotopyObj u₁ ⟶ functorHomotopyObj u₂)
    (ε : functorHomotopyObj (T ≫ f) ⟶ functorHomotopyObj (𝟙 P))
    (v : K _⦋0⦌) (p : P _⦋0⦌)
    (heq_δ : u₁.app (op ⦋0⦌) v = u₂.app (op ⦋0⦌) v)
    (hδ_v : natTransComponent δ v = eqToHom (congrArg mk heq_δ))
    (h1 : (u₁ ≫ f).app (op ⦋0⦌) v = f.app (op ⦋0⦌) (T.app (op ⦋0⦌) p))
    (h2 : j.app (op ⦋0⦌) v = p) :
    natTransComponent
      (natTransWhiskerRight f rfl (Category.assoc j T f)
          (δ ≫ eqToHom (congrArg functorHomotopyObj hT_unc)) ≫
        natTransWhiskerLeft j rfl (Category.comp_id j) ε) v =
      eqToHom (congrArg mk h1) ≫ natTransComponent ε p ≫ eqToHom (congrArg mk h2.symm) := by
  subst hT_unc
  subst h2
  simp only [eqToHom_refl, Category.comp_id]
  rw [natTransComponent_comp _ _ v,
    natTransComponent_whiskerRight_eq,
    natTransComponent_whiskerLeft_eq,
    hδ_v, eqToHom_map]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hclean : ∀ {X Y Z : HomotopyCategory P} (h : X = Y) (g : Y ⟶ Z),
      (eqToHom h ≫ 𝟙 Y) ≫ g = eqToHom h ≫ g := by
    intro _ _ _ _ _; rw [Category.comp_id]
  exact hclean (congrArg mk h1) (natTransComponent ε (j.app (op ⦋0⦌) v))

private theorem exists_freePointing_counit_homotopy_data
    {C : SSet.{u}} [C.Quasicategory]
    (hC_final : ∃ t, IsFinal C t)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (η_f : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη_f : η_f.IsUnit) :
    ∃ (i_P : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u}))
      (Hγ : SSet.Homotopy (uncurry (pointedObjects C).ι ≫ f) (uncurry i_P)),
      i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (pointedObjects C : SSet.{u}) = 𝟙 _ ∧
      (∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
        IsZero (pointedObjects C : SSet.{u})
          ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (pointedObjects C : SSet.{u})).app (op ⦋0⦌) p)) ∧
      (∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
        ∃ (h1 : (uncurry (pointedObjects C).ι ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p) =
            f.app (op ⦋0⦌) ((pointedObjectsTarget C).app (op ⦋0⦌) p))
          (h2 : (uncurry i_P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p) = p),
          natTransComponent (natTransHom Hγ) (stdSimplex.obj₀Equiv.symm 1, p) =
            eqToHom (congrArg mk h1) ≫ natTransComponent hη_f.counit p ≫ eqToHom (congrArg mk h2.symm)) := by
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  let T : P ⟶ C := pointedObjectsTarget C
  have : P.Quasicategory := inferInstance
  obtain ⟨i_P, δ, hi_P, hi_P₀, hδ_1⟩ := exists_freePointing_delta hC_final
  have hT_unc : uncurry (i_P ≫ (ihom (Δ[1] : SSet.{u})).map T) = uncurry i_P ≫ T :=
    uncurry_natural_right i_P T
  let γ : functorHomotopyObj (uncurry (pointedObjects C).ι ≫ f) ⟶ functorHomotopyObj (uncurry i_P) :=
    natTransWhiskerRight f rfl (Category.assoc (uncurry i_P) T f)
        (δ ≫ eqToHom (congrArg functorHomotopyObj hT_unc)) ≫
      natTransWhiskerLeft (uncurry i_P) rfl (Category.comp_id _) hη_f.counit
  obtain ⟨Hγ, hHγ⟩ := exists_natTransHom_eq γ
  refine ⟨i_P, Hγ, hi_P, hi_P₀, fun p => ?_⟩
  have h1 : (uncurry (pointedObjects C).ι ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p) =
      f.app (op ⦋0⦌) (T.app (op ⦋0⦌) p) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (pointedObjects C).ι) (op ⦋0⦌)) p
    exact congrArg (f.app (op ⦋0⦌)) h.symm
  have h2 : (uncurry i_P).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, p) = p := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 1) i_P) (op ⦋0⦌)) p
    rw [hi_P] at h; exact h.symm
  refine ⟨h1, h2, ?_⟩
  rw [hHγ]
  obtain ⟨heq_δ, hδ_1p⟩ := hδ_1 p
  exact natTransComponent_counit_transpose hT_unc δ hη_f.counit
    ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) p
    heq_δ hδ_1p h1 h2

theorem exists_freePointing_counit_homotopy
    {C : SSet.{u}} [C.Quasicategory]
    (hfin : AdmitsFiniteColimits C) (hC_final : ∃ t, IsFinal C t)
    {f : C ⟶ (pointedObjects C : SSet.{u})}
    (η_f : AdjunctionUnitTransformation f (pointedObjectsTarget C)) (hη_f : η_f.IsUnit) :
    ∃ (i_P : (pointedObjects C : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (pointedObjects C : SSet.{u}))
      (Hγ : SSet.Homotopy (uncurry (pointedObjects C).ι ≫ f) (uncurry i_P)),
      i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) (pointedObjects C : SSet.{u}) = 𝟙 _ ∧
      (∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
        IsZero (pointedObjects C : SSet.{u})
          ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) (pointedObjects C : SSet.{u})).app (op ⦋0⦌) p)) ∧
      (∀ p : (pointedObjects C : SSet.{u}) _⦋0⦌,
        IsPushoutSquare (lift (lift (fst (Δ[1] : SSet.{u}) Δ[1]) (SSet.const p)) (snd _ _) ≫ Hγ.h)) := by
  let P : SSet.{u} := (pointedObjects C : SSet.{u})
  have : P.Quasicategory := inferInstance
  obtain ⟨i_P, Hγ, hi_P, hi_P₀, hHγ_1⟩ := exists_freePointing_counit_homotopy_data hC_final η_f hη_f
  refine ⟨i_P, Hγ, hi_P, hi_P₀, fun p => ?_⟩
  let σ_P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ P :=
    lift (lift (fst _ _) (SSet.const p)) (snd _ _) ≫ Hγ.h
  refine isPushoutSquare_freePointing_counit_square hfin hC_final hη_f p σ_P ?_ ?_ ?_ ?_
  · dsimp only [σ_P, squareTopEdge]
    have h1 : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
        lift (lift (fst _ _) (SSet.const p)) (snd _ _) =
        lift (𝟙 Δ[1]) (SSet.const p) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      · simp [SSet.ι₀]
    rw [← Category.assoc, h1, Category.assoc, Hγ.h₀, ← Category.assoc]
    exact congrArg (· ≫ f) (LocalEquivalences.functionSpaceVertexEquiv_symm_app
      (pointedObjects C).ι p).symm
  · have h1 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 0 1) ≫ σ_P =
        SSet.const (X := (Δ[0] : SSet.{u})) ((i_P ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) P).app (op ⦋0⦌) p) := by
      dsimp only [σ_P]
      have h2 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 0 1) ≫
          lift (lift (fst _ _) (SSet.const p)) (snd _ _) =
          SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0, p) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.ι₁, SSet.const_comp]; rfl)
        · simp [SSet.ι₁]; rfl
      rw [← Category.assoc, h2, Category.assoc, Hγ.h₁]
      have h3 : SSet.const (X := (Δ[0] : SSet.{u})) ((stdSimplex.obj₀Equiv.symm (0 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) =
          SSet.const (X := (Δ[0] : SSet.{u})) p ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 P) := by
        apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.comp_const]; rfl)
      rw [h3, Category.assoc, ← comp_evalAtVertex, SSet.const_comp]
    have h1' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ P =>
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
    exact (by simpa [SSet.const_comp] using h1' : σ_P.app (op ⦋0⦌) (squareShapeVertex 0 1) = _) ▸ hi_P₀ p
  · have h1 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 1 1) ≫ σ_P =
        SSet.const (X := (Δ[0] : SSet.{u})) p := by
      dsimp only [σ_P]
      have h2 : SSet.const (X := (Δ[0] : SSet.{u})) (squareShapeVertex 1 1) ≫
          lift (lift (fst _ _) (SSet.const p)) (snd _ _) =
          SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 1, p) ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.ι₁, SSet.const_comp]; rfl)
        · simp [SSet.ι₁]; rfl
      rw [← Category.assoc, h2, Category.assoc, Hγ.h₁]
      have h3 : SSet.const (X := (Δ[0] : SSet.{u})) ((stdSimplex.obj₀Equiv.symm (1 : Fin 2), p) : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌) =
          SSet.const (X := (Δ[0] : SSet.{u})) p ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 P) := by
        apply CartesianMonoidalCategory.hom_ext <;> (simp [SSet.comp_const]; rfl)
      rw [h3, Category.assoc, ← comp_evalAtVertex, hi_P, Category.comp_id]
    have h1' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ P =>
      k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1
    simpa [SSet.const_comp] using h1'
  · obtain ⟨h1, h2, hγ1⟩ := hHγ_1 p
    let v1p : ((Δ[1] : SSet.{u}) ⊗ P) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm (1 : Fin 2), p)
    have hr_eq : lift (SSet.const v1p) (𝟙 Δ[1]) ≫ Hγ.h = squareRightEdge σ_P := by
      dsimp only [σ_P, squareRightEdge]
      rw [← Category.assoc]
      refine congrArg (· ≫ Hγ.h) ?_
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [v1p, SSet.comp_const]; rfl
        · simp [v1p, SSet.comp_const]; rfl
      · dsimp only [P]; simp
    have hrep_Hγ : Represents (lift (SSet.const v1p) (𝟙 Δ[1]) ≫ Hγ.h)
        (natTransComponent (natTransHom Hγ) v1p) :=
      ⟨SliceClassification.homEdge Hγ v1p, SliceClassification.homEdge_yoneda Hγ v1p,
        (natTransComponent_natTransHom Hγ v1p).symm⟩
    have ha_eq : (uncurry (pointedObjects C).ι ≫ f).app (op ⦋0⦌) v1p =
        σ_P.app (op ⦋0⦌) (squareShapeVertex 1 0) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr_eq (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      have hl : (lift (SSet.const v1p) (𝟙 Δ[1]) ≫ Hγ.h).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) =
          (uncurry (pointedObjects C).ι ≫ f).app (op ⦋0⦌) v1p := by
        have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const v1p) (𝟙 Δ[1]) ≫ Hγ.h =
            SSet.const ((uncurry (pointedObjects C).ι ≫ f).app (op ⦋0⦌) v1p) := by
          have hs : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const v1p) (𝟙 Δ[1]) = SSet.const v1p ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
          rw [← Category.assoc, hs, Category.assoc, Hγ.h₀, SSet.const_comp]
        have h0' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ P =>
          k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h0
        simpa [SSet.const_comp] using h0'
      exact hl.symm.trans h
    have hb_eq : (uncurry i_P).app (op ⦋0⦌) v1p =
        σ_P.app (op ⦋0⦌) (squareShapeVertex 1 1) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr_eq (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 1)
      have hl : (lift (SSet.const v1p) (𝟙 Δ[1]) ≫ Hγ.h).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 1) = (uncurry i_P).app (op ⦋0⦌) v1p := by
        have h1' : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
            lift (SSet.const v1p) (𝟙 Δ[1]) ≫ Hγ.h =
            SSet.const ((uncurry i_P).app (op ⦋0⦌) v1p) := by
          have hs : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
              lift (SSet.const v1p) (𝟙 Δ[1]) = SSet.const v1p ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
          rw [← Category.assoc, hs, Category.assoc, Hγ.h₁, SSet.const_comp]
        have h1'' := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ P =>
          k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h1'
        simpa [SSet.const_comp] using h1''
      exact hl.symm.trans h
    exact represents_cast hr_eq ha_eq hb_eq (by
      rw [hγ1]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]) hrep_Hγ

end HigherAlgebra.Spectra
