module

public import HigherAlgebra.Limits.ColimitsOfShape
public import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter4.CofinalFirstVertex
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter5.PresheafSimplicialResolutionIndex
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter6.FiniteLimitColimitRelations
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Finite colimits from finite coproducts and geometric realizations

Let `C` be a quasicategory with finite coproducts and geometric realizations. Then `C` has all
finite colimits (`hasColimitsOfShape_of_finite`). A functor out of `C` that preserves finite
coproducts and geometric realizations is right exact (`isRightExact_of_preserves`).

A finite simplicial set receives a cofinal map from the nerve of a finite poset, and so from the
opposite category of simplices `J` of a simplicial set `L` with finitely many simplices in each
degree. We push a diagram on `J` forward along the projection to the opposite simplex category. The
pushforward is a left Kan extension on the collage of the projection. Its value in degree `n` is a
coproduct over the finite set of maps `Δ[n] ⟶ L`, because these maps are cofinal in the comma
category. The colimit of the original diagram is the geometric realization of the pushforward,
because the simplex category is cofinal in the collage.
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet HigherToposTheory
open PointwiseKanExtension OrdinaryCorrespondence CategoryOfSimplices PresheafSimplicialResolution
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

noncomputable section

/-! ### Cones -/

/-- The right cone on `K`. -/
abbrev Cone (K : SSet.{u}) : SSet.{u} := simplicialJoin K Δ[0]

/-- Restriction of a cone along a map of shapes. -/
abbrev restrictCone {L K C : SSet.{u}} (v : L ⟶ K) (c : Cone K ⟶ C) : Cone L ⟶ C :=
  simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c

theorem isColimitDiagram_restrictCone_iff {L K C : SSet.{u}} [C.Quasicategory] {v : L ⟶ K}
    (hv : IsCofinal v) (c : Cone K ⟶ C) :
    IsColimitDiagram (restrictCone v c) ↔ IsColimitDiagram c :=
  (isColimitDiagram_restrict_iff hv c).symm

theorem inl_restrictCone {L K C : SSet.{u}} (v : L ⟶ K) (c : Cone K ⟶ C) :
    simplicialJoinInl L Δ[0] ≫ restrictCone v c = v ≫ simplicialJoinInl K Δ[0] ≫ c := by
  rw [restrictCone, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]

/-- A diagram has a colimit cone if its restriction along a cofinal map has one. -/
theorem exists_isColimitDiagram_of_isCofinal {L K C : SSet.{u}} [C.Quasicategory] {v : L ⟶ K}
    (hv : IsCofinal v) (p : K ⟶ C) {c : Cone L ⟶ C} (hc : simplicialJoinInl L Δ[0] ≫ c = v ≫ p)
    (hc' : IsColimitDiagram c) :
    ∃ d : Cone K ⟶ C, simplicialJoinInl K Δ[0] ≫ d = p ∧ IsColimitDiagram d :=
  exists_colimitDiagram_of_cofinal_restriction hv p hc hc'

theorem restrictCone_comp {L K C D : SSet.{u}} (v : L ⟶ K) (c : Cone K ⟶ C) (F : C ⟶ D) :
    restrictCone v (c ≫ F) = restrictCone v c ≫ F :=
  (Category.assoc _ _ _).symm

/-! ### Absolute left Kan extensions -/

theorem isRelativeColimitDiagram_terminal {K D : SSet.{u}} (c : Cone K ⟶ D) :
    PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from D) c ↔ IsColimitDiagram c := by
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_terminal_iff]

/-- `F` is the pointwise left Kan extension of `f` from the full subcategory on `P`. -/
abbrev IsLeftKan {B D : SSet.{u}} (P : ObjectProperty B.HomotopyCategory)
    (f : (fullSubcategory B P : SSet.{u}) ⟶ D) (F : B ⟶ D) : Prop :=
  IsPointwiseRelativeLeftKanExtension P f (terminal.from D) (terminal.from B) F

instance quasicategory_terminal : (⊤_ SSet.{u}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩

instance innerFibration_terminal (D : SSet.{u}) [D.Quasicategory] :
    InnerFibration (terminal.from D) :=
  (quasicategory_iff_innerFibration D).1 inferInstance

/-- The condition for a left Kan extension is only about the vertices outside of `P`. -/
theorem isLeftKan_of_outside {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D)
    (h : ∀ x : B _⦋0⦌, ¬ P (vertexAt x 0) → IsColimitDiagram (inducedCommaCone P F x)) :
    IsLeftKan P ((fullSubcategory B P).ι ≫ F) F := by
  refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ ?_⟩
  by_cases hx : P (vertexAt x 0)
  · exact isRelativeColimitDiagram_inducedCommaCone_of_included (p := terminal.from D) F x hx
  · exact (isRelativeColimitDiagram_terminal _).2 (h x hx)

theorem exists_isLeftKan {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (f : (fullSubcategory B P : SSet.{u}) ⟶ D)
    (h : ∀ x : B _⦋0⦌, ¬ P (vertexAt x 0) → ∃ c : Cone (commaLink P x) ⟶ D,
      simplicialJoinInl _ Δ[0] ≫ c =
        linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ f ∧
      IsColimitDiagram c) :
    ∃ F : B ⟶ D, IsLeftKan P f F := by
  have hp : categoricalFibrations (terminal.from D) :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  choose q hq hc using h
  obtain ⟨F, hF, _, hF'⟩ := exists_strictExtension_of_outsideRelativeCommaColimits P f
    (terminal.from D) (terminal.from B) hp (terminalIsTerminal.hom_ext _ _)
    (fun x ↦ q x.val x.property) (fun x ↦ ⟨hq _ _, terminalIsTerminal.hom_ext _ _,
      (isRelativeColimitDiagram_terminal _).2 (hc _ _)⟩)
  subst hF
  exact ⟨F, isLeftKan_of_outside P F fun x hx ↦ by rw [hF' ⟨x, hx⟩]; exact hc x hx⟩

/-- A cone on a left Kan extension is a colimit exactly when its restriction is one. -/
theorem IsLeftKan.isColimitDiagram_iff {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {f : (fullSubcategory B P : SSet.{u}) ⟶ D}
    {F : B ⟶ D} (hF : IsLeftKan P f F) (d : Cone B ⟶ D)
    (hd : simplicialJoinInl B Δ[0] ≫ d = F) :
    IsColimitDiagram d ↔
      IsColimitDiagram (restrictCone (fullSubcategory B P).ι d) := by
  rw [← isRelativeColimitDiagram_terminal_iff d, ← isRelativeColimitDiagram_terminal_iff]
  exact isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hF d hd

/-- A cone on the source of a left Kan extension extends to a cone on the whole diagram. -/
theorem IsLeftKan.exists_extendCone {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    {P : ObjectProperty B.HomotopyCategory} {f : (fullSubcategory B P : SSet.{u}) ⟶ D}
    {F : B ⟶ D} (hF : IsLeftKan P f F)
    (c : Cone (fullSubcategory B P : SSet.{u}) ⟶ D)
    (hc : simplicialJoinInl _ Δ[0] ≫ c = f) :
    ∃ d : Cone B ⟶ D,
      simplicialJoinInl B Δ[0] ≫ d = F ∧
      restrictCone (fullSubcategory B P).ι d = c := by
  let p := terminal.from D
  let i := (fullSubcategory B P).ι
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (i ≫ F) :=
    (simplicialUndercategoryHomEquiv (i ≫ F) Δ[0]).symm ⟨c, hc.trans hF.prefix_eq.symm⟩
  let z : (Δ[0] : SSet.{u}) ⟶ relativeSimplicialUndercategory i F p :=
    pullback.lift a ((isTerminalSimplicialUndercategory terminalIsTerminal _).from _)
      ((isTerminalSimplicialUndercategory terminalIsTerminal _).hom_ext _ _)
  let r := simplicialUndercategoryRelativeComparison i F p
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_relativeComparison_of_pointwiseRelativeLeftKanExtension hF)
  let w : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory F := z ≫ s
  have hw : w ≫ r = z := by rw [Category.assoc, hs, Category.comp_id]
  have hw' : w ≫ simplicialUndercategoryChange (r := i ≫ F) F i (𝟙 D) (by simp) = a := by
    rw [← simplicialUndercategoryRelativeComparison_fst, ← Category.assoc, hw, pullback.lift_fst]
  refine ⟨(simplicialUndercategoryHomEquiv F Δ[0] w).val,
    (simplicialUndercategoryHomEquiv F Δ[0] w).property, ?_⟩
  have h := simplicialUndercategoryHomEquiv_change (r := i ≫ F) F i (𝟙 D) (by simp) w
  rw [hw'] at h
  change simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫
    (simplicialUndercategoryHomEquiv F Δ[0] w).val = c
  simpa only [a, Equiv.apply_symm_apply, Category.comp_id] using h.symm

/-! ### The pushforward to simplicial objects -/

/-- The maps `Δ[n] ⟶ K`, as a discrete subcategory of the comma category in degree `n`. -/
def degreeLink (K : SSet.{u}) (n : ℕ) :
    nerve (Discrete ((Δ[n] : SSet.{u}) ⟶ K)) ⟶
      commaLink (sourceObjects (oppositeProjection K))
        (nerveVertex ((target (oppositeProjection K)).obj (degree n))) :=
  nerveMap (degreeFiber K n) ≫ (degreeLinkIso (oppositeProjection K) (degree n)).hom

theorem isCofinal_degreeLink (K : SSet.{u}) (n : ℕ) : IsCofinal (degreeLink K n) :=
  (isCofinal_degreeFiber K n).comp (isCofinal_of_isIso _)

/-- The vertices of the collage outside of the source are the degrees. -/
theorem exists_eq_degree (K : SSet.{u})
    (x : (nerve (Collage (represented (oppositeProjection K)))) _⦋0⦌)
    (hx : ¬ sourceObjects (oppositeProjection K) (vertexAt x 0)) :
    ∃ n : ℕ, x = nerveVertex ((target (oppositeProjection K)).obj (degree n)) := by
  obtain ⟨y, rfl⟩ := nerveVertex_surjective x
  rcases y with a | ⟨⟨⟨⟨n⟩⟩⟩⟩
  · exact (hx ⟨a, rfl⟩).elim
  · exact ⟨n, rfl⟩

section
variable {K C : SSet.{u}} [C.Quasicategory] [∀ n : ℕ, Finite ((Δ[n] : SSet.{u}) ⟶ K)]
  (hC : ∀ (J : Type u) [Finite J], HasColimitsOfShape (nerve (Discrete J)) C)

include hC

theorem exists_pushforward (g : nerve (CategoryOfSimplices K)ᵒᵖ ⟶ C) :
    ∃ H : nerve (Collage (represented (oppositeProjection K))) ⟶ C, IsLeftKan
      (sourceObjects (oppositeProjection K)) ((sourceIso (oppositeProjection K)).inv ≫ g) H := by
  apply exists_isLeftKan
  intro x hx
  obtain ⟨n, rfl⟩ := exists_eq_degree K x hx
  obtain ⟨c, hc, hc'⟩ := hC ((Δ[n] : SSet.{u}) ⟶ K) (degreeLink K n ≫
    linkProjection (fullSubcategory _ (sourceObjects (oppositeProjection K))).ι
      (SSet.yonedaEquiv.symm (nerveVertex ((target (oppositeProjection K)).obj (degree n)))) ≫
      (sourceIso (oppositeProjection K)).inv ≫ g)
  exact exists_isColimitDiagram_of_isCofinal (isCofinal_degreeLink K n) _ hc hc'

theorem hasColimitsOfShape_categoryOfSimplices
    (hr : HasColimitsOfShape simplicialObjectShape C) :
    HasColimitsOfShape (nerve (CategoryOfSimplices K)ᵒᵖ) C := by
  intro g
  let F := oppositeProjection K
  obtain ⟨H, hH⟩ := exists_pushforward hC g
  obtain ⟨c, hc, hc'⟩ := hr (nerveMap (target F) ≫ H)
  obtain ⟨d, hd, hd'⟩ := exists_isColimitDiagram_of_isCofinal (isCofinal_target F) H hc hc'
  refine ⟨restrictCone (sourceIso F).hom (restrictCone (fullSubcategory _ _).ι d), ?_, ?_⟩
  · rw [inl_restrictCone, inl_restrictCone, hd, hH.prefix_eq, Iso.hom_inv_id_assoc]
  · exact (isColimitDiagram_restrictCone_iff (isCofinal_of_isIso _) _).2
      ((hH.isColimitDiagram_iff d hd).1 hd')

theorem preservesColimitsOfShape_categoryOfSimplices {D : SSet.{u}} [D.Quasicategory] (G : C ⟶ D)
    (hG : ∀ (J : Type u) [Finite J], PreservesColimitsOfShape (nerve (Discrete J)) G)
    (hG' : PreservesColimitsOfShape simplicialObjectShape G) :
    PreservesColimitsOfShape (nerve (CategoryOfSimplices K)ᵒᵖ) G := by
  intro c hc
  let F := oppositeProjection K
  obtain ⟨H, hH⟩ := exists_pushforward hC (simplicialJoinInl _ Δ[0] ≫ c)
  let c' := restrictCone (sourceIso F).inv c
  have hc' : IsColimitDiagram c' :=
    (isColimitDiagram_restrictCone_iff (isCofinal_of_isIso _) _).2 hc
  obtain ⟨d, hd, hd'⟩ := hH.exists_extendCone c' (inl_restrictCone _ _)
  have hdc : IsColimitDiagram d := (hH.isColimitDiagram_iff d hd).2 (by rw [hd']; exact hc')
  have hK : IsLeftKan (sourceObjects F) ((fullSubcategory _ (sourceObjects F)).ι ≫ H ≫ G)
      (H ≫ G) := by
    apply isLeftKan_of_outside
    intro x hx
    obtain ⟨n, rfl⟩ := exists_eq_degree K x hx
    apply (isColimitDiagram_restrictCone_iff (isCofinal_degreeLink K n) _).1
    rw [inducedCommaCone, ← Category.assoc, restrictCone_comp]
    exact hG ((Δ[n] : SSet.{u}) ⟶ K) _
      ((isColimitDiagram_restrictCone_iff (isCofinal_degreeLink K n) _).2
        ((isRelativeColimitDiagram_terminal _).1 (hH.pointwise _)))
  have hdG : IsColimitDiagram (d ≫ G) := by
    apply (isColimitDiagram_restrictCone_iff (isCofinal_target F) _).1
    rw [restrictCone_comp]
    exact hG' _ ((isColimitDiagram_restrictCone_iff (isCofinal_target F) _).2 hdc)
  have h := (hK.isColimitDiagram_iff (d ≫ G) (by rw [← Category.assoc, hd])).1 hdG
  rw [restrictCone_comp, hd', ← restrictCone_comp] at h
  exact (isColimitDiagram_restrictCone_iff (isCofinal_of_isIso (sourceIso F).inv) _).1 h

end

/-! ### Finite shapes -/

theorem exists_isCofinal_categoryOfSimplices (K : SSet.{u}) [K.Finite] :
    ∃ (L : SSet.{u}) (_ : ∀ n : ℕ, Finite ((Δ[n] : SSet.{u}) ⟶ L))
      (v : nerve (CategoryOfSimplices L)ᵒᵖ ⟶ K), IsCofinal v := by
  obtain ⟨P, _, _, _, t, ht⟩ := exists_isCofinal_nerve_finite_poset K
  refine ⟨nerve P, fun n ↦ ?_, nerveMap (simplexCategoryFirstVertex P) ≫ t,
    (isCofinal_nerveMap_simplexCategoryFirstVertex P).comp ht⟩
  have : Finite (ComposableArrows P n) :=
    Finite.of_injective (fun a : ComposableArrows P n ↦ a.obj) (fun a b h ↦
      CategoryTheory.Functor.ext (congrFun h) (fun _ _ _ ↦ Subsingleton.elim _ _))
  exact Finite.of_equiv (ComposableArrows P n) (SSet.yonedaEquiv (X := nerve P) (n := ⦋n⦌)).symm

/-- A quasicategory with finite coproducts and geometric realizations has all finite colimits. -/
public theorem hasColimitsOfShape_of_finite {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (J : Type u) [Finite J], HasColimitsOfShape (nerve (Discrete J)) C)
    (hr : HasColimitsOfShape simplicialObjectShape C) (K : SSet.{u}) [K.Finite] :
    HasColimitsOfShape K C := by
  intro p
  obtain ⟨L, _, v, hv⟩ := exists_isCofinal_categoryOfSimplices K
  obtain ⟨c, hc, hc'⟩ := hasColimitsOfShape_categoryOfSimplices (K := L) hC hr (v ≫ p)
  exact exists_isColimitDiagram_of_isCofinal hv p hc hc'

/-- Let `C` be a quasicategory with finite coproducts. A functor out of `C` that preserves finite
coproducts and geometric realizations preserves all finite colimits. -/
public theorem preservesColimitsOfShape_of_finite {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (F : C ⟶ D)
    (hC : ∀ (J : Type u) [Finite J], HasColimitsOfShape (nerve (Discrete J)) C)
    (h : ∀ (J : Type u) [Finite J], PreservesColimitsOfShape (nerve (Discrete J)) F)
    (h' : PreservesColimitsOfShape simplicialObjectShape F) (K : SSet.{u}) [K.Finite] :
    PreservesColimitsOfShape K F := by
  intro c hc
  obtain ⟨L, _, v, hv⟩ := exists_isCofinal_categoryOfSimplices K
  apply (isColimitDiagram_restrictCone_iff hv _).1
  rw [restrictCone_comp]
  exact preservesColimitsOfShape_categoryOfSimplices (K := L) hC F h h' _
    ((isColimitDiagram_restrictCone_iff hv _).2 hc)

/-- The nerve of a finite discrete category is a finite simplicial set. -/
public instance finite_nerve_discrete (J : Type u) [Finite J] : (nerve (Discrete J)).Finite :=
  SSet.finite_of_iso (discreteNerveIsoCoproduct J).symm

/-- Let `C` be a quasicategory with finite coproducts and geometric realizations. A functor that
preserves finite coproducts and geometric realizations is right exact. -/
public theorem isRightExact_of_preserves {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (hC : ∀ (J : Type u) [Finite J], HasColimitsOfShape (nerve (Discrete J)) C)
    (hr : HasColimitsOfShape simplicialObjectShape C)
    (h : ∀ (J : Type u) [Finite J], PreservesColimitsOfShape (nerve (Discrete J)) F)
    (h' : PreservesColimitsOfShape simplicialObjectShape F) : IsRightExact F := by
  refine (isRightExact_iff_preservesFiniteColimits
    ((FiniteLimitColimit.isKappaClosed_aleph0_iff_admitsFiniteColimits C).2
      (hasColimitsOfShape_of_finite hC hr)) F).2 fun K _ c hc ↦ ?_
  exact preservesColimitsOfShape_of_finite F hC h h' K c hc

end

end HigherAlgebra.Limits
