module

public import HigherAlgebra.FilteredObjects.SkeletalExtension
import HigherAlgebra.Limits.RightKanExtensionArrow

/-!
# Simplicial objects as functors which are constant in the first direction

Consider the pairs `(n, [m])` with `0 ≤ m ≤ n` and the projection to the opposite of the simplex
category. Restriction along the projection identifies the simplicial objects of a quasicategory with
the functors on the pairs which are constant in the first direction
(`categoricalEquivalences_simplicialToConstant`).

In the proof we add pairs `(∞, [m])` for all `m ≥ 0`. A functor on the larger category is constant
in the first direction if and only if it is a right Kan extension of its restriction to the pairs
`(∞, [m])`, because every arrow from `(n, [k])` to such a pair factors uniquely through
`(∞, [k])`. It is also constant if and only if its restriction to the pairs with finite `n` is
constant and it is a left Kan extension of this restriction: the value at `(∞, [m])` is a colimit
over the numbers `n ≥ m`, and this ordered set has a least element. So both restrictions are trivial
Kan fibrations.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite HigherToposTheory SSet
open HigherAlgebra.Limits HigherAlgebra.Nerve HigherAlgebra.Quasicategory
open HigherToposTheory.FiniteLimitColimit (functorSubcategory)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.FilteredObjects

/-- The projection from the pairs `(n, [m])` to the opposite of the simplex category. -/
abbrev toSimplex : nonemptyPairs.FullSubcategory ⥤ SimplexCategoryᵒᵖ :=
  nonemptyPairs.ι ⋙ CategoryTheory.Prod.snd _ _

/-! ### The pairs with infinite first component -/

private abbrev extendedPairs : ObjectProperty (WithTop ℕ × SimplexCategoryᵒᵖ) :=
  fun a ↦ ((a.2.unop.len : ℕ) : WithTop ℕ) ≤ a.1

private abbrev E : Type := extendedPairs.FullSubcategory

private def coeFunctor : ℕ ⥤ WithTop ℕ :=
  Monotone.functor (f := fun n ↦ (n : WithTop ℕ)) fun _ _ h ↦ WithTop.coe_le_coe.2 h

private def finiteInclusion : nonemptyPairs.FullSubcategory ⥤ E :=
  extendedPairs.lift (nonemptyPairs.ι ⋙ coeFunctor.prod (𝟭 _)) fun a ↦
    WithTop.coe_le_coe.2 a.property

private def topInclusion : SimplexCategoryᵒᵖ ⥤ E :=
  extendedPairs.lift (Functor.prod' ((Functor.const _).obj ⊤) (𝟭 _)) fun _ ↦ le_top

private def projection : E ⥤ SimplexCategoryᵒᵖ := extendedPairs.ι ⋙ CategoryTheory.Prod.snd _ _

private theorem hom_ext {x y : E} {f g : x ⟶ y} (h : f.hom.2 = g.hom.2) : f = g :=
  ObjectProperty.hom_ext _ (Prod.ext (Subsingleton.elim _ _) h)

private theorem isFullInclusion_finiteInclusion :
    IsFullInclusion (smallFunctor.{u} finiteInclusion) (smallProperty fun a : E ↦ a.obj.1 ≠ ⊤) := by
  have : finiteInclusion.Full := ⟨fun f ↦ ⟨ObjectProperty.homMk
    (homOfLE (WithTop.coe_le_coe.1 (leOfHom f.hom.1)), f.hom.2), hom_ext rfl⟩⟩
  have : finiteInclusion.Faithful := ⟨fun h ↦ ObjectProperty.hom_ext _
    (Prod.ext (Subsingleton.elim _ _) (congrArg (fun z ↦ z.hom.2) h))⟩
  refine isFullInclusion_smallFunctor (fun x y e ↦ ?_) fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨⟨n, a⟩, h⟩ := x
    obtain ⟨⟨m, b⟩, h'⟩ := y
    obtain rfl : n = m := WithTop.coe_injective (congrArg (fun z ↦ z.obj.1) e)
    obtain rfl : a = b := congrArg (fun z ↦ z.obj.2) e
    rfl
  · obtain ⟨⟨n, a⟩, h⟩ := x
    cases n with
    | top => exact absurd rfl hx
    | coe n => exact ⟨⟨(n, a), WithTop.coe_le_coe.1 h⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    exact WithTop.coe_ne_top

private theorem isFullInclusion_topInclusion :
    IsFullInclusion (smallFunctor.{u} topInclusion) (smallProperty fun a : E ↦ a.obj.1 = ⊤) := by
  have : topInclusion.Full := ⟨fun f ↦ ⟨f.hom.2, hom_ext rfl⟩⟩
  have : topInclusion.Faithful := ⟨fun h ↦ congrArg (fun z ↦ z.hom.2) h⟩
  refine isFullInclusion_smallFunctor (fun x y e ↦ congrArg (fun z ↦ z.obj.2) e) fun x ↦
    ⟨fun hx ↦ ?_, by rintro ⟨a, rfl⟩; rfl⟩
  obtain ⟨⟨n, a⟩, h⟩ := x
  obtain rfl : n = ⊤ := hx
  exact ⟨a, rfl⟩

/-- The arrow in the first direction. -/
private abbrev arrow {n n' : WithTop ℕ} {a : SimplexCategoryᵒᵖ} (h : n ≤ n')
    (q : extendedPairs (n, a)) (q' : extendedPairs (n', a)) :
    (⟨(n, a), q⟩ : E) ⟶ ⟨(n', a), q'⟩ :=
  ObjectProperty.homMk (homOfLE h, 𝟙 a)

private theorem arrow_refl {n : WithTop ℕ} {a : SimplexCategoryᵒᵖ} (h : n ≤ n) (q) :
    arrow (a := a) h q q = 𝟙 _ := hom_ext rfl

variable {C : SSet.{u}}

/-- A functor on the larger category is constant in the first direction. -/
private def IsConstantExt (F : smallNerve.{u} E ⟶ C) : Prop :=
  ∀ (n n' : WithTop ℕ) (a : SimplexCategoryᵒᵖ) (h : n ≤ n') (q) (q'),
    IsIso (smallHom F (arrow (a := a) h q q'))

private theorem isIso_smallHom {J : Type} [SmallCategory J] (F : smallNerve.{u} J ⟶ C) {a b : J}
    (f : a ⟶ b) [IsIso f] : IsIso (smallHom F f) := by
  have : IsIso (AsSmall.up.map f : (AsSmall.up.obj a : AsSmall.{u} J) ⟶ AsSmall.up.obj b) :=
    inferInstance
  exact inferInstanceAs (IsIso ((homotopyDiagram F).map _))

variable [C.Quasicategory]

/-! ### The restriction to the infinite pairs -/

/-- The arrow from `(n, a)` to `(∞, a)`. -/
private abbrev arrowToTop (x : E) :
    StructuredArrow (AsSmall.up.obj x) (smallFunctor.{u} topInclusion) :=
  .mk (Y := AsSmall.up.obj x.obj.2) (AsSmall.up.map (arrow le_top x.property le_top))

private theorem existsUnique_toTop (x : E) (y : AsSmall.{u} E)
    (hy : objectsOf (smallProperty fun a : E ↦ a.obj.1 = ⊤) y) (f : AsSmall.up.obj x ⟶ y) :
    ∃! g : (smallFunctor topInclusion).obj (arrowToTop x).right ⟶ y,
      (arrowToTop x).hom ≫ g = f := by
  obtain ⟨⟨⟨n, a⟩, h⟩⟩ := y
  obtain rfl : n = ⊤ := hy
  refine ⟨⟨ObjectProperty.homMk (𝟙 _, f.down.hom.2)⟩, ULift.ext (hom_ext (Category.id_comp _)),
    fun g hg ↦ ULift.ext (hom_ext ?_)⟩
  exact (Category.id_comp _).symm.trans (congrArg (fun z ↦ (ULift.down z).hom.2) hg)

private theorem isConstantExt_iff_right (F : smallNerve.{u} E ⟶ C) :
    IsConstantExt F ↔ IsPointwiseRightKan (smallProperty fun a : E ↦ a.obj.1 = ⊤) F := by
  have key (x : E) := isLimitDiagram_inducedRightCommaCone_iff_isIso
    isFullInclusion_topInclusion.property (arrowToTop x) (existsUnique_toTop x) F
  rw [isPointwiseRightKan_iff_forall]
  refine ⟨fun h ⟨x⟩ _ ↦ (key x).2 (h _ _ _ _ _ _), fun h n n' a hn q q' ↦ ?_⟩
  have h' (n q) : IsIso (smallHom F (arrow (a := a) (n := n) (n' := ⊤) le_top q le_top)) := by
    by_cases hn : n = ⊤
    · subst hn
      rw [arrow_refl]
      exact isIso_smallHom F _
    · exact (key ⟨(n, a), q⟩).1 (h _ hn)
  have h₁ := h' n q
  have h₂ := h' n' q'
  rw [show arrow (a := a) le_top q le_top = arrow hn q q' ≫ arrow le_top q' le_top from
    hom_ext (Category.id_comp _).symm, smallHom_comp] at h₁
  exact IsIso.of_isIso_comp_right _ (smallHom F (arrow (a := a) (n' := ⊤) le_top q' le_top))

/-! ### The restriction to the finite pairs -/

/-- The arrows from `(n, a)` to `(∞, a)` for the numbers `n` which are large enough. -/
private abbrev toTopArrows (a : SimplexCategoryᵒᵖ) : AsSmall.{u} {n : ℕ // a.unop.len ≤ n} ⥤
    CostructuredArrow (smallFunctor.{u} finiteInclusion)
      (AsSmall.up.obj (⟨(⊤, a), le_top⟩ : E)) where
  obj n := .mk (Y := AsSmall.up.obj (⟨((ULift.down n).1, a), (ULift.down n).2⟩ :
      nonemptyPairs.FullSubcategory))
    (AsSmall.up.map (arrow le_top (WithTop.coe_le_coe.2 (ULift.down n).2) le_top))
  map f := CostructuredArrow.homMk
    ⟨ObjectProperty.homMk (homOfLE (leOfHom (ULift.down f)), 𝟙 a)⟩
    (ULift.ext (hom_ext (Category.id_comp _)))
  map_id _ := rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (ULift.ext (ObjectProperty.hom_ext _
    (Prod.ext (Subsingleton.elim _ _) (Category.id_comp _).symm)))

private theorem hasInitialFactorizations_toTopArrows (a : SimplexCategoryᵒᵖ) :
    HasInitialFactorizations (smallProperty fun a : E ↦ a.obj.1 ≠ ⊤) (toTopArrows.{u} a) := by
  rintro ⟨⟨⟨n, b⟩, h⟩⟩ hn f
  cases n with
  | top => exact absurd rfl hn
  | coe n =>
    refine ⟨⟨⟨max n a.unop.len, le_max_right _ _⟩⟩,
      ⟨ObjectProperty.homMk (homOfLE (WithTop.coe_le_coe.2 (le_max_left _ _)), f.down.hom.2)⟩,
      ULift.ext (hom_ext (Category.comp_id _)), fun t g hg ↦ ⟨⟨homOfLE (max_le
        (WithTop.coe_le_coe.1 (leOfHom g.down.hom.1)) (ULift.down t).2)⟩,
        ULift.ext (hom_ext ((Category.comp_id _).trans ?_)),
        fun _ _ ↦ ULift.ext (Subsingleton.elim _ _)⟩⟩
    exact (congrArg (fun z ↦ (ULift.down z).hom.2) hg).symm.trans (Category.comp_id _)

private theorem isWeaklyContractible_ge (a : ℕ) :
    IsWeaklyContractible (nerve (AsSmall.{u} {n : ℕ // a ≤ n})) :=
  isWeaklyContractible_nerve_of_isInitial (c := ⟨⟨a, le_rfl⟩⟩)
    (IsInitial.ofUniqueHom (fun t ↦ ⟨homOfLE (ULift.down t).2⟩) fun _ _ ↦
      ULift.ext (Subsingleton.elim _ _))

omit [C.Quasicategory] in
private theorem isIso_toTopArrows {F : smallNerve.{u} nonemptyPairs.FullSubcategory ⟶ C}
    (hF : IsConstant F) (a : SimplexCategoryᵒᵖ) {s t : AsSmall.{u} {n : ℕ // a.unop.len ≤ n}}
    (f : s ⟶ t) : IsIso ((homotopyDiagram F).map ((toTopArrows a).map f).left) := by
  obtain ⟨⟨a⟩⟩ := a
  exact hF a (ULift.down s).1 (ULift.down t).1 (ULift.down s).2 (leOfHom (ULift.down f))

private theorem isConstantExt_iff_left (F : smallNerve.{u} E ⟶ C) :
    IsConstantExt F ↔ IsPointwiseLeftKan (smallProperty fun a : E ↦ a.obj.1 ≠ ⊤) F ∧
      IsConstant (smallNerveMap finiteInclusion ≫ F) := by
  have key (h : IsConstant (smallNerveMap finiteInclusion ≫ F)) (a) :
      IsColimitDiagram (inducedCommaCone (smallProperty fun a : E ↦ a.obj.1 ≠ ⊤) F
        (nerveVertex (AsSmall.up.obj ⟨(⊤, a), le_top⟩))) ↔
      ∀ (n : ℕ) (hn : a.unop.len ≤ n), IsIso (smallHom F
        (arrow (a := a) (n := n) (n' := ⊤) le_top (WithTop.coe_le_coe.2 hn) le_top)) := by
    rw [isColimitDiagram_inducedCommaCone_iff isFullInclusion_finiteInclusion.property
      (hasInitialFactorizations_toTopArrows a), isColimitDiagram_costructuredCone_comp_iff
        (isWeaklyContractible_ge _) _ F fun s t f ↦
          (isIso_homotopyDiagram_nerveMap_comp_iff _ F _).1 (isIso_toTopArrows h a f)]
    exact ⟨fun h n hn ↦ h ⟨⟨n, hn⟩⟩, fun h t ↦ h (ULift.down t).1 (ULift.down t).2⟩
  rw [isPointwiseLeftKan_iff_forall]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ n n' a hn q q' ↦ ?_⟩
  · have h' : IsConstant (smallNerveMap finiteInclusion ≫ F) := fun k m n hkm hmn ↦
      (isIso_smallHom_smallNerveMap_comp_iff _ F _).2 (h _ _ _ (WithTop.coe_le_coe.2 hmn) _ _)
    refine ⟨?_, h'⟩
    rintro ⟨⟨⟨n, a⟩, q⟩⟩ hd
    obtain rfl : n = ⊤ := not_not.1 hd
    exact (key h' a).2 fun n hn ↦ h _ _ _ _ _ _
  · cases n' with
    | top =>
      cases n with
      | top =>
        rw [arrow_refl]
        exact isIso_smallHom F _
      | coe n => exact (key h₂ a).1 (h₁ _ (not_not.2 rfl)) n (WithTop.coe_le_coe.1 q)
    | coe n' =>
      cases n with
      | top => exact absurd hn (by simp)
      | coe n =>
        obtain ⟨⟨a⟩⟩ := a
        exact (isIso_smallHom_smallNerveMap_comp_iff finiteInclusion F _).1
          (h₂ a n n' (WithTop.coe_le_coe.1 q) (WithTop.coe_le_coe.1 hn))

/-! ### The two restrictions -/

private theorem trivialKanFibrations_restrict_top :
    trivialKanFibrations (restrictFunctors (C := C) (R := IsConstantExt) (R' := fun _ ↦ True)
      (smallNerveMap.{u} topInclusion) fun _ _ ↦ trivial) :=
  isFullInclusion_topInclusion.trivialKanFibrations_restrictFunctors_right
    (fun F ↦ (isConstantExt_iff_right F).trans (and_iff_left trivial).symm)
    fun F _ ⟨x⟩ _ ↦ .of_arrow (arrowToTop x) (existsUnique_toTop x) F

private theorem trivialKanFibrations_restrict_finite :
    trivialKanFibrations (restrictFunctors (C := C) (R := IsConstantExt) (R' := IsConstant)
      (smallNerveMap.{u} finiteInclusion) fun F hF ↦ ((isConstantExt_iff_left F).1 hF).2) :=
  isFullInclusion_finiteInclusion.trivialKanFibrations_restrictFunctors isConstantExt_iff_left
    fun F hF d hd ↦ by
      obtain ⟨⟨⟨n, a⟩, q⟩⟩ := d
      obtain rfl : n = ⊤ := not_not.1 hd
      exact .of_isWeaklyContractible (isWeaklyContractible_ge _)
        (hasInitialFactorizations_toTopArrows a) fun _ _ ↦ isIso_toTopArrows hF a

/-! ### Restriction along the projection -/

omit [C.Quasicategory] in
private theorem isConstantExt_projection (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) :
    IsConstantExt (smallNerveMap projection ≫ X) := fun _ _ a _ _ _ ↦
  (isIso_smallHom_smallNerveMap_comp_iff projection X _).2 (isIso_smallHom X (𝟙 a))

omit [C.Quasicategory] in
/-- The composite of a simplicial object with the projection is constant in the first direction. -/
theorem isConstant_toSimplex (X : smallNerve.{u} SimplexCategoryᵒᵖ ⟶ C) :
    IsConstant (smallNerveMap toSimplex ≫ X) := fun k _ _ _ _ ↦
  (isIso_smallHom_smallNerveMap_comp_iff toSimplex X _).2 (isIso_smallHom X (𝟙 (op ⦋k⦌)))

variable (C) in
/-- Restriction along the projection from the pairs `(n, [m])` to the opposite of the simplex
category. -/
noncomputable def simplicialToConstant :
    (ihom (smallNerve.{u} SimplexCategoryᵒᵖ)).obj C ⟶ (constantFunctors C : SSet.{u}) :=
  liftFunctors ((pre (smallNerveMap toSimplex)).app C) fun x ↦ by
    rw [functionSpaceVertexEquiv_symm_pre]
    exact isConstant_toSimplex _

omit [C.Quasicategory] in
/-- The map `simplicialToConstant` followed by the inclusion is the restriction. -/
@[reassoc (attr := simp)]
theorem simplicialToConstant_ι : simplicialToConstant C ≫ (constantFunctors C).ι =
    (pre (smallNerveMap.{u} toSimplex)).app C :=
  liftFunctors_ι _ _

private theorem categoricalEquivalences_of_trivialKanFibrations {A B : SSet.{u}} {f : A ⟶ B}
    (hf : trivialKanFibrations f) : categoricalEquivalences f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
  exact categoricalEquivalence_of_rlp_monomorphisms hf

/-- Restriction along the projection is a categorical equivalence from the simplicial objects of a
quasicategory to the functors on the pairs `(n, [m])` which are constant in the first direction. -/
theorem categoricalEquivalences_simplicialToConstant :
    categoricalEquivalences (simplicialToConstant C) := by
  let s := liftFunctors (R := IsConstantExt) ((pre (smallNerveMap.{u} projection)).app C)
    fun x ↦ by
      rw [functionSpaceVertexEquiv_symm_pre]
      exact isConstantExt_projection _
  let r := restrictFunctors (C := C) (R := IsConstantExt) (R' := fun _ ↦ True)
    (smallNerveMap.{u} topInclusion) (fun _ _ ↦ trivial) ≫ (functorSubcategory _ C _).ι
  have := isIso_functorSubcategory_ι (K := smallNerve.{u} SimplexCategoryᵒᵖ) (C := C)
    (R := fun _ ↦ True) fun _ ↦ trivial
  have hr : categoricalEquivalences r := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_of_trivialKanFibrations trivialKanFibrations_restrict_top)
    (categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations.of_isIso _))
  have hsr : s ≫ r = 𝟙 _ := by
    dsimp only [s, r]
    rw [restrictFunctors_ι, liftFunctors_ι_assoc, ← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun f ↦ NatTrans.app f C) (pre_id _)
  have hs : categoricalEquivalences s := categoricalEquivalences.of_postcomp s r hr (by
    rw [hsr]
    exact categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations.of_isIso _))
  have h : simplicialToConstant C = s ≫ restrictFunctors (C := C) (R := IsConstantExt)
      (R' := IsConstant) (smallNerveMap.{u} finiteInclusion)
        fun F hF ↦ ((isConstantExt_iff_left F).1 hF).2 := by
    rw [← cancel_mono (constantFunctors C).ι, simplicialToConstant_ι, Category.assoc,
      restrictFunctors_ι, liftFunctors_ι_assoc, ← NatTrans.comp_app, ← pre_map]
    rfl
  rw [h]
  exact categoricalEquivalences.comp_mem _ _ hs
    (categoricalEquivalences_of_trivialKanFibrations trivialKanFibrations_restrict_finite)

end HigherAlgebra.FilteredObjects
