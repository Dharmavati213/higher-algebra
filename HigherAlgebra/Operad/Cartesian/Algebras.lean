module

public import HigherAlgebra.Operad.Cartesian.ProductObjects
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
import HigherAlgebra.Operad.Cartesian.SubsetFamilyExtension
import HigherAlgebra.Quasicategories.FullSubcategoryHomotopyCategories
import HigherAlgebra.Quasicategory.MapsOverFamilies
import HigherToposTheory.Chapter5.LocalObjectLimits

/-!
# Algebras in the product objects

Let `q : E ⟶ N(Fin∗)` with `ev` classify diagrams on chosen subsets in a quasicategory `D`, and let
`D×` be the full subcategory of the objects with product values. Restriction of diagrams to the
subset of all elements is a map `π : D× ⟶ D`. For an ∞-operad `r : O ⟶ N(Fin∗)` we show that
composition with `π` is a trivial Kan fibration from the maps of ∞-operads `O ⟶ D×` to the lax
Cartesian structures `O ⟶ D`. If `O` is symmetric monoidal, then it restricts to a trivial Kan
fibration from the symmetric monoidal functors to the weak Cartesian structures.
-/

public section

open CategoryTheory HigherAlgebra.FinitePointed HigherAlgebra.Quasicategory Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherAlgebra.FinitePointed.ChosenSubset hiding lift
open HigherAlgebra.Quasicategories (exists_comp_fullSubcategory_ι_eq)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration IsEquivalenceEdge fullSubcategory
  nerveEdge trivialKanFibrations)
open HigherToposTheory.LocalEquivalences (functionSpaceVertexEquiv_symm_app)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {D E O K L : SSet.{u}} {q : E ⟶ FinitePointed.nerve.{u}}
  {ev : pullback q (nerveMap projection.{u}) ⟶ D} {r : O ⟶ FinitePointed.nerve.{u}}

/-- The restriction of the diagram of `f` to the subset of all elements. -/
theorem allInputsSection_comp_subsetPairsMap {f : O ⟶ E} (hf : f ≫ q = r) :
    allInputsSection r ≫ subsetPairsMap f hf = f ≫ allInputsSection q := by
  rw [allInputsSection, lift_comp_subsetPairsMap]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, allInputsSection, pullback.lift_fst, Category.comp_id,
      Category.id_comp]
  · rw [pullback.lift_snd, Category.assoc, allInputsSection, pullback.lift_snd, ← Category.assoc,
      hf]

private theorem subsetPairsMap_congr {f f' : O ⟶ E} (h : f = f') (hf : f ≫ q = r)
    (hf' : f' ≫ q = r) : subsetPairsMap f hf = subsetPairsMap f' hf' := by
  subst h
  rfl

/-- The base change of a product is the product of the base change. -/
private theorem exists_iso_pullback_tensor (r : O ⟶ FinitePointed.nerve.{u}) (K : SSet.{u}) :
    ∃ φ : pullback r (nerveMap projection.{u}) ⊗ K ≅
        pullback (fst O K ≫ r) (nerveMap projection.{u}),
      φ.hom ≫ pullback.fst _ _ = pullback.fst _ _ ▷ K ∧
        φ.hom ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _ := by
  let a : pullback r (nerveMap projection.{u}) ⊗ K ⟶
      pullback (fst O K ≫ r) (nerveMap projection.{u}) :=
    pullback.lift (pullback.fst _ _ ▷ K) (fst _ _ ≫ pullback.snd _ _) (by
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have h₁ : a ≫ pullback.fst _ _ = pullback.fst _ _ ▷ K := pullback.lift_fst _ _ _
  have h₂ : a ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  refine ⟨⟨a, lift (subsetPairsMap (fst O K) rfl) (pullback.fst _ _ ≫ snd O K), ?_, ?_⟩, h₁, h₂⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, subsetPairsMap, pullback.lift_fst, reassoc_of% h₁,
          CartesianMonoidalCategory.whiskerRight_fst]
      · rw [Category.assoc, subsetPairsMap, pullback.lift_snd, h₂]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp, reassoc_of% h₁,
        CartesianMonoidalCategory.whiskerRight_snd]
  · apply pullback.hom_ext
    · rw [Category.assoc, h₁, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, subsetPairsMap, pullback.lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd]
    · rw [Category.assoc, h₂, CartesianMonoidalCategory.lift_fst_assoc, subsetPairsMap,
        pullback.lift_snd, Category.id_comp]

section

variable {φ : pullback r (nerveMap projection.{u}) ⊗ K ≅
  pullback (fst O K ≫ r) (nerveMap projection.{u})}
  (h₁ : φ.hom ≫ pullback.fst _ _ = pullback.fst _ _ ▷ K)
  (h₂ : φ.hom ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _)

include h₁ h₂

private theorem allInputsSection_whiskerRight_comp :
    allInputsSection r ▷ K ≫ φ.hom = allInputsSection (fst O K ≫ r) := by
  apply pullback.hom_ext
  · rw [Category.assoc, h₁, allInputsSection, allInputsSection, pullback.lift_fst,
      ← comp_whiskerRight, pullback.lift_fst, id_whiskerRight]
  · rw [Category.assoc, h₂, allInputsSection, allInputsSection, pullback.lift_snd,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, pullback.lift_snd, Category.assoc]

private theorem lift_const_comp (t : K _⦋0⦌) :
    lift (𝟙 _) (SSet.const t) ≫ φ.hom = subsetPairsMap (lift (𝟙 O) (SSet.const t)) (by
      rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, h₁, subsetPairsMap, pullback.lift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  · rw [Category.assoc, h₂, subsetPairsMap, pullback.lift_snd,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem whiskerLeft_comp_iso (i : L ⟶ K)
    {ψ : pullback r (nerveMap projection.{u}) ⊗ L ≅
      pullback (fst O L ≫ r) (nerveMap projection.{u})}
    (h₁' : ψ.hom ≫ pullback.fst _ _ = pullback.fst _ _ ▷ L)
    (h₂' : ψ.hom ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _) :
    _ ◁ i ≫ φ.hom = ψ.hom ≫ subsetPairsMap (O ◁ i) (by
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, h₁, subsetPairsMap, pullback.lift_fst, reassoc_of% h₁',
      whisker_exchange]
  · rw [Category.assoc, Category.assoc, h₂, subsetPairsMap, pullback.lift_snd, h₂',
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]

end

variable [D.Quasicategory] [O.Quasicategory] {P : ObjectProperty E.HomotopyCategory}
  {Q : (O ⟶ (fullSubcategory E P : SSet.{u})) → Prop} {Q' : (O ⟶ D) → Prop}

/-- Let `Q` be a property of maps to the product objects over `N(Fin∗)` and `Q'` a property of maps
to `D`. Suppose that `f` has the property `Q` if and only if its diagram inverts reflections and its
restriction to the subset of all elements has the property `Q'`. Suppose that all diagrams with the
last two properties are product families. Then restriction to the subset of all elements is a trivial
Kan fibration from the maps with the property `Q` to the maps with the property `Q'`. -/
theorem IsSubsetDiagramObject.exists_trivialKanFibrations (h : IsSubsetDiagramObject q ev)
    (hP : ∀ w, P w ↔ productObjects ev w) (hr : HasInertLifts r)
    (hQ : ∀ (f : O ⟶ (fullSubcategory E P : SSet.{u})) (hf : (f ≫ (fullSubcategory E P).ι) ≫ q = r),
      Q f ↔ InvertsReflections (subsetPairsMap _ hf ≫ ev) ∧
        Q' (allInputsSection r ≫ subsetPairsMap _ hf ≫ ev))
    (hQ' : ∀ F : pullback r (nerveMap projection.{u}) ⟶ D, InvertsReflections F →
      Q' (allInputsSection r ≫ F) → IsProductFamily F) :
    ∃ θ : (mapsOverSubcomplex r ((fullSubcategory E P).ι ≫ q) Q : SSet.{u}) ⟶
        (fullSubcategory ((ihom O).obj D) fun F ↦
          Q' ((functionSpaceVertexEquiv O D).symm (HomotopyCategory.objEquiv F)) : SSet.{u}),
      θ ≫ (fullSubcategory _ _).ι = mapsOverInclusion r ((fullSubcategory E P).ι ≫ q) Q ≫
          (ihom O).map ((fullSubcategory E P).ι ≫ allInputsSection q ≫ ev) ∧
        trivialKanFibrations θ := by
  let j := (fullSubcategory E P).ι
  let π := j ≫ allInputsSection q ≫ ev
  let R : ObjectProperty ((ihom O).obj D).HomotopyCategory := fun F ↦
    Q' ((functionSpaceVertexEquiv O D).symm (HomotopyCategory.objEquiv F))
  let ι := mapsOverInclusion r (j ≫ q) Q
  have hπ {K : SSet.{u}} {k : K ⟶ FinitePointed.nerve.{u}} (f : K ⟶ (fullSubcategory E P : SSet.{u}))
      (hf : (f ≫ j) ≫ q = k) : allInputsSection k ≫ subsetPairsMap (f ≫ j) hf ≫ ev = f ≫ π := by
    rw [← Category.assoc, allInputsSection_comp_subsetPairsMap, Category.assoc, Category.assoc]
  obtain ⟨hu, hu'⟩ := (exists_comp_mapsOverInclusion_iff (a := r) (p := j ≫ q) (Q := Q)
    (uncurry ι)).1 ⟨𝟙 _, by rw [Category.id_comp, curry_uncurry]⟩
  have ht {T : SSet.{u}} (t : T _⦋0⦌) {f : O ⊗ T ⟶ (fullSubcategory E P : SSet.{u})}
      (hf : f ≫ j ≫ q = fst _ _ ≫ r) : ((lift (𝟙 O) (SSet.const t) ≫ f) ≫ j) ≫ q = r := by
    rw [Category.assoc, Category.assoc, hf, CartesianMonoidalCategory.lift_fst_assoc,
      Category.id_comp]
  obtain ⟨θ, hθ⟩ : ∃ θ : (mapsOverSubcomplex r (j ≫ q) Q : SSet.{u}) ⟶
      (fullSubcategory ((ihom O).obj D) R : SSet.{u}),
        θ ≫ (fullSubcategory _ R).ι = ι ≫ (ihom O).map π := by
    refine exists_comp_fullSubcategory_ι_eq _ fun X ↦ ?_
    obtain ⟨t, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
    have h₁ := ((hQ _ (ht t hu)).1 (hu' t)).2
    rw [hπ] at h₁
    change Q' ((functionSpaceVertexEquiv O D).symm ((ι ≫ (ihom O).map π).app (op ⦋0⦌) t))
    rwa [functionSpaceVertexEquiv_symm_app, uncurry_natural_right, ← Category.assoc]
  refine ⟨θ, hθ, ?_⟩
  rw [HigherToposTheory.trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  constructor
  intro a b sq
  obtain ⟨ha₁, ha₂⟩ := (exists_comp_mapsOverInclusion_iff (a := r) (p := j ≫ q) (Q := Q)
    (uncurry (a ≫ ι))).1 ⟨a, by rw [curry_uncurry]⟩
  let α := uncurry (a ≫ ι)
  let β := uncurry (b ≫ (fullSubcategory _ R).ι)
  have hαβ : α ≫ π = O ◁ i ≫ β := by
    rw [← uncurry_natural_right, ← uncurry_natural_left, Category.assoc, ← hθ, ← Category.assoc,
      sq.w, Category.assoc]
  have hβ (t : B _⦋0⦌) : Q' (lift (𝟙 O) (SSet.const t) ≫ β) := by
    rw [← functionSpaceVertexEquiv_symm_app]
    exact (HigherToposTheory.mem_fullSubcategory_obj_zero R _).1 (b.app (op ⦋0⦌) t).2
  obtain ⟨φA, hA₁, hA₂⟩ := exists_iso_pullback_tensor r A
  obtain ⟨φB, hB₁, hB₂⟩ := exists_iso_pullback_tensor r B
  have hα : (α ≫ j) ≫ q = fst _ _ ≫ r := (Category.assoc _ _ _).trans ha₁
  have hαt (t : A _⦋0⦌) : lift (𝟙 _) (SSet.const t) ≫ φA.hom ≫ subsetPairsMap (α ≫ j) hα ≫ ev =
      subsetPairsMap ((lift (𝟙 O) (SSet.const t) ≫ α) ≫ j) (ht t ha₁) ≫ ev := by
    rw [← Category.assoc, lift_const_comp hA₁ hA₂, ← Category.assoc, subsetPairsMap_comp]
    simp only [Category.assoc]
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := exists_extension_invertsReflections hr i
    (φA.hom ≫ subsetPairsMap (α ≫ j) hα ≫ ev) β
    (by rw [← Category.assoc, allInputsSection_whiskerRight_comp hA₁ hA₂, hπ, hαβ])
    fun t ↦ by
      rw [hαt]
      exact ((hQ _ (ht t ha₁)).1 (ha₂ t)).1
  obtain ⟨⟨g, hg⟩, hgc⟩ := (h (O ⊗ B) (fst _ _ ≫ r)).2 (φB.inv ≫ c)
  replace hgc : subsetPairsMap g hg ≫ ev = φB.inv ≫ c := hgc
  have hgt (t : B _⦋0⦌) : (lift (𝟙 O) (SSet.const t) ≫ g) ≫ q = r := by
    rw [Category.assoc, hg, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hct (t : B _⦋0⦌) : subsetPairsMap (lift (𝟙 O) (SSet.const t) ≫ g) (hgt t) ≫ ev =
      lift (𝟙 _) (SSet.const t) ≫ c := by
    rw [← subsetPairsMap_comp (k := fst _ _ ≫ r) _ (by
      rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]) _ hg, Category.assoc, hgc,
      ← lift_const_comp hB₁ hB₂, Category.assoc, Iso.hom_inv_id_assoc]
  have hct' (t : B _⦋0⦌) : Q' (allInputsSection r ≫ lift (𝟙 _) (SSet.const t) ≫ c) := by
    have h₁ : allInputsSection r ≫ lift (𝟙 _) (SSet.const t) =
        lift (𝟙 O) (SSet.const t) ≫ allInputsSection r ▷ B := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h₁, Category.assoc, hc₂]
    exact hβ t
  obtain ⟨γ, hγ⟩ := exists_comp_fullSubcategory_ι_eq (P := P) g fun X ↦ by
    obtain ⟨w, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X
    have h₁ := (isProductFamily_subsetPairsMap_iff (ev := ev) (hgt w.2)).1
      (by rw [hct]; exact hQ' _ (hc₃ w.2) (hct' w.2)) w.1
    have h₂ : (lift (𝟙 O) (SSet.const w.2)).app (op ⦋0⦌) w.1 = w := Prod.ext rfl (by
      change (SSet.const (X := O) w.2).app (op ⦋0⦌) w.1 = w.2
      simp)
    refine (hP _).2 ?_
    change productObjects ev (HomotopyCategory.mk (g.app (op ⦋0⦌) w))
    rwa [← h₂]
  have hγ' : γ ≫ j ≫ q = fst _ _ ≫ r := by rw [← Category.assoc, hγ, hg]
  obtain ⟨l, hl⟩ := (exists_comp_mapsOverInclusion_iff (a := r) (p := j ≫ q) (Q := Q) γ).2
    ⟨hγ', fun t ↦ (hQ _ (ht t hγ')).2 (by
      have h₁ : (lift (𝟙 O) (SSet.const t) ≫ γ) ≫ j = lift (𝟙 O) (SSet.const t) ≫ g := by
        rw [Category.assoc, hγ]
      rw [subsetPairsMap_congr h₁ _ (hgt t), hct]
      exact ⟨hc₃ t, hct' t⟩)⟩
  refine ⟨⟨l, ?_, ?_⟩⟩
  · rw [← cancel_mono ι, Category.assoc, hl, ← curry_natural_left]
    refine (congrArg curry ?_).trans (curry_uncurry (a ≫ ι))
    rw [← cancel_mono j, Category.assoc, hγ]
    have h₁ : (O ◁ i ≫ g) ≫ q = fst _ _ ≫ r := by
      rw [Category.assoc, hg, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    refine congrArg Subtype.val (@(h (O ⊗ A) (fst _ _ ≫ r)).1 ⟨_, h₁⟩ ⟨α ≫ j, hα⟩ ?_)
    change subsetPairsMap (O ◁ i ≫ g) h₁ ≫ ev = subsetPairsMap (α ≫ j) hα ≫ ev
    rw [← subsetPairsMap_comp (k := fst _ _ ≫ r) _ (by
      rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]) _ hg, Category.assoc, hgc,
      ← cancel_epi φA.hom, ← hc₁, ← Category.assoc, ← whiskerLeft_comp_iso hB₁ hB₂ i hA₁ hA₂,
      Category.assoc, Iso.hom_inv_id_assoc]
  · rw [← cancel_mono (fullSubcategory _ R).ι, Category.assoc, hθ, ← Category.assoc, hl,
      ← curry_natural_right]
    refine (congrArg curry ?_).trans (curry_uncurry (b ≫ (fullSubcategory _ R).ι))
    rw [← hπ γ (by rw [hγ, hg]), subsetPairsMap_congr hγ _ hg, hgc, ← allInputsSection_whiskerRight_comp hB₁ hB₂, Category.assoc,
      Iso.hom_inv_id_assoc, hc₂]

end HigherAlgebra.Operad
