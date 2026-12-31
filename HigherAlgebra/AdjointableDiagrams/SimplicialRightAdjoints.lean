module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter1.EnrichedDiagramFree
import HigherToposTheory.Chapter1.BousfieldLocalEquivalences
import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint

/-!
# Right adjoints of simplicial functors

Let `F` be a simplicial functor from `A` to `B`. For every object `b` of `B`, let `e b` be a
morphism from `F (R₀ b)` to `b` such that composition with `e b` is an isomorphism from the mapping
space of `a` and `R₀ b` to the mapping space of `F a` and `b`. Then `R₀` is the map on objects of a
simplicial functor `rightAdjoint` from `B` to `A`. If the mapping spaces are Kan complexes, then the
coherent nerve of `rightAdjoint` has a left adjoint.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory SSet

universe u v

namespace HigherAlgebra.SimplicialCategory.UniversalCounit

noncomputable section

section

variable {A : Type v} [EnrichedCategory SSet.{u} A] {w x y z : A}

/-- Composition with a point of a mapping space. -/
@[expose]
def postcomp (p : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) (x : A) :
    (x ⟶[SSet.{u}] y) ⟶ (x ⟶[SSet.{u}] z) :=
  (ρ_ _).inv ≫ _ ◁ p ≫ eComp SSet.{u} x y z

/-- Precomposition with a point of a mapping space. -/
@[expose]
def precomp (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) (z : A) :
    (y ⟶[SSet.{u}] z) ⟶ (x ⟶[SSet.{u}] z) :=
  (λ_ _).inv ≫ p ▷ _ ≫ eComp SSet.{u} x y z

private abbrev hom (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    ForgetEnrichment.of SSet.{u} x ⟶ ForgetEnrichment.of SSet.{u} y :=
  ForgetEnrichment.homOf SSet.{u} p

/-- Postcomposition of the identity with `p` is `p`. -/
theorem eId_postcomp (p : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    eId SSet.{u} y ≫ postcomp p y = p := by
  exact (HigherToposTheory.eHomEquiv_comp_eHomWhiskerLeft (V := SSet.{u})
    (𝟙 (ForgetEnrichment.of SSet.{u} y)) (hom p)).symm.trans
      (congrArg (eHomEquiv SSet.{u}) (Category.id_comp (hom p)))

/-- Precomposition of the identity with `p` is `p`. -/
theorem eId_precomp (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    eId SSet.{u} y ≫ precomp p y = p := by
  exact (HigherToposTheory.eHomEquiv_comp_eHomWhiskerRight (V := SSet.{u})
    (hom p) (𝟙 (ForgetEnrichment.of SSet.{u} y))).symm.trans
      (congrArg (eHomEquiv SSet.{u}) (Category.comp_id (hom p)))

/-- Postcomposition with `p` is compatible with composition. -/
theorem eComp_postcomp (p : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    eComp SSet.{u} w x y ≫ postcomp p w = _ ◁ postcomp p x ≫ eComp SSet.{u} w x z :=
  eComp_eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} w) (ForgetEnrichment.of SSet.{u} x)
    (hom p)

/-- Precomposition with `p` is compatible with composition. -/
theorem eComp_precomp (p : 𝟙_ SSet.{u} ⟶ (w ⟶[SSet.{u}] x)) :
    eComp SSet.{u} x y z ≫ precomp p z = precomp p y ▷ _ ≫ eComp SSet.{u} w y z :=
  eComp_eHomWhiskerRight SSet.{u} (hom p) (ForgetEnrichment.of SSet.{u} y)
    (ForgetEnrichment.of SSet.{u} z)

/-- A point `p` can be moved from one factor of a composition to the other. -/
theorem postcomp_whiskerRight_eComp (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    postcomp p w ▷ _ ≫ eComp SSet.{u} w y z = _ ◁ precomp p z ≫ eComp SSet.{u} w x z :=
  eHomWhiskerLeft_whiskerRight_eComp (X := ForgetEnrichment.of SSet.{u} w)
    (Z := ForgetEnrichment.of SSet.{u} z) (hom p)

/-- Precomposition and postcomposition commute. -/
theorem postcomp_precomp (p : 𝟙_ SSet.{u} ⟶ (w ⟶[SSet.{u}] x))
    (q : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) :
    postcomp q x ≫ precomp p z = precomp p y ≫ postcomp q w :=
  eHom_whisker_exchange SSet.{u} (hom p) (hom q)

/-- Two precompositions are the precomposition with the composite. -/
theorem precomp_precomp (p : 𝟙_ SSet.{u} ⟶ (w ⟶[SSet.{u}] x))
    (q : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) :
    precomp q z ≫ precomp p z = precomp (p ≫ postcomp q w) z := by
  have h : hom (p ≫ postcomp q w) = hom p ≫ hom q :=
    (eHomEquiv SSet.{u}).injective
      (HigherToposTheory.eHomEquiv_comp_eHomWhiskerLeft (V := SSet.{u}) (hom p) (hom q)).symm
  exact (eHomWhiskerRight_comp SSet.{u} (hom p) (hom q) (ForgetEnrichment.of SSet.{u} z)).symm.trans
    (congrArg (fun t ↦ eHomWhiskerRight SSet.{u} t (ForgetEnrichment.of SSet.{u} z)) h.symm)

/-- Precomposition with the identity is the identity. -/
theorem precomp_eId : precomp (eId SSet.{u} x) z = 𝟙 _ := e_id_comp _ _ _

end

section

variable {A B : Type v} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
  (F : EnrichedFunctor SSet.{u} A B)

/-- A simplicial functor is compatible with postcomposition. -/
theorem postcomp_map {y z : A} (p : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] z)) (x : A) :
    postcomp p x ≫ F.map x z = F.map x y ≫ postcomp (p ≫ F.map y z) (F.obj x) := by
  simp only [postcomp, Category.assoc, F.map_comp, rightUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, tensorHom_def', MonoidalCategory.whiskerLeft_comp]

/-- A simplicial functor is compatible with precomposition. -/
theorem precomp_map {x y : A} (p : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y)) (z : A) :
    precomp p z ≫ F.map x z = F.map y z ≫ precomp (p ≫ F.map x y) (F.obj z) := by
  simp only [precomp, Category.assoc, F.map_comp, leftUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, tensorHom_def, comp_whiskerRight]

variable (R₀ : B → A) (e : ∀ b : B, 𝟙_ SSet.{u} ⟶ (F.obj (R₀ b) ⟶[SSet.{u}] b))

/-- Apply `F` and compose with `e b`. -/
@[expose]
def comparison (a : A) (b : B) : (a ⟶[SSet.{u}] R₀ b) ⟶ (F.obj a ⟶[SSet.{u}] b) :=
  F.map a (R₀ b) ≫ postcomp (e b) (F.obj a)

/-- Naturality of `comparison` in the first variable. -/
theorem precomp_comparison {a a' : A} (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] a')) (b : B) :
    precomp p (R₀ b) ≫ comparison F R₀ e a b =
      comparison F R₀ e a' b ≫ precomp (p ≫ F.map a a') b := by
  rw [comparison, comparison, ← Category.assoc, precomp_map, Category.assoc, Category.assoc,
    postcomp_precomp]

/-- Compatibility of `comparison` with composition. -/
theorem eComp_comparison (a a' : A) (b : B) :
    eComp SSet.{u} a a' (R₀ b) ≫ comparison F R₀ e a b =
      (F.map a a' ⊗ₘ comparison F R₀ e a' b) ≫ eComp SSet.{u} (F.obj a) (F.obj a') b := by
  rw [comparison, comparison, ← Category.assoc, F.map_comp, Category.assoc, eComp_postcomp,
    tensorHom_comp_whiskerLeft_assoc]

/-- The identity corresponds to the counit. -/
theorem eId_comparison (b : B) : eId SSet.{u} (R₀ b) ≫ comparison F R₀ e (R₀ b) b = e b := by
  rw [comparison, ← Category.assoc, F.map_id, eId_postcomp]

variable [∀ a b, IsIso (comparison F R₀ e a b)]

/-- The map of mapping spaces of the right adjoint. -/
def rightAdjointMap (b b' : B) : (b ⟶[SSet.{u}] b') ⟶ (R₀ b ⟶[SSet.{u}] R₀ b') :=
  precomp (e b) b' ≫ inv (comparison F R₀ e (R₀ b) b')

/-- The comparison map sends the image of a morphism under the right adjoint to its precomposition
with the counit. -/
theorem rightAdjointMap_comp_comparison (b b' : B) :
    rightAdjointMap F R₀ e b b' ≫ comparison F R₀ e (R₀ b) b' = precomp (e b) b' := by
  rw [rightAdjointMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The simplicial functor that is right adjoint to `F`. -/
@[expose]
def rightAdjoint : EnrichedFunctor SSet.{u} B A where
  obj := R₀
  map := rightAdjointMap F R₀ e
  map_id b := by
    rw [← cancel_mono (comparison F R₀ e (R₀ b) b), Category.assoc,
      rightAdjointMap_comp_comparison, eId_precomp, eId_comparison]
  map_comp b b' b'' := by
    rw [← cancel_mono (comparison F R₀ e (R₀ b) b''), Category.assoc,
      rightAdjointMap_comp_comparison, Category.assoc, eComp_comparison,
      tensorHom_comp_tensorHom_assoc, rightAdjointMap_comp_comparison, tensorHom_def,
      Category.assoc, ← postcomp_whiskerRight_eComp, ← comp_whiskerRight_assoc, Category.assoc,
      ← comparison, rightAdjointMap_comp_comparison, eComp_precomp]

/-- The unit is universal. -/
theorem exists_unit : ∃ i : ∀ a : A, 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] R₀ (F.obj a)), ∀ a b,
    IsIso ((rightAdjoint F R₀ e).map (F.obj a) b ≫ precomp (i a) (R₀ b)) := by
  refine ⟨fun a ↦ eId SSet.{u} (F.obj a) ≫ inv (comparison F R₀ e a (F.obj a)), fun a b ↦ ?_⟩
  have h : (eId SSet.{u} (F.obj a) ≫ inv (comparison F R₀ e a (F.obj a))) ≫
      comparison F R₀ e a (F.obj a) = eId SSet.{u} (F.obj a) := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  replace h := (Category.assoc _ _ _).trans h
  suffices h' : (rightAdjointMap F R₀ e (F.obj a) b ≫ precomp (eId SSet.{u} (F.obj a) ≫
      inv (comparison F R₀ e a (F.obj a))) (R₀ b)) ≫ comparison F R₀ e a b = 𝟙 _ by
    have := IsIso.of_isIso_fac_right h'
    exact this
  rw [Category.assoc, precomp_comparison, ← Category.assoc, rightAdjointMap_comp_comparison,
    precomp_precomp, h, precomp_eId]

end

/-- The coherent nerve of the right adjoint has a left adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint {A B : SmallSimplicialCategory.{u}}
    (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex) (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (F : EnrichedFunctor SSet.{u} A B) (R₀ : B → A)
    (e : ∀ b : B, 𝟙_ SSet.{u} ⟶ (F.obj (R₀ b) ⟶[SSet.{u}] b))
    [∀ a b, IsIso (comparison F R₀ e a b)] :
    ∃ L, IsQuasicategoryLeftAdjoint L
      (simplicialNerveFunctor.map (show B ⟶ A from rightAdjoint F R₀ e)) := by
  obtain ⟨i, hi⟩ := exists_unit F R₀ e
  exact (CocompletionInclusionAdjoint.exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits
    (A := A) (B := B) (rightAdjoint F R₀ e) F.obj i fun a b ↦
      have := hi a b
      MorphismProperty.of_isIso _
        ((rightAdjoint F R₀ e).map (F.obj a) b ≫ precomp (i a) (R₀ b))).imp
    fun _ h ↦ h.1

end

end HigherAlgebra.SimplicialCategory.UniversalCounit
