module

public import HigherAlgebra.FinitePointed.Wedge
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HigherAlgebra.FinitePointed.Active
import HigherAlgebra.Monoidal.OfUniversalMaps

/-!
# Symmetric monoidal categories fibered over finite pointed sets

A symmetric monoidal category can be described by a category with a projection to the category of
finite pointed sets. An object over `⟨n⟩` stands for a list of `n` objects. Here such a category is
given by its objects over each finite pointed set `N` (`PointedFamily`). In this form the objects
over `N` are a type, and no equalities between finite pointed sets are needed.

The condition `PointedFamily.IsSymmetricMonoidal` says that there are coCartesian lifts of all
morphisms, that a list of objects over `⟨1⟩` is given by an object over `N`, and that morphisms to
an object over `N` are given by their components. Under this condition we prove the following. Let
`M` be the category of objects over `⟨1⟩` and active morphisms. Let `T : M × M ⥤ M` be given by
coCartesian morphisms over the active morphism `⟨2⟩ ⟶ ⟨1⟩` and let `e` be the target of one over
`⟨0⟩ ⟶ ⟨1⟩`. Then `M` has a symmetric monoidal structure with tensor product `T` and unit `e`
(`PointedFamily.TensorData.exists_symmetricCategory`).

For the proof we use that any two objects over `P` and `Q` have a sum over the wedge of `P` and `Q`.
Morphisms to it are pairs of morphisms with disjoint supports. Sums make the whole category
symmetric monoidal. The coCartesian morphisms over active morphisms are closed under composition
and sums, and they are universal for morphisms to objects over `⟨1⟩`. So the result follows from
`UniversalTensor.exists_symmetricCategory`.
-/

open CategoryTheory MonoidalCategory

universe w v u v₂ u₂

namespace HigherAlgebra

open FinitePointed

public section

/-- An object over a finite pointed set, for a family of types `F`. -/
structure PointedFamily.Total (F : FinitePointed.{u} → Type w) where
  /-- The finite pointed set. -/
  base : FinitePointed.{u}
  /-- The object over it. -/
  fiber : F base

/-- A category with a functor to the category of finite pointed sets. The objects over `N` are the
elements of `F N`. -/
class PointedFamily (F : FinitePointed.{u} → Type w) extends Category.{v} (PointedFamily.Total F)
    where
  /-- The projection on morphisms. -/
  proj {A B : PointedFamily.Total F} (f : A ⟶ B) : A.base ⟶ B.base
  proj_id (A : PointedFamily.Total F) : proj (𝟙 A) = 𝟙 A.base
  proj_comp {A B D : PointedFamily.Total F} (f : A ⟶ B) (g : B ⟶ D) :
    proj (f ≫ g) = proj f ≫ proj g

namespace PointedFamily

attribute [simp] proj_id proj_comp

variable {F : FinitePointed.{u} → Type w} [PointedFamily.{w, v} F]

/-- A morphism `f : A ⟶ B` is coCartesian if each morphism from `A` whose projection factors through
that of `f` factors uniquely through `f`. -/
@[expose] def IsCocartesian {A B : Total F} (f : A ⟶ B) : Prop :=
  ∀ (D : Total F) (g : B.base ⟶ D.base) (ψ : A ⟶ D), proj ψ = proj f ≫ g →
    ∃! χ : B ⟶ D, proj χ = g ∧ f ≫ χ = ψ

variable (F) in
/-- The conditions on a category over finite pointed sets to be a symmetric monoidal category. -/
structure IsSymmetricMonoidal : Prop where
  /-- Every morphism of finite pointed sets has a coCartesian lift with given source. -/
  exists_lift (A : Total F) (N : FinitePointed.{u}) (f : A.base ⟶ N) :
    ∃ (y : F N) (g : A ⟶ ⟨N, y⟩), proj g = f ∧ IsCocartesian g
  /-- Every list of objects over `⟨1⟩` is given by an object over `N`. -/
  exists_object (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → F (FinitePointed.obj 1)) :
    ∃ (y : F N) (φ : ∀ i, (⟨N, y⟩ : Total F) ⟶ ⟨FinitePointed.obj 1, z i⟩),
      ∀ i, proj (φ i) = ρ N i ∧ IsCocartesian (φ i)
  /-- Morphisms to an object over `N` are given by their components. -/
  exists_components (N : FinitePointed.{u}) (y : F N) :
    ∃ (z : ULift.{u} (Fin N.arity) → F (FinitePointed.obj 1))
      (φ : ∀ i, (⟨N, y⟩ : Total F) ⟶ ⟨FinitePointed.obj 1, z i⟩),
      (∀ i, proj (φ i) = ρ N i ∧ IsCocartesian (φ i)) ∧ ∀ (A : Total F) (f : A.base ⟶ N),
        (∀ g g' : A ⟶ ⟨N, y⟩, proj g = f → proj g' = f → (∀ i, g ≫ φ i = g' ≫ φ i) → g = g') ∧
        ∀ k : ∀ i, A ⟶ ⟨FinitePointed.obj 1, z i⟩, (∀ i, proj (k i) = f ≫ ρ N i) →
          ∃ g : A ⟶ ⟨N, y⟩, proj g = f ∧ ∀ i, g ≫ φ i = k i

/-- Morphisms that compute a functor `T : M × M ⥤ M` and an object `e` of `M` as the tensor product
and the unit. For two objects `x` and `y` there are an object `obj x y`, which stands for the list
of `x` and `y`, and a coCartesian morphism from it over an active morphism to `T (x, y)`. -/
structure TensorData {M : Type u₂} [Category.{v₂} M] (J : M ⥤ Total F) (T : M × M ⥤ M) (e : M) where
  /-- The object that stands for the list of `x` and `y`. -/
  obj (x y : M) : Total F
  /-- The first entry of the list. -/
  fst (x y : M) : obj x y ⟶ J.obj x
  /-- The second entry of the list. -/
  snd (x y : M) : obj x y ⟶ J.obj y
  /-- The morphism to the tensor product. -/
  mul (x y : M) : obj x y ⟶ J.obj (T.obj (x, y))
  isCocartesian_fst (x y : M) : IsCocartesian (fst x y)
  isCocartesian_snd (x y : M) : IsCocartesian (snd x y)
  isCocartesian_mul (x y : M) : IsCocartesian (mul x y)
  active_mul (x y : M) : (proj (mul x y)).toFun ⁻¹' {none} = {none}
  disjointSupport (x y : M) : DisjointSupport (proj (fst x y)) (proj (snd x y))
  isIso_wedgeLift (x y : M) : IsIso (wedgeLift (proj (fst x y)) (proj (snd x y)))
  natural {x y x' y' : M} (f : x ⟶ x') (g : y ⟶ y') : ∃ σ : obj x y ⟶ obj x' y',
    σ ≫ fst x' y' = fst x y ≫ J.map f ∧ σ ≫ snd x' y' = snd x y ≫ J.map g ∧
      σ ≫ mul x' y' = mul x y ≫ J.map (T.map (Prod.mkHom f g))
  /-- The object that stands for the empty list. -/
  empty : F (FinitePointed.obj 0)
  /-- The morphism to the unit. -/
  one : (⟨_, empty⟩ : Total F) ⟶ J.obj e
  isCocartesian_one : IsCocartesian one

end PointedFamily

end

namespace PointedFamily

variable {F : FinitePointed.{u} → Type w} [PointedFamily.{w, v} F] {A B D : Total F}

/-! ### CoCartesian morphisms -/

namespace IsCocartesian

/-- Morphisms from the target of a coCartesian morphism agree if their projections and their
composites with it agree. -/
theorem hom_ext {f : A ⟶ B} (h : IsCocartesian f) {g g' : B ⟶ D} (h₁ : proj g = proj g')
    (h₂ : f ≫ g = f ≫ g') : g = g' :=
  (h D (proj g') (f ≫ g') (proj_comp _ _)).unique ⟨h₁, h₂⟩ ⟨rfl, rfl⟩

/-- CoCartesian morphisms are closed under composition. -/
theorem comp {f : A ⟶ B} {g : B ⟶ D} (hf : IsCocartesian f) (hg : IsCocartesian g) :
    IsCocartesian (f ≫ g) := by
  intro E k ψ hψ
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := hf E (proj g ≫ k) ψ (by rw [hψ, proj_comp, Category.assoc])
  obtain ⟨θ, ⟨h₃, h₄⟩, -⟩ := hg E k χ h₁
  refine ⟨θ, ⟨h₃, by rw [Category.assoc, h₄, h₂]⟩, ?_⟩
  rintro θ' ⟨h₅, h₆⟩
  refine hg.hom_ext (h₅.trans h₃.symm) (hf.hom_ext (by rw [proj_comp, proj_comp, h₅, h₃]) ?_)
  rw [h₄, h₂, ← h₆, Category.assoc]

/-- If `f` and `f ≫ g` are coCartesian, then so is `g`. -/
theorem of_comp {f : A ⟶ B} {g : B ⟶ D} (hf : IsCocartesian f) (hg : IsCocartesian (f ≫ g)) :
    IsCocartesian g := by
  intro E k ψ hψ
  obtain ⟨θ, ⟨h₃, h₄⟩, -⟩ := hg E k (f ≫ ψ) (by rw [proj_comp, hψ, proj_comp, Category.assoc])
  refine ⟨θ, ⟨h₃, hf.hom_ext (by rw [proj_comp, h₃, hψ]) (by rw [← h₄, Category.assoc])⟩, ?_⟩
  rintro θ' ⟨h₆, h₇⟩
  exact hg.hom_ext (h₆.trans h₃.symm) (by rw [h₄, Category.assoc, h₇])

/-- Isomorphisms are coCartesian. -/
theorem of_iso (e : A ≅ B) : IsCocartesian e.hom := by
  intro D g ψ hψ
  have h : proj e.inv ≫ proj e.hom = 𝟙 _ := by rw [← proj_comp, e.inv_hom_id, proj_id]
  refine ⟨e.inv ≫ ψ, ⟨by rw [proj_comp, hψ, ← Category.assoc, h, Category.id_comp],
    e.hom_inv_id_assoc _⟩, ?_⟩
  rintro χ ⟨-, h₂⟩
  rw [← h₂, e.inv_hom_id_assoc]

/-- A coCartesian morphism over an isomorphism is an isomorphism. -/
theorem isIso {f : A ⟶ B} (h : IsCocartesian f) (hf : IsIso (proj f)) : IsIso f := by
  obtain ⟨χ, ⟨h₃, h₄⟩, -⟩ := h A (inv (proj f)) (𝟙 A) (by rw [proj_id, IsIso.hom_inv_id])
  exact ⟨χ, h₄, h.hom_ext (by rw [proj_comp, h₃, IsIso.inv_hom_id, proj_id])
    (by rw [← Category.assoc, h₄, Category.id_comp, Category.comp_id])⟩

/-- Two coCartesian morphisms with the same source and the same projection differ by an
isomorphism. -/
theorem exists_iso {N : FinitePointed.{u}} {y y' : F N} {f : A ⟶ ⟨N, y⟩} {f' : A ⟶ ⟨N, y'⟩}
    (h : IsCocartesian f) (h' : IsCocartesian f') (hf : proj f = proj f') :
    ∃ e : (⟨N, y⟩ : Total F) ≅ ⟨N, y'⟩, proj e.hom = 𝟙 N ∧ f ≫ e.hom = f' := by
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := h ⟨N, y'⟩ (𝟙 N) f' (by rw [hf]; exact (Category.comp_id _).symm)
  have : IsIso (proj χ) := by rw [h₁]; exact IsIso.id N
  have := (h.of_comp (h₂ ▸ h') : IsCocartesian χ).isIso this
  exact ⟨asIso χ, h₁, h₂⟩

end IsCocartesian

/-! ### Components -/

namespace IsSymmetricMonoidal

variable (ax : IsSymmetricMonoidal F)

include ax

section Components

variable {N : FinitePointed.{u}} {y : F N} {z : ULift.{u} (Fin N.arity) → F (FinitePointed.obj 1)}
  {φ : ∀ i, (⟨N, y⟩ : Total F) ⟶ ⟨FinitePointed.obj 1, z i⟩}
  (hφ : ∀ i, proj (φ i) = ρ N i ∧ IsCocartesian (φ i))

include hφ

/-- Morphisms over the same morphism agree if their components agree. -/
theorem hom_ext {g g' : A ⟶ ⟨N, y⟩} (h : proj g = proj g') (h' : ∀ i, g ≫ φ i = g' ≫ φ i) :
    g = g' := by
  obtain ⟨z', φ', hφ', hs⟩ := ax.exists_components N y
  refine (hs A (proj g')).1 g g' h rfl fun i ↦ ?_
  obtain ⟨c, -, hc⟩ := (hφ i).2.exists_iso (hφ' i).2 ((hφ i).1.trans (hφ' i).1.symm)
  rw [← hc, ← Category.assoc, h', Category.assoc]

/-- Morphisms can be given by their components. -/
theorem exists_hom (f : A.base ⟶ N) (k : ∀ i, A ⟶ ⟨FinitePointed.obj 1, z i⟩)
    (hk : ∀ i, proj (k i) = f ≫ ρ N i) : ∃ g : A ⟶ ⟨N, y⟩, proj g = f ∧ ∀ i, g ≫ φ i = k i := by
  obtain ⟨z', φ', hφ', hs⟩ := ax.exists_components N y
  choose c c₁ hc using fun i ↦ (hφ i).2.exists_iso (hφ' i).2 ((hφ i).1.trans (hφ' i).1.symm)
  obtain ⟨g, h₁, h₂⟩ := (hs A f).2 (fun i ↦ k i ≫ (c i).hom) fun i ↦ by
    rw [proj_comp, c₁, hk]; exact Category.comp_id _
  refine ⟨g, h₁, fun i ↦ ?_⟩
  rw [← cancel_mono (c i).hom, Category.assoc, hc, h₂]

/-- A morphism is coCartesian if its components are. -/
theorem isCocartesian_of_comp {g : A ⟶ ⟨N, y⟩} (h : ∀ i, IsCocartesian (g ≫ φ i)) :
    IsCocartesian g := by
  obtain ⟨y', l, hl, hc⟩ := ax.exists_lift A N (proj g)
  obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := hc ⟨N, y⟩ (𝟙 N) g (by rw [hl]; exact (Category.comp_id _).symm)
  have hψ (i) : proj (χ ≫ φ i) = ρ N i ∧ IsCocartesian (χ ≫ φ i) := by
    refine ⟨by rw [proj_comp, h₁, (hφ i).1]; exact Category.id_comp _, hc.of_comp ?_⟩
    rw [← Category.assoc, h₂]
    exact h i
  obtain ⟨χ', h₃, h₄⟩ := ax.exists_hom hψ (A := ⟨N, y⟩) (𝟙 N) φ fun i ↦
    (hφ i).1.trans (Category.id_comp _).symm
  have e₁ : χ' ≫ χ = 𝟙 _ := ax.hom_ext hφ
    (by rw [proj_comp, h₁, h₃, proj_id]; exact Category.id_comp _) fun i ↦ by
      rw [Category.assoc, h₄, Category.id_comp]
  have e₂ : χ ≫ χ' = 𝟙 _ := ax.hom_ext hψ
    (by rw [proj_comp, h₁, h₃, proj_id]; exact Category.id_comp _) fun i ↦ by
      rw [Category.assoc, h₄, Category.id_comp]
  rw [← h₂]
  exact hc.comp (.of_iso ⟨χ, χ', e₂, e₁⟩)

end Components

/-- The sum of two objects `P` and `Q`: an object over the wedge with coCartesian morphisms to `P`
and `Q`. Morphisms to it are pairs of morphisms with disjoint supports. -/
theorem exists_sum (P Q : Total F) :
    ∃ (s : F (wedge P.base Q.base)) (a : (⟨_, s⟩ : Total F) ⟶ P) (b : (⟨_, s⟩ : Total F) ⟶ Q),
      (proj a = wedgeFst P.base Q.base ∧ proj b = wedgeSnd P.base Q.base) ∧
      (IsCocartesian a ∧ IsCocartesian b) ∧
      (∀ (R : Total F) (f : R ⟶ P) (g : R ⟶ Q), DisjointSupport (proj f) (proj g) →
        ∃ k : R ⟶ ⟨_, s⟩, k ≫ a = f ∧ k ≫ b = g) ∧
      (∀ (R : Total F) (k k' : R ⟶ ⟨_, s⟩), k ≫ a = k' ≫ a → k ≫ b = k' ≫ b → k = k') ∧
      ∀ (R : Total F) (k : R ⟶ ⟨_, s⟩), IsCocartesian (k ≫ a) → IsCocartesian (k ≫ b) →
        IsCocartesian k := by
  obtain ⟨M, x⟩ := P
  obtain ⟨N, y⟩ := Q
  obtain ⟨z, φ, hφ, -⟩ := ax.exists_components M x
  obtain ⟨z', φ', hφ', -⟩ := ax.exists_components N y
  obtain ⟨s, θ, hθ⟩ := ax.exists_object (wedge M N) fun k ↦ Sum.elim z z' (wedgeEquiv M N k)
  have h₁ (k) : ∀ i, wedgeEquiv M N k = Sum.inl i →
      ∃ t : (⟨_, s⟩ : Total F) ⟶ ⟨FinitePointed.obj 1, z i⟩,
        proj t = wedgeFst M N ≫ ρ M i ∧ IsCocartesian t := by
    intro i hi
    have := hθ k
    generalize θ k = t at this
    rw [ρ_wedge_of_inl hi] at this
    revert t
    dsimp only
    rw [hi]
    exact fun t ht ↦ ⟨t, ht⟩
  have h₂ (k) : ∀ i, wedgeEquiv M N k = Sum.inr i →
      ∃ t : (⟨_, s⟩ : Total F) ⟶ ⟨FinitePointed.obj 1, z' i⟩,
        proj t = wedgeSnd M N ≫ ρ N i ∧ IsCocartesian t := by
    intro i hi
    have := hθ k
    generalize θ k = t at this
    rw [ρ_wedge_of_inr hi] at this
    revert t
    dsimp only
    rw [hi]
    exact fun t ht ↦ ⟨t, ht⟩
  choose t ht using fun i ↦ h₁ _ i (Equiv.apply_symm_apply _ _)
  choose t' ht' using fun i ↦ h₂ _ i (Equiv.apply_symm_apply _ _)
  obtain ⟨a, ha, ha'⟩ := ax.exists_hom hφ (A := ⟨_, s⟩) (wedgeFst M N) t fun i ↦ (ht i).1
  obtain ⟨b, hb, hb'⟩ := ax.exists_hom hφ' (A := ⟨_, s⟩) (wedgeSnd M N) t' fun i ↦ (ht' i).1
  have hac : IsCocartesian a := ax.isCocartesian_of_comp hφ fun i ↦ by rw [ha']; exact (ht i).2
  have hbc : IsCocartesian b := ax.isCocartesian_of_comp hφ' fun i ↦ by rw [hb']; exact (ht' i).2
  -- Components of the sum that are given by components of `P` and of `Q`.
  have fam (k) : ∃ (w : F (FinitePointed.obj 1))
      (ψ : (⟨_, s⟩ : Total F) ⟶ ⟨FinitePointed.obj 1, w⟩),
      (proj ψ = ρ (wedge M N) k ∧ IsCocartesian ψ) ∧
      (∀ i, wedgeEquiv M N k = Sum.inl i → ∃ q : (⟨_, x⟩ : Total F) ⟶ ⟨_, w⟩,
        (proj q = ρ M i ∧ IsCocartesian q) ∧ a ≫ q = ψ) ∧
      ∀ i, wedgeEquiv M N k = Sum.inr i → ∃ q : (⟨_, y⟩ : Total F) ⟶ ⟨_, w⟩,
        (proj q = ρ N i ∧ IsCocartesian q) ∧ b ≫ q = ψ := by
    rcases hi : wedgeEquiv M N k with i | i
    · refine ⟨z i, t i, ⟨(ht i).1.trans (ρ_wedge_of_inl hi).symm, (ht i).2⟩, fun j hj ↦ ?_,
        fun j hj ↦ (by cases hj)⟩
      cases hj
      exact ⟨φ i, hφ i, ha' i⟩
    · refine ⟨z' i, t' i, ⟨(ht' i).1.trans (ρ_wedge_of_inr hi).symm, (ht' i).2⟩,
        fun j hj ↦ (by cases hj), fun j hj ↦ ?_⟩
      cases hj
      exact ⟨φ' i, hφ' i, hb' i⟩
  choose w ψ hψ h₁ h₂ using fam
  choose q hq hqa using h₁
  choose q' hq' hqb using h₂
  refine ⟨s, a, b, ⟨ha, hb⟩, ⟨hac, hbc⟩, fun R f g hd ↦ ?_, fun R k k' e₁ e₂ ↦ ?_,
    fun R k e₁ e₂ ↦ ?_⟩
  · have hl (k) : ∃ l : R ⟶ ⟨FinitePointed.obj 1, w k⟩,
        proj l = wedgeLift (proj f) (proj g) ≫ ρ (wedge M N) k ∧
        (∀ i hi, l = f ≫ q k i hi) ∧ ∀ i hi, l = g ≫ q' k i hi := by
      obtain ⟨c, hc⟩ : ∃ c, wedgeEquiv M N k = c := ⟨_, rfl⟩
      rcases c with i | i
      · refine ⟨f ≫ q k i hc, ?_, fun j hj ↦ (by cases hc.symm.trans hj; rfl),
          fun j hj ↦ (by cases hc.symm.trans hj)⟩
        rw [proj_comp, (hq k i hc).1, ρ_wedge_of_inl hc, wedgeLift_fst_assoc]
      · refine ⟨g ≫ q' k i hc, ?_, fun j hj ↦ (by cases hc.symm.trans hj),
          fun j hj ↦ (by cases hc.symm.trans hj; rfl)⟩
        rw [proj_comp, (hq' k i hc).1, ρ_wedge_of_inr hc, wedgeLift_snd_assoc hd]
    choose l hl hl₁ hl₂ using hl
    obtain ⟨k, hk, hk'⟩ := ax.exists_hom hψ (A := R) (wedgeLift (proj f) (proj g)) l hl
    refine ⟨k, ax.hom_ext (fun i ↦ hq _ i (Equiv.apply_symm_apply _ _)) ?_ fun i ↦ ?_,
      ax.hom_ext (fun i ↦ hq' _ i (Equiv.apply_symm_apply _ _)) ?_ fun i ↦ ?_⟩
    · rw [proj_comp, hk, ha, wedgeLift_fst]
    · rw [Category.assoc, hqa, hk', ← hl₁]
    · rw [proj_comp, hk, hb, wedgeLift_snd hd]
    · rw [Category.assoc, hqb, hk', ← hl₂]
  · refine ax.hom_ext hψ (wedge_hom_ext ?_ ?_) fun k' ↦ ?_
    · rw [← ha, ← proj_comp, ← proj_comp, e₁]
    · rw [← hb, ← proj_comp, ← proj_comp, e₂]
    · rcases hi : wedgeEquiv M N k' with i | i
      · rw [← hqa k' i hi, ← Category.assoc, e₁, Category.assoc]
      · rw [← hqb k' i hi, ← Category.assoc, e₂, Category.assoc]
  · refine ax.isCocartesian_of_comp hψ fun k' ↦ ?_
    rcases hi : wedgeEquiv M N k' with i | i
    · rw [← hqa k' i hi, ← Category.assoc]
      exact e₁.comp (hq k' i hi).2
    · rw [← hqb k' i hi, ← Category.assoc]
      exact e₂.comp (hq' k' i hi).2

end IsSymmetricMonoidal

/-! ### The symmetric monoidal category of all objects -/

variable (F) in
/-- A choice of sums and of an object over `⟨0⟩`. -/
structure Sums where
  /-- The sum. -/
  sum (P Q : Total F) : F (wedge P.base Q.base)
  /-- The projection to the first summand. -/
  fst (P Q : Total F) : (⟨_, sum P Q⟩ : Total F) ⟶ P
  /-- The projection to the second summand. -/
  snd (P Q : Total F) : (⟨_, sum P Q⟩ : Total F) ⟶ Q
  proj_fst (P Q : Total F) : proj (fst P Q) = wedgeFst P.base Q.base
  proj_snd (P Q : Total F) : proj (snd P Q) = wedgeSnd P.base Q.base
  isCocartesian_fst (P Q : Total F) : IsCocartesian (fst P Q)
  isCocartesian_snd (P Q : Total F) : IsCocartesian (snd P Q)
  exists_lift {P Q R : Total F} (f : R ⟶ P) (g : R ⟶ Q) (h : DisjointSupport (proj f) (proj g)) :
    ∃ k : R ⟶ ⟨_, sum P Q⟩, k ≫ fst P Q = f ∧ k ≫ snd P Q = g
  hom_ext {P Q R : Total F} {k k' : R ⟶ ⟨_, sum P Q⟩} (h₁ : k ≫ fst P Q = k' ≫ fst P Q)
    (h₂ : k ≫ snd P Q = k' ≫ snd P Q) : k = k'
  isCocartesian {P Q R : Total F} {k : R ⟶ ⟨_, sum P Q⟩} (h₁ : IsCocartesian (k ≫ fst P Q))
    (h₂ : IsCocartesian (k ≫ snd P Q)) : IsCocartesian k
  /-- The object over `⟨0⟩`. -/
  zero : F (FinitePointed.obj 0)
  /-- The morphism to the object over `⟨0⟩`. -/
  toZero (R : Total F) : R ⟶ ⟨_, zero⟩
  toZero_unique {R : Total F} (f g : R ⟶ ⟨_, zero⟩) : f = g

/-- A morphism to `⟨0⟩` is constant. -/
theorem toFun_zero {R : FinitePointed.{u}} (f : R ⟶ FinitePointed.obj 0)
    (x : Option (ULift.{u} (Fin R.arity))) : f.toFun x = none := by
  rcases h : f.toFun x with _ | ⟨⟨i, hi⟩⟩
  · rfl
  · exact absurd hi (Nat.not_lt_zero _)

theorem hom_zero_ext {R : FinitePointed.{u}} (f g : R ⟶ FinitePointed.obj 0) : f = g :=
  hom_ext_some fun _ ↦ (toFun_zero f _).trans (toFun_zero g _).symm

/-- Sums of objects can be chosen. -/
theorem IsSymmetricMonoidal.nonempty_sums (ax : IsSymmetricMonoidal F) : Nonempty (Sums F) := by
  choose s a b h₁ h₂ h₃ h₄ h₅ using ax.exists_sum
  obtain ⟨u, φ, hφ⟩ := ax.exists_object (FinitePointed.obj 0) fun i ↦ i.down.elim0
  choose z _ using fun R : Total F ↦ ax.exists_hom hφ (A := R) ⟨fun _ ↦ none, rfl⟩
    (fun i ↦ i.down.elim0) fun i ↦ i.down.elim0
  exact ⟨{
    sum := s
    fst := a
    snd := b
    proj_fst P Q := (h₁ P Q).1
    proj_snd P Q := (h₁ P Q).2
    isCocartesian_fst P Q := (h₂ P Q).1
    isCocartesian_snd P Q := (h₂ P Q).2
    exists_lift := h₃ _ _ _
    hom_ext := h₄ _ _ _ _ _
    isCocartesian := h₅ _ _ _ _
    zero := u
    toZero := z
    toZero_unique f g := ax.hom_ext hφ (hom_zero_ext _ _) fun i ↦ i.down.elim0 }⟩

/-- Disjoint supports are preserved by composition on the left. -/
theorem disjointSupport_precomp {P Q R : Total F} {f : A ⟶ P} {g : A ⟶ Q}
    (h : DisjointSupport (proj f) (proj g)) (k : R ⟶ A) :
    DisjointSupport (proj (k ≫ f)) (proj (k ≫ g)) := by
  rw [proj_comp, proj_comp]
  exact h.precomp _

/-- Disjoint supports are preserved by composition on the right. -/
theorem disjointSupport_postcomp {P Q P' Q' : Total F} {f : A ⟶ P} {g : A ⟶ Q}
    (h : DisjointSupport (proj f) (proj g)) (k : P ⟶ P') (l : Q ⟶ Q') :
    DisjointSupport (proj (f ≫ k)) (proj (g ≫ l)) := by
  rw [proj_comp, proj_comp]
  exact h.postcomp _ _

namespace Sums

variable (Z : Sums F) {P Q R P' Q' : Total F}

/-- The sum of two objects. -/
abbrev obj (P Q : Total F) : Total F := ⟨_, Z.sum P Q⟩

/-- The object over `⟨0⟩`. -/
abbrev unit : Total F := ⟨_, Z.zero⟩

/-- The projections of a sum have disjoint supports. -/
theorem disjointSupport (P Q : Total F) :
    DisjointSupport (proj (Z.fst P Q)) (proj (Z.snd P Q)) := by
  rw [Z.proj_fst, Z.proj_snd]
  exact .wedge _ _

/-- A morphism to the unit has support disjoint from every other morphism. -/
theorem disjointSupport_unit (f : R ⟶ Z.unit) (g : R ⟶ Q) : DisjointSupport (proj f) (proj g) :=
  fun _ ↦ Or.inl (toFun_zero _ _)

/-- The morphism to a sum with given components. -/
noncomputable def lift (f : R ⟶ P) (g : R ⟶ Q) (h : DisjointSupport (proj f) (proj g)) :
    R ⟶ Z.obj P Q :=
  (Z.exists_lift f g h).choose

@[reassoc (attr := simp)]
theorem lift_fst (f : R ⟶ P) (g : R ⟶ Q) (h : DisjointSupport (proj f) (proj g)) :
    Z.lift f g h ≫ Z.fst P Q = f :=
  (Z.exists_lift f g h).choose_spec.1

@[reassoc (attr := simp)]
theorem lift_snd (f : R ⟶ P) (g : R ⟶ Q) (h : DisjointSupport (proj f) (proj g)) :
    Z.lift f g h ≫ Z.snd P Q = g :=
  (Z.exists_lift f g h).choose_spec.2

/-- A morphism has support disjoint from that of a morphism to a sum if this holds for both
components. -/
theorem disjointSupport_of_comp {a : A ⟶ R} {k : A ⟶ Z.obj P Q}
    (h₁ : DisjointSupport (proj a) (proj (k ≫ Z.fst P Q)))
    (h₂ : DisjointSupport (proj a) (proj (k ≫ Z.snd P Q))) :
    DisjointSupport (proj a) (proj k) := by
  intro i
  rcases h₁ i with h | h
  · exact Or.inl h
  rcases h₂ i with h' | h'
  · exact Or.inl h'
  rw [proj_comp, Z.proj_fst] at h
  rw [proj_comp, Z.proj_snd] at h'
  exact Or.inr (eq_none_of_wedgeFst_of_wedgeSnd h h')

/-- The sum of two morphisms. -/
noncomputable def map (f : P ⟶ P') (g : Q ⟶ Q') : Z.obj P Q ⟶ Z.obj P' Q' :=
  Z.lift (Z.fst P Q ≫ f) (Z.snd P Q ≫ g) (disjointSupport_postcomp (Z.disjointSupport P Q) f g)

@[reassoc (attr := simp)]
theorem map_fst (f : P ⟶ P') (g : Q ⟶ Q') : Z.map f g ≫ Z.fst P' Q' = Z.fst P Q ≫ f :=
  Z.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem map_snd (f : P ⟶ P') (g : Q ⟶ Q') : Z.map f g ≫ Z.snd P' Q' = Z.snd P Q ≫ g :=
  Z.lift_snd _ _ _

/-- The associator. -/
noncomputable def associator (P Q R : Total F) : Z.obj (Z.obj P Q) R ≅ Z.obj P (Z.obj Q R) :=
  have h₁ : DisjointSupport (proj (Z.fst (Z.obj P Q) R ≫ Z.snd P Q)) (proj (Z.snd _ R)) := by
    simpa using disjointSupport_postcomp (Z.disjointSupport (Z.obj P Q) R) (Z.snd P Q) (𝟙 _)
  have h₂ : DisjointSupport (proj (Z.fst P (Z.obj Q R))) (proj (Z.snd P _ ≫ Z.fst Q R)) := by
    simpa using disjointSupport_postcomp (Z.disjointSupport P (Z.obj Q R)) (𝟙 _) (Z.fst Q R)
  { hom := Z.lift (Z.fst _ _ ≫ Z.fst _ _) (Z.lift (Z.fst _ _ ≫ Z.snd _ _) (Z.snd _ _) h₁)
      (Z.disjointSupport_of_comp
        (by simpa using disjointSupport_precomp (Z.disjointSupport P Q) _)
        (by simpa using
          disjointSupport_postcomp (Z.disjointSupport (Z.obj P Q) R) (Z.fst P Q) (𝟙 _)))
    inv := Z.lift (Z.lift (Z.fst _ _) (Z.snd _ _ ≫ Z.fst _ _) h₂) (Z.snd _ _ ≫ Z.snd _ _)
      (Z.disjointSupport_of_comp
        (by simpa using
          (disjointSupport_postcomp (Z.disjointSupport P (Z.obj Q R)) (𝟙 _) (Z.snd Q R)).symm)
        (by simpa using (disjointSupport_precomp (Z.disjointSupport Q R) _).symm)).symm
    hom_inv_id := Z.hom_ext (Z.hom_ext (by simp) (by simp)) (by simp)
    inv_hom_id := Z.hom_ext (by simp) (Z.hom_ext (by simp) (by simp)) }

/-- The left unitor. -/
noncomputable def leftUnitor (P : Total F) : Z.obj Z.unit P ≅ P where
  hom := Z.snd _ _
  inv := Z.lift (Z.toZero P) (𝟙 P) (Z.disjointSupport_unit _ _)
  hom_inv_id := Z.hom_ext (Z.toZero_unique _ _) (by simp)
  inv_hom_id := by simp

/-- The right unitor. -/
noncomputable def rightUnitor (P : Total F) : Z.obj P Z.unit ≅ P where
  hom := Z.fst _ _
  inv := Z.lift (𝟙 P) (Z.toZero P) (Z.disjointSupport_unit _ _).symm
  hom_inv_id := Z.hom_ext (by simp) (Z.toZero_unique _ _)
  inv_hom_id := by simp

/-- The braiding. -/
noncomputable def braiding (P Q : Total F) : Z.obj P Q ≅ Z.obj Q P where
  hom := Z.lift (Z.snd _ _) (Z.fst _ _) (Z.disjointSupport _ _).symm
  inv := Z.lift (Z.snd _ _) (Z.fst _ _) (Z.disjointSupport _ _).symm
  hom_inv_id := Z.hom_ext (by simp) (by simp)
  inv_hom_id := Z.hom_ext (by simp) (by simp)

/-- The monoidal category of all objects, with sums as the tensor product. -/
noncomputable abbrev monoidalCategory : MonoidalCategory (Total F) where
  tensorObj := Z.obj
  tensorUnit := Z.unit
  tensorHom f g := Z.map f g
  whiskerLeft P _ _ g := Z.map (𝟙 P) g
  whiskerRight f Q := Z.map f (𝟙 Q)
  associator := Z.associator
  leftUnitor := Z.leftUnitor
  rightUnitor := Z.rightUnitor
  tensorHom_def f g := Z.hom_ext (by simp) (by simp)
  id_tensorHom_id P Q := Z.hom_ext (by simp) (by simp)
  tensorHom_comp_tensorHom f g h k := Z.hom_ext (by simp) (by simp)
  whiskerLeft_id P Q := Z.hom_ext (by simp) (by simp)
  id_whiskerRight P Q := Z.hom_ext (by simp) (by simp)
  associator_naturality f g h := Z.hom_ext (by simp [associator])
    (Z.hom_ext (by simp [associator]) (by simp [associator]))
  leftUnitor_naturality f := by simp [leftUnitor]
  rightUnitor_naturality f := by simp [rightUnitor]
  pentagon P Q R S := Z.hom_ext (by simp [associator]) (Z.hom_ext (by simp [associator])
    (Z.hom_ext (by simp [associator]) (by simp [associator])))
  triangle P Q := Z.hom_ext (by simp [associator, rightUnitor])
    (by simp [associator, leftUnitor])

/-- The symmetric monoidal category of all objects. -/
noncomputable abbrev symmetricCategory : @SymmetricCategory (Total F) _ Z.monoidalCategory :=
  letI := Z.monoidalCategory
  { braiding := Z.braiding
    braiding_naturality_right := fun P Q R f ↦
      show Z.map (𝟙 P) f ≫ (Z.braiding _ _).hom = (Z.braiding _ _).hom ≫ Z.map f (𝟙 P) from
        Z.hom_ext (by simp [braiding]) (by simp [braiding])
    braiding_naturality_left := fun f R ↦
      show Z.map f (𝟙 R) ≫ (Z.braiding _ _).hom = (Z.braiding _ _).hom ≫ Z.map (𝟙 R) f from
        Z.hom_ext (by simp [braiding]) (by simp [braiding])
    hexagon_forward := fun P Q R ↦
      show (Z.associator P Q R).hom ≫ (Z.braiding P (Z.obj Q R)).hom ≫ (Z.associator Q R P).hom =
        Z.map (Z.braiding P Q).hom (𝟙 R) ≫ (Z.associator Q P R).hom ≫
          Z.map (𝟙 Q) (Z.braiding P R).hom from
        Z.hom_ext (by simp [associator, braiding])
          (Z.hom_ext (by simp [associator, braiding]) (by simp [associator, braiding]))
    hexagon_reverse := fun P Q R ↦
      show (Z.associator P Q R).inv ≫ (Z.braiding (Z.obj P Q) R).hom ≫ (Z.associator R P Q).inv =
        Z.map (𝟙 P) (Z.braiding Q R).hom ≫ (Z.associator P R Q).inv ≫
          Z.map (Z.braiding P R).hom (𝟙 Q) from
        Z.hom_ext (Z.hom_ext (by simp [associator, braiding]) (by simp [associator, braiding]))
          (by simp [associator, braiding])
    symmetry := fun P Q ↦ (Z.braiding P Q).hom_inv_id }

/-- The coCartesian morphisms over active morphisms. -/
def univ (F : FinitePointed.{u} → Type w) [PointedFamily.{w, v} F] :
    MorphismProperty (Total F) :=
  fun _ _ f ↦ IsCocartesian f ∧ (proj f).toFun ⁻¹' {none} = {none}

/-- Isomorphisms are universal. -/
theorem univ_iso (f : A ≅ B) : univ F f.hom :=
  ⟨.of_iso f, active_iso _ _ ⟨proj f.hom, proj f.inv, by rw [← proj_comp, f.hom_inv_id, proj_id],
    by rw [← proj_comp, f.inv_hom_id, proj_id]⟩⟩

/-- Universal morphisms are closed under composition. -/
theorem univ_comp {f : A ⟶ B} {g : B ⟶ D} (hf : univ F f) (hg : univ F g) : univ F (f ≫ g) :=
  ⟨hf.1.comp hg.1, by rw [proj_comp]; exact active_comp _ _ _ _ _ hf.2 hg.2⟩

/-- The sum of two active morphisms is active. -/
theorem active_map {f : P ⟶ P'} {g : Q ⟶ Q'} (hf : (proj f).toFun ⁻¹' {none} = {none})
    (hg : (proj g).toFun ⁻¹' {none} = {none}) : (proj (Z.map f g)).toFun ⁻¹' {none} = {none} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨(proj _).map_point, fun x hx ↦ ?_⟩
  have e₁ : proj (Z.map f g) ≫ wedgeFst _ _ = wedgeFst _ _ ≫ proj f := by
    rw [← Z.proj_fst, ← Z.proj_fst, ← proj_comp, ← proj_comp, Z.map_fst]
  have e₂ : proj (Z.map f g) ≫ wedgeSnd _ _ = wedgeSnd _ _ ≫ proj g := by
    rw [← Z.proj_snd, ← Z.proj_snd, ← proj_comp, ← proj_comp, Z.map_snd]
  have h₁ : (wedgeFst P.base Q.base ≫ proj f).toFun x = none := by
    rw [← e₁]
    exact (congrArg (wedgeFst _ _).toFun hx).trans (wedgeFst _ _).map_point
  have h₂ : (wedgeSnd P.base Q.base ≫ proj g).toFun x = none := by
    rw [← e₂]
    exact (congrArg (wedgeSnd _ _).toFun hx).trans (wedgeSnd _ _).map_point
  exact eq_none_of_wedgeFst_of_wedgeSnd (hf.subset h₁) (hg.subset h₂)

/-- Universal morphisms are closed under sums. -/
theorem univ_map {f : P ⟶ P'} {g : Q ⟶ Q'} (hf : univ F f) (hg : univ F g) :
    univ F (Z.map f g) :=
  ⟨Z.isCocartesian (by rw [Z.map_fst]; exact (Z.isCocartesian_fst _ _).comp hf.1)
    (by rw [Z.map_snd]; exact (Z.isCocartesian_snd _ _).comp hg.1), Z.active_map hf.2 hg.2⟩

/-- The universal morphisms form a monoidal property of morphisms. -/
theorem isMonoidal_univ :
    letI := Z.monoidalCategory
    (univ F).IsMonoidal :=
  letI := Z.monoidalCategory
  have : (univ F).IsMultiplicative :=
    { id_mem := fun A ↦ univ_iso (Iso.refl A)
      comp_mem := fun _ _ ↦ univ_comp }
  .mk' _ fun _ _ ↦ Z.univ_map

end Sums

/-! ### Tensor products of objects over one point -/

/-- Active morphisms to an object over `⟨1⟩` are unique on finite pointed sets. -/
public theorem eq_of_active {M N : FinitePointed.{u}} (hN : N = FinitePointed.obj 1) {f g : M ⟶ N}
    (hf : f.toFun ⁻¹' {none} = {none}) (hg : g.toFun ⁻¹' {none} = {none}) : f = g := by
  subst hN
  rw [eq_toOne hf, eq_toOne hg]

namespace TensorData

variable {M : Type u₂} [Category.{v₂} M] {J : M ⥤ Total F} {T : M × M ⥤ M} {e : M}

section

variable (Z : Sums F) (t : TensorData J T e)

/-- The object that stands for a list of two objects is their sum. -/
noncomputable def toSum (x y : M) : t.obj x y ⟶ Z.obj (J.obj x) (J.obj y) :=
  Z.lift (t.fst x y) (t.snd x y) (t.disjointSupport x y)

/-- The object `t.obj x y` is the sum of `x` and `y`. -/
theorem isIso_toSum (x y : M) : IsIso (t.toSum Z x y) := by
  have h : proj (t.toSum Z x y) = wedgeLift (proj (t.fst x y)) (proj (t.snd x y)) := by
    refine wedge_hom_ext ?_ ?_
    · rw [wedgeLift_fst, ← Z.proj_fst, ← proj_comp, toSum, Z.lift_fst]
    · rw [wedgeLift_snd (t.disjointSupport x y), ← Z.proj_snd, ← proj_comp, toSum, Z.lift_snd]
  exact (Z.isCocartesian (by rw [toSum, Z.lift_fst]; exact t.isCocartesian_fst x y)
    (by rw [toSum, Z.lift_snd]; exact t.isCocartesian_snd x y)).isIso (h ▸ t.isIso_wedgeLift x y)

end

/-- Let the category over finite pointed sets be symmetric monoidal. Let `J` be an equivalence from
`M` to the category of objects over `⟨1⟩` and active morphisms. If a functor `T : M × M ⥤ M` and an
object `e` are given by coCartesian morphisms over active morphisms, then they are the tensor
product and the unit of a symmetric monoidal structure on `M`.

The structure isomorphisms are determined by the following laws. Here `n` and `m` are the morphisms
`one` and `mul`, with the unit and the tensor product of the new structure in their types.
* If `s` exchanges the two entries of a list, then `s` followed by `m` is `m` followed by the
  braiding.
* If `s` is the identity in one entry and factors through `n` in the other entry, then `s` followed
  by `m` is the inverse of a unitor.
* The two ways to multiply the entries `x`, `y`, `z` of one object `w` differ by the associator. -/
public theorem exists_symmetricCategory (ax : IsSymmetricMonoidal F)
    (hJ : ∀ x, (J.obj x).base = FinitePointed.obj 1)
    (hJ' : ∀ {x y : M} (m : x ⟶ y), (proj (J.map m)).toFun ⁻¹' {none} = {none}) [J.Faithful]
    (hJ'' : ∀ {x y : M} (g : J.obj x ⟶ J.obj y), (proj g).toFun ⁻¹' {none} = {none} →
      ∃ m, J.map m = g) (t : TensorData J T e) :
    ∃ (_ : MonoidalCategory M) (_ : SymmetricCategory M), 𝟙_ M = e ∧ tensor M = T ∧
      ∃ (n : (⟨_, t.empty⟩ : Total F) ⟶ J.obj (𝟙_ M)) (m : ∀ x y : M, t.obj x y ⟶ J.obj (x ⊗ y)),
        n ≍ t.one ∧ (∀ x y, m x y ≍ t.mul x y) ∧
        (∀ x y (s : t.obj x y ⟶ t.obj y x), s ≫ t.fst y x = t.snd x y →
          s ≫ t.snd y x = t.fst x y → m x y ≫ J.map (β_ x y).hom = s ≫ m y x) ∧
        (∀ x (r : J.obj x ⟶ ⟨_, t.empty⟩) (s : J.obj x ⟶ t.obj (𝟙_ _) x),
          s ≫ t.fst _ x = r ≫ n → s ≫ t.snd _ x = 𝟙 _ → s ≫ m _ x ≫ J.map (λ_ x).hom = 𝟙 _) ∧
        (∀ x (r : J.obj x ⟶ ⟨_, t.empty⟩) (s : J.obj x ⟶ t.obj x (𝟙_ _)),
          s ≫ t.fst x _ = 𝟙 _ → s ≫ t.snd x _ = r ≫ n → s ≫ m x _ ≫ J.map (ρ_ x).hom = 𝟙 _) ∧
        ∀ x y z w (f : w ⟶ t.obj x y) (g : w ⟶ t.obj (x ⊗ y) z) (h : w ⟶ t.obj y z)
          (k : w ⟶ t.obj x (y ⊗ z)), g ≫ t.fst _ z = f ≫ m x y → k ≫ t.snd x _ = h ≫ m y z →
            k ≫ t.fst x _ = f ≫ t.fst x y → h ≫ t.fst y z = f ≫ t.snd x y →
              h ≫ t.snd y z = g ≫ t.snd _ z →
                g ≫ m _ z ≫ J.map (α_ x y z).hom = k ≫ m x _ := by
  obtain ⟨Z⟩ := ax.nonempty_sums
  let c (x y) := t.toSum Z x y
  have hc₁ (x y) : c x y ≫ Z.fst _ _ = t.fst x y := Z.lift_fst _ _ _
  have hc₂ (x y) : c x y ≫ Z.snd _ _ = t.snd x y := Z.lift_snd _ _ _
  have hc (x y) : IsIso (c x y) := t.isIso_toSum Z x y
  obtain ⟨φ, hφ⟩ : ∃ φ : ∀ i : ULift.{u} (Fin 0), (⟨_, t.empty⟩ : Total F) ⟶
      ⟨FinitePointed.obj 1, i.down.elim0⟩,
      ∀ i, proj (φ i) = ρ (FinitePointed.obj 0) i ∧ IsCocartesian (φ i) :=
    ⟨fun i ↦ i.down.elim0, fun i ↦ i.down.elim0⟩
  have empty_ext {R : Total F} (f g : R ⟶ ⟨_, t.empty⟩) : f = g :=
    ax.hom_ext hφ (hom_zero_ext _ _) fun i ↦ i.down.elim0
  obtain ⟨q, -, -⟩ := ax.exists_hom hφ (A := Z.unit) (𝟙 _) (fun i ↦ i.down.elim0)
    fun i ↦ i.down.elim0
  have hq : IsIso q := ⟨Z.toZero _, Z.toZero_unique _ _, empty_ext _ _⟩
  have hv (x y) : Sums.univ F (inv (c x y) ≫ t.mul x y) :=
    Sums.univ_comp (Sums.univ_iso (asIso (c x y)).symm) ⟨t.isCocartesian_mul x y, t.active_mul x y⟩
  let _ := Z.monoidalCategory
  let _ := Z.symmetricCategory
  let R : UniversalTensor J T e :=
    { univ := Sums.univ F
      isMonoidal := Z.isMonoidal_univ
      univ_iso := Sums.univ_iso
      exists_map := fun {A x y} f g hf hg ↦ by
        have h₁ : (eqToHom ((hJ x).trans (hJ y).symm)).toFun ⁻¹' {none} = {none} :=
          active_iso _ _ (eqToIso ((hJ x).trans (hJ y).symm))
        obtain ⟨χ, ⟨h₂, h₃⟩, -⟩ := hf.1 (J.obj y) (eqToHom ((hJ x).trans (hJ y).symm)) g
          (eq_of_active (hJ y) hg.2 (active_comp _ _ _ _ _ hf.2 h₁))
        obtain ⟨k, hk⟩ := hJ'' χ (by rw [h₂]; exact h₁)
        exact ⟨k, by rw [hk, h₃]⟩
      hom_ext := fun {A x y f} hf {m m'} h ↦
        J.map_injective (hf.1.hom_ext (eq_of_active (hJ y) (hJ' m) (hJ' m')) h)
      mul := fun x y ↦ inv (c x y) ≫ t.mul x y
      univ_mul := hv
      mul_natural := fun {x y x' y'} f g ↦ by
        obtain ⟨σ, h₁, h₂, h₃⟩ := t.natural f g
        have h₄ : c x y ≫ Z.map (J.map f) (J.map g) = σ ≫ c x' y' := by
          refine Z.hom_ext ?_ ?_
          · rw [Category.assoc, Z.map_fst, reassoc_of% hc₁, Category.assoc, hc₁, h₁]
          · rw [Category.assoc, Z.map_snd, reassoc_of% hc₂, Category.assoc, hc₂, h₂]
        change _ = Z.map (J.map f) (J.map g) ≫ inv (c x' y') ≫ t.mul x' y'
        rw [← cancel_epi (c x y), Category.assoc, IsIso.hom_inv_id_assoc, ← h₃, reassoc_of% h₄,
          IsIso.hom_inv_id_assoc]
      one := q ≫ t.one
      univ_one := Sums.univ_comp (Sums.univ_iso (asIso q)) ⟨t.isCocartesian_one, by
        refine Set.eq_singleton_iff_unique_mem.2 ⟨(proj _).map_point, ?_⟩
        rintro (_ | i) -
        · rfl
        · exact i.down.elim0⟩ }
  obtain ⟨mo, sy, hu, hT, n₁, v₁, hn₁, hv₁, l₁, l₂, l₃, l₄⟩ :
      ∃ (_ : MonoidalCategory M) (_ : SymmetricCategory M), 𝟙_ M = e ∧ tensor M = T ∧
      ∃ (n₁ : Z.unit ⟶ J.obj (𝟙_ M)) (v₁ : ∀ x y : M, Z.obj (J.obj x) (J.obj y) ⟶ J.obj (x ⊗ y)),
        n₁ ≍ q ≫ t.one ∧ (∀ x y, v₁ x y ≍ inv (c x y) ≫ t.mul x y) ∧
        (∀ x y, v₁ x y ≫ J.map (β_ x y).hom = (Z.braiding _ _).hom ≫ v₁ y x) ∧
        (∀ x, Z.map n₁ (𝟙 _) ≫ v₁ (𝟙_ M) x ≫ J.map (λ_ x).hom = (Z.leftUnitor _).hom) ∧
        (∀ x, Z.map (𝟙 _) n₁ ≫ v₁ x (𝟙_ M) ≫ J.map (ρ_ x).hom = (Z.rightUnitor _).hom) ∧
        ∀ x y z, Z.map (v₁ x y) (𝟙 _) ≫ v₁ (x ⊗ y) z ≫ J.map (α_ x y z).hom =
          (Z.associator _ _ _).hom ≫ Z.map (𝟙 _) (v₁ y z) ≫ v₁ x (y ⊗ z) :=
    R.exists_symmetricCategory
  have ho (x y : M) : x ⊗ y = T.obj (x, y) := congrArg (fun G : M × M ⥤ M ↦ G.obj (x, y)) hT
  have hact (x y) : (proj (c x y ≫ v₁ x y)).toFun ⁻¹' {none} = {none} := by
    have : ∀ {o : M} (_ : o = T.obj (x, y)) (q : Z.obj (J.obj x) (J.obj y) ⟶ J.obj o),
        q ≍ inv (c x y) ≫ t.mul x y → Sums.univ F q := by
      rintro _ rfl q hq
      cases hq
      exact hv x y
    exact (Sums.univ_comp (Sums.univ_iso (asIso (c x y))) (this (ho x y) _ (hv₁ x y))).2
  refine ⟨mo, sy, hu, hT, inv q ≫ n₁, fun x y ↦ c x y ≫ v₁ x y, ?_, fun x y ↦ ?_,
    fun x y s h₁ h₂ ↦ ?_, fun x r s h₁ h₂ ↦ ?_, fun x r s h₁ h₂ ↦ ?_,
    fun x y z w f g h k h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
  · have : ∀ {o : M} (_ : o = e) (r : Z.unit ⟶ J.obj o), r ≍ q ≫ t.one → inv q ≫ r ≍ t.one := by
      rintro _ rfl r hr
      cases hr
      rw [IsIso.inv_hom_id_assoc]
    exact this hu _ hn₁
  · have : ∀ {o : M} (_ : o = T.obj (x, y)) (q : Z.obj (J.obj x) (J.obj y) ⟶ J.obj o),
        q ≍ inv (c x y) ≫ t.mul x y → c x y ≫ q ≍ t.mul x y := by
      rintro _ rfl q hq
      cases hq
      rw [IsIso.hom_inv_id_assoc]
    exact this (ho x y) _ (hv₁ x y)
  · have h : c x y ≫ (Z.braiding _ _).hom = s ≫ c y x := by
      refine Z.hom_ext ?_ ?_
      · simp [Sums.braiding, hc₁, hc₂, h₁]
      · simp [Sums.braiding, hc₁, hc₂, h₂]
    rw [Category.assoc, l₁, reassoc_of% h]
  · have h : s ≫ c (𝟙_ M) x = (Z.leftUnitor _).inv ≫ Z.map n₁ (𝟙 _) := by
      refine Z.hom_ext ?_ ?_
      · simp [Sums.leftUnitor, hc₁, h₁, empty_ext r (Z.toZero _ ≫ q)]
      · simp [Sums.leftUnitor, hc₂, h₂]
    rw [Category.assoc, reassoc_of% h, l₂, Iso.inv_hom_id]
  · have h : s ≫ c x (𝟙_ M) = (Z.rightUnitor _).inv ≫ Z.map (𝟙 _) n₁ := by
      refine Z.hom_ext ?_ ?_
      · simp [Sums.rightUnitor, hc₁, h₁]
      · simp [Sums.rightUnitor, hc₂, h₂, empty_ext r (Z.toZero _ ≫ q)]
    rw [Category.assoc, reassoc_of% h, l₃, Iso.inv_hom_id]
  · have hd : DisjointSupport (proj f) (proj (g ≫ t.snd _ z)) := by
      have := disjointSupport_precomp (t.disjointSupport (x ⊗ y) z) g
      rw [h₁, proj_comp] at this
      exact fun i ↦ (this i).imp (fun h ↦ (hact x y).subset h) id
    let r : w ⟶ Z.obj (Z.obj (J.obj x) (J.obj y)) (J.obj z) :=
      Z.lift (f ≫ c x y) (g ≫ t.snd _ z)
        (by simpa using disjointSupport_postcomp hd (c x y) (𝟙 _))
    have e₁ : g ≫ c (x ⊗ y) z = r ≫ Z.map (v₁ x y) (𝟙 _) := by
      refine Z.hom_ext ?_ ?_
      · simp [hc₁, r, h₁]
      · simp [hc₂, r]
    have e₂ : r ≫ (Z.associator _ _ _).hom ≫ Z.snd _ _ = h ≫ c y z := by
      refine Z.hom_ext ?_ ?_
      · simp [Sums.associator, hc₁, hc₂, r, h₄]
      · simp [Sums.associator, hc₂, r, h₅]
    have e₃ : k ≫ c x (y ⊗ z) = r ≫ (Z.associator _ _ _).hom ≫ Z.map (𝟙 _) (v₁ y z) := by
      refine Z.hom_ext ?_ ?_
      · simp [Sums.associator, hc₁, r, h₃]
      · rw [Category.assoc, hc₂, h₂, Category.assoc, Category.assoc, Z.map_snd, reassoc_of% e₂]
    rw [Category.assoc, reassoc_of% e₁, l₄, reassoc_of% e₃]

end TensorData

end PointedFamily

end HigherAlgebra
