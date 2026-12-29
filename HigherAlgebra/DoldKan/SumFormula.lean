module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma

/-!
# The Dold–Kan construction as a direct sum over surjections

Mathlib's functor `Γ₀` sends a chain complex `K` to a simplicial object whose `n`th term is the
direct sum of the terms `K.X k` over the surjections `[n] ⟶ [k]`. Its structure maps are given
through image factorizations. This file describes them by explicit matrices.

`SumFormula DK` consists of a direct sum decomposition of this form for a functor `DK` from chain
complexes to simplicial objects, such that the matrix of every structure map has the expected
entries. These are an identity, a differential or zero. The functor `Γ₀` has such a
decomposition. A functor has one exactly when it is isomorphic to `Γ₀`, because the inclusions
and the projections of two decompositions define mutually inverse natural maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject
open scoped Simplicial

namespace HigherAlgebra.DoldKan

variable {C : Type*} [Category* C] [Preadditive C]

/-- The surjections in the simplex category with source `[n]`. -/
abbrev SurjectionIndex (n : ℕ) := Σ k : ℕ, {α : ⦋n⦌ ⟶ ⦋k⦌ // Function.Surjective α.toOrderHom}

/-- The surjections with source `[n]` are the indices in Mathlib's definition of a split
simplicial object. -/
def SurjectionIndex.equivIndexSet (n : ℕ) :
    SurjectionIndex n ≃ Splitting.IndexSet (op ⦋n⦌) where
  toFun a := ⟨op ⦋a.1⦌, a.2.1, SimplexCategory.epi_iff_surjective.2 a.2.2⟩
  invFun B := ⟨B.1.unop.len, B.e, SimplexCategory.epi_iff_surjective.1 inferInstance⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (n : ℕ) : Fintype (SurjectionIndex n) :=
  Fintype.ofEquiv _ (SurjectionIndex.equivIndexSet n).symm

/-- A decomposition of the terms of the simplicial objects `DK.obj K` as direct sums of terms of
`K` over surjections, with the matrices of the structure maps and of the maps `DK.map f`. -/
structure SumFormula (DK : ChainComplex C ℕ ⥤ SimplicialObject C) where
  /-- The inclusion of the summand of a surjection. -/
  ι (K : ChainComplex C ℕ) {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (hα : Function.Surjective α.toOrderHom) :
    K.X k ⟶ (DK.obj K) _⦋n⦌
  /-- The projection to the summand of a surjection. -/
  π (K : ChainComplex C ℕ) {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (hα : Function.Surjective α.toOrderHom) :
    (DK.obj K) _⦋n⦌ ⟶ K.X k
  /-- The inclusions form a coproduct. -/
  isColimit (K : ChainComplex C ℕ) (n : ℕ) :
    IsColimit (Cofan.mk ((DK.obj K) _⦋n⦌) fun a : SurjectionIndex n => ι K a.2.1 a.2.2)
  /-- The projections are dual to the inclusions. -/
  ι_π (K : ChainComplex C ℕ) {n k k' : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (α' : ⦋n⦌ ⟶ ⦋k'⦌)
      (hα : Function.Surjective α.toOrderHom) (hα' : Function.Surjective α'.toOrderHom) :
    ι K α hα ≫ π K α' hα' =
      if h : k = k' ∧ ∀ i, (α.toOrderHom i : ℕ) = α'.toOrderHom i then (K.XIsoOfEq h.1).hom
      else 0
  /-- The matrix of a structure map. -/
  ι_map_π (K : ChainComplex C ℕ) {n n' k k' : ℕ} (β : ⦋n'⦌ ⟶ ⦋n⦌) (α : ⦋n⦌ ⟶ ⦋k⦌)
      (α' : ⦋n'⦌ ⟶ ⦋k'⦌) (hα : Function.Surjective α.toOrderHom)
      (hα' : Function.Surjective α'.toOrderHom) :
    ι K α hα ≫ (DK.obj K).map β.op ≫ π K α' hα' =
      if h : k = k' ∧ ∀ i, (α.toOrderHom (β.toOrderHom i) : ℕ) = α'.toOrderHom i then
        (K.XIsoOfEq h.1).hom
      else if k = k' + 1 ∧ ∀ i, (α.toOrderHom (β.toOrderHom i) : ℕ) = α'.toOrderHom i + 1 then
        K.d k k'
      else 0
  /-- The functor acts on each summand separately. -/
  ι_naturality {K K' : ChainComplex C ℕ} (f : K ⟶ K') {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌)
      (hα : Function.Surjective α.toOrderHom) :
    ι K α hα ≫ (DK.map f).app (op ⦋n⦌) = f.f k ≫ ι K' α hα

namespace SumFormula

section Uniqueness

variable {DK DK' : ChainComplex C ℕ ⥤ SimplicialObject C} (s : SumFormula DK)
  (s' : SumFormula DK') (K : ChainComplex C ℕ)

include s in
/-- Maps out of a term of `DK.obj K` are determined on the summands. -/
theorem hom_ext {n : ℕ} {Z : C} {f g : (DK.obj K) _⦋n⦌ ⟶ Z}
    (h : ∀ {k} (α : ⦋n⦌ ⟶ ⦋k⦌) hα, s.ι K α hα ≫ f = s.ι K α hα ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (s.isColimit K n) _ _ fun a => h a.2.1 a.2.2

/-- The projections followed by the inclusions add up to the identity. -/
theorem sum_π_ι (n : ℕ) :
    ∑ a : SurjectionIndex n, s.π K a.2.1 a.2.2 ≫ s.ι K a.2.1 a.2.2 = 𝟙 ((DK.obj K) _⦋n⦌) := by
  classical
  refine s.hom_ext K fun {k} α hα => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single (⟨k, α, hα⟩ : SurjectionIndex n)]
  · simp [reassoc_of% s.ι_π]
  · rintro ⟨k', α', hα'⟩ _ hb
    rw [← Category.assoc, s.ι_π, dite_eq_right, zero_comp]
    rintro ⟨rfl, h⟩
    obtain rfl : α = α' := by ext i; exact h i
    exact hb rfl
  · simp

include s in
/-- Maps into a term of `DK.obj K` are determined by their components. -/
theorem hom_ext_π {n : ℕ} {Z : C} {f g : Z ⟶ (DK.obj K) _⦋n⦌}
    (h : ∀ {k} (α : ⦋n⦌ ⟶ ⦋k⦌) hα, f ≫ s.π K α hα = g ≫ s.π K α hα) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← s.sum_π_ι, Preadditive.comp_sum,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← Category.assoc, h, Category.assoc]

/-- The comparison of the terms of two functors with a decomposition. It is the identity on each
summand. -/
def comparison (n : ℕ) : (DK.obj K) _⦋n⦌ ⟶ (DK'.obj K) _⦋n⦌ :=
  Cofan.IsColimit.desc (s.isColimit K n) fun a => s'.ι K a.2.1 a.2.2

/-- The comparison commutes with the inclusions. -/
@[reassoc (attr := simp)]
theorem ι_comparison {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (hα : Function.Surjective α.toOrderHom) :
    s.ι K α hα ≫ s.comparison s' K n = s'.ι K α hα :=
  Cofan.IsColimit.fac (s.isColimit K n) _ (⟨k, α, hα⟩ : SurjectionIndex n)

/-- The comparison commutes with the projections. -/
@[reassoc (attr := simp)]
theorem comparison_π {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (hα : Function.Surjective α.toOrderHom) :
    s.comparison s' K n ≫ s'.π K α hα = s.π K α hα :=
  s.hom_ext K fun α hα => by rw [ι_comparison_assoc, s.ι_π, s'.ι_π]

/-- The comparisons in the two directions are inverse to each other. -/
@[reassoc (attr := simp)]
theorem comparison_comparison (n : ℕ) : s.comparison s' K n ≫ s'.comparison s K n = 𝟙 _ :=
  s.hom_ext K fun α hα => by simp

/-- The comparison commutes with the structure maps. -/
theorem map_comparison {n n' : ℕ} (β : ⦋n'⦌ ⟶ ⦋n⦌) :
    (DK.obj K).map β.op ≫ s.comparison s' K n' = s.comparison s' K n ≫ (DK'.obj K).map β.op :=
  s.hom_ext K fun α hα => s'.hom_ext_π K fun α' hα' => by
    simp only [Category.assoc, comparison_π, ι_comparison_assoc]
    rw [s.ι_map_π, s'.ι_map_π]

/-- Two functors with a decomposition are isomorphic. -/
def iso : DK ≅ DK' :=
  NatIso.ofComponents (fun K => NatIso.ofComponents
    (fun Δ => ⟨s.comparison s' K Δ.unop.len, s'.comparison s K Δ.unop.len,
      s.comparison_comparison s' K _, s'.comparison_comparison s K _⟩)
    (fun f => s.map_comparison s' K f.unop))
    (fun {K K'} f => by
      ext Δ
      refine s.hom_ext K (n := Δ.unop.len) fun {k} α hα => ?_
      change s.ι K α hα ≫ (DK.map f).app (op ⦋Δ.unop.len⦌) ≫ s.comparison s' K' _ =
        s.ι K α hα ≫ s.comparison s' K _ ≫ (DK'.map f).app (op ⦋Δ.unop.len⦌)
      rw [ι_comparison_assoc, s'.ι_naturality, reassoc_of% s.ι_naturality, ι_comparison])

/-- A decomposition is transported along an isomorphism of functors. -/
def ofIso (e : DK ≅ DK') : SumFormula DK' :=
  have h (K : ChainComplex C ℕ) (Δ : SimplexCategoryᵒᵖ) :
      (e.hom.app K).app Δ ≫ (e.inv.app K).app Δ = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id_app, NatTrans.id_app]
  { ι K n _ α hα := s.ι K α hα ≫ (e.hom.app K).app (op ⦋n⦌)
    π K n _ α hα := (e.inv.app K).app (op ⦋n⦌) ≫ s.π K α hα
    isColimit K n := IsColimit.ofIsoColimit (s.isColimit K n)
      (Cofan.ext ((e.app K).app (op ⦋n⦌)) fun _ => rfl)
    ι_π K _ _ _ α α' hα hα' := by rw [← s.ι_π, Category.assoc, reassoc_of% h]
    ι_map_π K _ _ _ _ β α α' hα hα' := by
      rw [← s.ι_map_π, Category.assoc, (e.inv.app K).naturality_assoc, reassoc_of% h]
    ι_naturality {K K'} f n _ α hα := by
      rw [Category.assoc, ← NatTrans.comp_app, ← e.hom.naturality, NatTrans.comp_app,
        reassoc_of% s.ι_naturality] }

end Uniqueness

section Gamma

variable [HasFiniteCoproducts C] (K : ChainComplex C ℕ)

/-- The inclusion of the summand of a surjection in `Γ₀.obj K`. -/
noncomputable def gammaι {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (hα : Function.Surjective α.toOrderHom) :
    K.X k ⟶ (Γ₀.obj K : SimplicialObject C) _⦋n⦌ :=
  ((Γ₀.splitting K).cofan (op ⦋n⦌)).inj (SurjectionIndex.equivIndexSet n ⟨k, α, hα⟩)

/-- The projection from `Γ₀.obj K` to the summand of a surjection. -/
noncomputable def gammaπ {n k : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (_ : Function.Surjective α.toOrderHom) :
    (Γ₀.obj K : SimplicialObject C) _⦋n⦌ ⟶ K.X k :=
  (Γ₀.splitting K).desc (op ⦋n⦌) fun B =>
    if h : B.1.unop.len = k ∧ ∀ i, (B.e.toOrderHom i : ℕ) = α.toOrderHom i then
      (K.XIsoOfEq h.1).hom
    else 0

/-- The projections from `Γ₀.obj K` are dual to the inclusions. -/
theorem gammaι_π {n k k' : ℕ} (α : ⦋n⦌ ⟶ ⦋k⦌) (α' : ⦋n⦌ ⟶ ⦋k'⦌)
    (hα : Function.Surjective α.toOrderHom) (hα' : Function.Surjective α'.toOrderHom) :
    gammaι K α hα ≫ gammaπ K α' hα' =
      if h : k = k' ∧ ∀ i, (α.toOrderHom i : ℕ) = α'.toOrderHom i then (K.XIsoOfEq h.1).hom
      else 0 :=
  (Γ₀.splitting K).ι_desc (op ⦋n⦌) _ _

/-- A structure map of `Γ₀.obj K` on a summand, computed with any factorization into a surjection
and an injection. -/
theorem gammaι_map {n n' k m : ℕ} (β : ⦋n'⦌ ⟶ ⦋n⦌) (α : ⦋n⦌ ⟶ ⦋k⦌)
    (hα : Function.Surjective α.toOrderHom) (e : ⦋n'⦌ ⟶ ⦋m⦌)
    (he : Function.Surjective e.toOrderHom) (i : ⦋m⦌ ⟶ ⦋k⦌) [hi : Mono i] (fac : e ≫ i = β ≫ α) :
    gammaι K α hα ≫ (Γ₀.obj K).map β.op = Γ₀.Obj.Termwise.mapMono K i ≫ gammaι K e he :=
  have : Epi e := SimplexCategory.epi_iff_surjective.2 he
  @Γ₀.Obj.map_on_summand C _ _ K _ (op ⦋n⦌) (op ⦋n'⦌)
    (SurjectionIndex.equivIndexSet n ⟨k, α, hα⟩) β.op ⦋m⦌ e i this hi fac

/-- The matrix of a structure map of `Γ₀.obj K`. -/
theorem gammaι_map_π {n n' k k' : ℕ} (β : ⦋n'⦌ ⟶ ⦋n⦌) (α : ⦋n⦌ ⟶ ⦋k⦌) (α' : ⦋n'⦌ ⟶ ⦋k'⦌)
    (hα : Function.Surjective α.toOrderHom) (hα' : Function.Surjective α'.toOrderHom) :
    gammaι K α hα ≫ (Γ₀.obj K).map β.op ≫ gammaπ K α' hα' =
      if h : k = k' ∧ ∀ i, (α.toOrderHom (β.toOrderHom i) : ℕ) = α'.toOrderHom i then
        (K.XIsoOfEq h.1).hom
      else if k = k' + 1 ∧ ∀ i, (α.toOrderHom (β.toOrderHom i) : ℕ) = α'.toOrderHom i + 1 then
        K.d k k'
      else 0 := by
  have δ₀ {l : ℕ} (x : Fin (l + 1)) :
      ((SimplexCategory.δ (0 : Fin (l + 2))).toOrderHom x : ℕ) = x + 1 :=
    congrArg Fin.val (Fin.zero_succAbove x)
  split_ifs with h₁ h₂
  · obtain ⟨rfl, h⟩ := h₁
    have fac : α' ≫ 𝟙 _ = β ≫ α := by ext x; exact (h x).symm
    rw [← Category.assoc, gammaι_map K β α hα α' hα' (𝟙 _) fac, Category.assoc, gammaι_π,
      Γ₀.Obj.Termwise.mapMono_id]
    simp
  · obtain ⟨rfl, h⟩ := h₂
    have fac : α' ≫ SimplexCategory.δ 0 = β ≫ α := by
      ext x; exact (δ₀ _).trans (h x).symm
    rw [← Category.assoc, gammaι_map K β α hα α' hα' _ fac, Category.assoc, gammaι_π,
      Γ₀.Obj.Termwise.mapMono_δ₀]
    simp
  · obtain ⟨m, e, i, he, hi, fac⟩ : ∃ (m : ℕ) (e : ⦋n'⦌ ⟶ ⦋m⦌) (i : ⦋m⦌ ⟶ ⦋k⦌),
        Function.Surjective e.toOrderHom ∧ Mono i ∧ e ≫ i = β ≫ α :=
      ⟨(image (β ≫ α)).len, factorThruImage (β ≫ α), image.ι (β ≫ α),
        SimplexCategory.epi_iff_surjective.1 inferInstance, inferInstance, image.fac _⟩
    have val (x) : α.toOrderHom (β.toOrderHom x) = i.toOrderHom (e.toOrderHom x) :=
      (congrArg (fun g : ⦋n'⦌ ⟶ ⦋k⦌ => g.toOrderHom x) fac).symm
    rw [← Category.assoc, gammaι_map K β α hα e he i fac, Category.assoc, gammaι_π]
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      rw [Γ₀.Obj.Termwise.mapMono_eq_zero K i, zero_comp]
      · intro hk
        obtain rfl : k = m := congrArg SimplexCategory.len hk
        obtain rfl := SimplexCategory.eq_id_of_mono i
        exact h₁ ⟨rfl, fun x => (congrArg Fin.val (val x)).trans (h x)⟩
      · intro hi
        obtain rfl : k = m + 1 := hi.1
        obtain rfl := hi.eq_δ₀
        exact h₂ ⟨rfl, fun x => by rw [val, δ₀, h]⟩
    · rw [comp_zero]

variable (C) in
/-- The decomposition of Mathlib's functor `Γ₀`. -/
noncomputable def gamma : SumFormula (Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C) where
  ι K _ _ := gammaι K
  π K _ _ := gammaπ K
  isColimit K n := Cofan.IsColimit.mk _
    (fun s => (Γ₀.splitting K).desc (op ⦋n⦌) fun B =>
      s.inj ((SurjectionIndex.equivIndexSet n).symm B))
    (fun _ a => (Γ₀.splitting K).ι_desc (op ⦋n⦌) _ (SurjectionIndex.equivIndexSet n a))
    (fun s _ hm => (Γ₀.splitting K).hom_ext' _ _ fun B =>
      (hm ((SurjectionIndex.equivIndexSet n).symm B)).trans
        ((Γ₀.splitting K).ι_desc (op ⦋n⦌)
          (fun B => s.inj ((SurjectionIndex.equivIndexSet n).symm B)) B).symm)
  ι_π K _ _ _ := gammaι_π K
  ι_map_π K _ _ _ _ := gammaι_map_π K
  ι_naturality {K _} _ n _ _ _ := (Γ₀.splitting K).ι_desc (op ⦋n⦌) _ _

/-- A functor has a decomposition over surjections with the matrices of `SumFormula` exactly when
it is isomorphic to `Γ₀`. -/
theorem nonempty_iff (DK : ChainComplex C ℕ ⥤ SimplicialObject C) :
    Nonempty (SumFormula DK) ↔ Nonempty (DK ≅ Γ₀) :=
  ⟨fun ⟨s⟩ => ⟨s.iso (gamma C)⟩, fun ⟨e⟩ => ⟨(gamma C).ofIso e.symm⟩⟩

end Gamma

end SumFormula

end HigherAlgebra.DoldKan
