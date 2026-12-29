module

public import HigherAlgebra.Triangulated.ShiftOfEquivalence
public import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# Triangulated categories from a translation functor

A triangulated category in Mathlib carries a coherent shift by the integers. Many sources ask only
for one translation functor `T`, an equivalence from the category to itself, and for a class of
diagrams `X ⟶ Y ⟶ Z ⟶ T X`. `TriangulationAxioms T S` collects the axioms (TR1)–(TR4) in this
form. The main theorem says that they hold exactly when `T` is the shift by one of a triangulated
structure in Mathlib's sense whose distinguished triangles are the diagrams in `S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe v u

namespace HigherAlgebra.Triangulated

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]

/-- The axioms of a triangulated category for a translation functor `T` and a class `S` of
diagrams `X ⟶ Y ⟶ Z ⟶ T X`. -/
structure TriangulationAxioms (T : D ⥤ D)
    (S : ∀ ⦃X Y Z : D⦄, (X ⟶ Y) → (Y ⟶ Z) → (Z ⟶ T.obj X) → Prop) : Prop where
  /-- (TR1), first part. Every map is the first map of a triangle. -/
  exists_triangle : ∀ (X Y : D) (f : X ⟶ Y), ∃ (Z : D) (g : Y ⟶ Z) (h : Z ⟶ T.obj X), S f g h
  /-- (TR1), second part. A diagram isomorphic to a triangle is a triangle. -/
  of_iso : ∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z'),
    f ≫ b.hom = a.hom ≫ f' → g ≫ c.hom = b.hom ≫ g' → h ≫ T.map a.hom = c.hom ≫ h' →
      S f g h → S f' g' h'
  /-- (TR1), third part. An identity extends to a triangle with third object zero. -/
  contractible : ∀ X : D, S (𝟙 X) (0 : X ⟶ 0) (0 : 0 ⟶ T.obj X)
  /-- (TR2). A diagram is a triangle exactly when its rotation is. -/
  rotate_iff : ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X),
    S f g h ↔ S g h (-T.map f)
  /-- (TR3). A map between the first maps of two triangles extends to the triangles. -/
  exists_map : ∀ (X Y Z X' Y' Z' : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X)
    (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (h' : Z' ⟶ T.obj X') (a : X ⟶ X') (b : Y ⟶ Y'),
    S f g h → S f' g' h' → f ≫ b = a ≫ f' →
      ∃ c : Z ⟶ Z', g ≫ c = b ≫ g' ∧ h ≫ T.map a = c ≫ h'
  /-- (TR4), the octahedral axiom. -/
  octahedron : ∀ (X Y Z U V W : D) (f : X ⟶ Y) (u : Y ⟶ U) (d : U ⟶ T.obj X)
    (g : Y ⟶ Z) (v : Z ⟶ V) (d' : V ⟶ T.obj Y) (w : Z ⟶ W) (d'' : W ⟶ T.obj X),
    S f u d → S g v d' → S (f ≫ g) w d'' →
      ∃ (φ : U ⟶ W) (ψ : W ⟶ V) (θ : V ⟶ T.obj U), S φ ψ θ ∧
        u ≫ φ = g ≫ w ∧ φ ≫ d'' = d ∧ w ≫ ψ = v ∧
          ψ ≫ d' = d'' ≫ T.map f ∧ θ = d' ≫ T.map u

/-- The axioms hold for an equivalence `T` exactly when `T` is the shift by one of a triangulated
category whose distinguished triangles are the diagrams in `S`. The shift by all integers and its
additivity are part of the conclusion. -/
theorem triangulationAxioms_iff [HasFiniteProducts D] (T : D ⥤ D) [T.IsEquivalence]
    (S : ∀ ⦃X Y Z : D⦄, (X ⟶ Y) → (Y ⟶ Z) → (Z ⟶ T.obj X) → Prop) :
    TriangulationAxioms T S ↔
      ∃ (_ : HasShift D ℤ) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (P : Pretriangulated D)
        (e : shiftFunctor D (1 : ℤ) ≅ T),
        IsTriangulated D ∧
          ∀ (X Y Z : D) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T.obj X),
            S f g h ↔ Triangle.mk f g (h ≫ e.inv.app X) ∈ P.distinguishedTriangles := by
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6⟩
    obtain ⟨hs, ⟨e⟩⟩ := exists_hasShift_shiftFunctor_one_iso T
    have hadd : ∀ n : ℤ, (shiftFunctor D n).Additive := fun n =>
      Functor.additive_of_preserves_binary_products _
    have : T.Additive := Functor.additive_of_preserves_binary_products T
    have key : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
        S g (h ≫ e.hom.app X) (-T.map f) ↔ S g h ((-(f⟦(1 : ℤ)⟧')) ≫ e.hom.app Y) := fun f g h => by
      constructor
      · exact a2 _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl _) (Iso.refl _) (e.symm.app _)
          (by simp) (by simp) (by simp)
      · exact a2 _ _ _ _ _ _ _ _ _ _ _ _ (Iso.refl _) (Iso.refl _) (e.app _)
          (by simp) (by simp) (by simp)
    let P : Pretriangulated D :=
      { distinguishedTriangles := {t | S t.mor₁ t.mor₂ (t.mor₃ ≫ e.hom.app t.obj₁)}
        isomorphic_distinguished := fun t₁ h₁ t₂ i => by
          refine a2 _ _ _ _ _ _ _ _ _ _ _ _ (Triangle.π₁.mapIso i.symm) (Triangle.π₂.mapIso i.symm)
            (Triangle.π₃.mapIso i.symm) i.inv.comm₁ i.inv.comm₂ ?_ h₁
          have h := i.inv.comm₃
          have n := e.hom.naturality i.inv.hom₁
          change (t₁.mor₃ ≫ e.hom.app t₁.obj₁) ≫ T.map i.inv.hom₁ =
            i.inv.hom₃ ≫ t₂.mor₃ ≫ e.hom.app t₂.obj₁
          rw [Category.assoc, ← n, reassoc_of% h]
        contractible_distinguished := fun X => by
          have := a3 X
          simpa [contractibleTriangle] using this
        distinguished_cocone_triangle := fun {X Y} f => by
          obtain ⟨Z, g, h, H⟩ := a1 X Y f
          exact ⟨Z, g, h ≫ e.inv.app X, by simpa using H⟩
        rotate_distinguished_triangle := fun t => by
          exact (a4 _ _ _ _ _ _).trans (key t.mor₁ t.mor₂ t.mor₃)
        complete_distinguished_triangle_morphism := fun t₁ t₂ h₁ h₂ a b h => by
          obtain ⟨c, hc, hc'⟩ := a5 _ _ _ _ _ _ _ _ _ _ _ _ a b h₁ h₂ h
          refine ⟨c, hc, ?_⟩
          rw [← cancel_mono (e.hom.app _)]
          simpa using hc' }
    refine ⟨hs, hadd, P, e, ⟨?_⟩, fun X Y Z f g h => ?_⟩
    · intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
      subst comm
      obtain ⟨φ, ψ, θ, H, c1, c2, c3, c4, c5⟩ := a6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁₂ h₂₃ h₁₃
      refine ⟨⟨φ, ψ, c1, ?_, c3, ?_, ?_⟩⟩
      · rw [← cancel_mono (e.hom.app _)]; simpa using c2
      · rw [← cancel_mono (e.hom.app _)]; simpa using c4.symm
      · change S φ ψ ((w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧') ≫ e.hom.app _)
        convert H using 1
        rw [c5]; simp
    · change _ ↔ S f g ((h ≫ e.inv.app X) ≫ e.hom.app X)
      simp
  · rintro ⟨hs, hadd, P, e, ht, J⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X Y f
      obtain ⟨Z, g, h, H⟩ := P.distinguished_cocone_triangle f
      exact ⟨Z, g, h ≫ e.hom.app X, (J ..).2 (by simpa using H)⟩
    · intro X Y Z X' Y' Z' f g h f' g' h' a b c h1 h2 h3 H
      refine (J ..).2 (P.isomorphic_distinguished _ ((J ..).1 H) _
        (Triangle.isoMk _ _ a b c h1 h2 ?_).symm)
      have n := e.inv.naturality a.hom
      dsimp at n ⊢
      rw [Category.assoc, ← n, reassoc_of% h3]
    · intro X
      exact (J ..).2 (by simpa [contractibleTriangle] using P.contractible_distinguished X)
    · intro X Y Z f g h
      rw [J, J, P.rotate_distinguished_triangle]
      exact distinguished_iff_of_iso (T₁ := Triangle.mk g (h ≫ e.inv.app X) (-(f⟦(1 : ℤ)⟧')))
        (T₂ := Triangle.mk g h ((-T.map f) ≫ e.inv.app Y))
        (Triangle.isoMk _ _ (Iso.refl Y) (Iso.refl Z) (e.app X)
          (by simp) (by simp) (by simp))
    · intro X Y Z X' Y' Z' f g h f' g' h' a b H H' c
      obtain ⟨c, h1, h2⟩ := P.complete_distinguished_triangle_morphism _ _ ((J ..).1 H)
        ((J ..).1 H') a b c
      refine ⟨c, h1, ?_⟩
      rw [← cancel_mono (e.inv.app _)]
      simpa using h2
    · intro X Y Z U V W f u d g v d' w d'' H1 H2 H3
      obtain ⟨o⟩ := ht.octahedron_axiom rfl ((J ..).1 H1) ((J ..).1 H2) ((J ..).1 H3)
      refine ⟨o.m₁, o.m₃, _, (J ..).2 ?_, o.comm₁, ?_, o.comm₃, ?_, rfl⟩
      · convert o.mem using 2; simp
      · have := o.comm₂; rw [← cancel_mono (e.inv.app _)]; simpa using this
      · have := o.comm₄; rw [← cancel_mono (e.inv.app _)]; simpa using this.symm

end HigherAlgebra.Triangulated
