module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Tactic.Abel

/-!
# Right exact functors and projective objects

Let `A` be an abelian category with enough projective objects, and let `B` be a category with finite
colimits. A right exact functor `A ⥤ B` is determined by its restriction to the projective objects
of `A`, and every functor on the projective objects that preserves finite coproducts extends to a
right exact functor. So restriction is an equivalence of categories
(`isEquivalence_rightExactRestriction`). The category `B` need not be additive.

The extension is the pointwise left Kan extension.

* Let `P₁ ⟶ P₀ ⟶ X` be the start of a projective resolution, and write `u` for the map `P₁ ⟶ P₀`.
  For a functor `f` on projective objects that preserves finite coproducts, the coequalizer of `f u`
  and `f 0` is the colimit that defines the Kan extension at `X` (`hasPointwiseLeftKanExtension`).
* A right exact functor sends this presentation to a coequalizer. So it is the left Kan extension
  of its restriction (`isLeftKanExtension_of_preservesFiniteColimits`).
* A map out of the value of a pointwise left Kan extension at `X` is a natural family of maps
  `f P ⟶ Z`, one for each map `P ⟶ X` from a projective object. This description shows that the
  Kan extension preserves finite colimits
  (`preservesFiniteColimits_of_isPointwiseLeftKanExtension`).

The functor `f` does not see the addition of maps, because its values lie in the category `B`. The
replacement is `Family.app_add_eq`. If a natural family has the same value at `s` and `t`, then it
has the same value at `r + s` and `r + t`, because all these maps factor through a map out of
`P ⊞ P`, and `f (P ⊞ P)` is a coproduct.
-/

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v v' u u'

namespace HigherAlgebra.ProjectiveObjects

/-- Projective objects are closed under finite coproducts. -/
public instance isClosedUnderFiniteCoproducts_isProjective (C : Type u) [Category.{v} C] :
    (isProjective C).IsClosedUnderFiniteCoproducts := ⟨fun J _ ↦ ⟨by
  rintro Y ⟨p⟩
  have h (j : J) : Projective (p.diag.obj ⟨j⟩) := p.prop_diag_obj _
  exact ⟨fun q i _ ↦ ⟨p.isColimit.desc (.mk _ (Discrete.natTrans fun ⟨j⟩ ↦
    (Projective.factorThru (p.ι.app ⟨j⟩ ≫ q) i :))), p.isColimit.hom_ext fun ⟨j⟩ ↦ by
      rw [← Category.assoc, p.isColimit.fac]
      exact Projective.factorThru_comp _ _⟩⟩⟩⟩

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B]

variable (A) in
/-- The full subcategory of projective objects. -/
abbrev Proj := (isProjective A).FullSubcategory

instance : HasZeroObject (Proj A) :=
  have : (isProjective A).ContainsZero := ⟨_, isZero_zero A, Projective.zero_projective⟩
  inferInstance

instance : HasFiniteBiproducts (Proj A) := HasFiniteBiproducts.of_hasFiniteCoproducts

instance : HasBinaryBiproducts (Proj A) := hasBinaryBiproducts_of_finite_biproducts _

instance : PreservesFiniteCoproducts (isProjective A).ι := ⟨fun _ ↦ inferInstance⟩

/-! ### Values on biproducts -/

section
variable (f : Proj A ⥤ B) [PreservesFiniteCoproducts f]

noncomputable def isColimitMap (X Y : Proj A) :
    IsColimit (BinaryCofan.mk (f.map (biprod.inl : X ⟶ X ⊞ Y)) (f.map (biprod.inr : Y ⟶ X ⊞ Y))) :=
  mapIsColimitOfPreservesOfIsColimit f _ _ (BinaryBiproduct.isColimit X Y)

variable {f}

theorem hom_ext {X Y : Proj A} {Z : B} {a b : f.obj (X ⊞ Y) ⟶ Z}
    (h₁ : f.map biprod.inl ≫ a = f.map biprod.inl ≫ b)
    (h₂ : f.map biprod.inr ≫ a = f.map biprod.inr ≫ b) : a = b :=
  BinaryCofan.IsColimit.hom_ext (isColimitMap f X Y) h₁ h₂

theorem exists_desc {X Y : Proj A} {Z : B} (a : f.obj X ⟶ Z) (b : f.obj Y ⟶ Z) :
    ∃ d : f.obj (X ⊞ Y) ⟶ Z, f.map biprod.inl ≫ d = a ∧ f.map biprod.inr ≫ d = b :=
  ⟨_, (BinaryCofan.IsColimit.desc' (isColimitMap f X Y) a b).2⟩

variable (f) in
noncomputable def isInitialObj {X : Proj A} (hX : IsZero X) : IsInitial (f.obj X) :=
  IsInitial.isInitialObj f _ hX.isInitial

end

/-! ### Natural families -/

/-- A natural family of maps `f P ⟶ Z`, one for each map `P ⟶ Y` from a projective object. -/
structure Family (f : Proj A ⥤ B) (Y : A) (Z : B) where
  /-- The map of the family that belongs to `P ⟶ Y`. -/
  app (P : Proj A) (p : P.obj ⟶ Y) : f.obj P ⟶ Z
  naturality {P P' : Proj A} (a : P' ⟶ P) (p : P.obj ⟶ Y) : f.map a ≫ app P p = app P' (a.hom ≫ p)

variable {f : Proj A ⥤ B} [PreservesFiniteCoproducts f]

/-- A family is determined on a map out of `P ⊞ P'` by the restrictions to `P` and `P'`. -/
theorem Family.ext_biprod {Y : A} {Z : B} (χ χ' : Family f Y Z) {P P' : Proj A}
    (p p' : (P ⊞ P').obj ⟶ Y)
    (h₁ : χ.app P ((biprod.inl : P ⟶ P ⊞ P').hom ≫ p) =
      χ'.app P ((biprod.inl : P ⟶ P ⊞ P').hom ≫ p'))
    (h₂ : χ.app P' ((biprod.inr : P' ⟶ P ⊞ P').hom ≫ p) =
      χ'.app P' ((biprod.inr : P' ⟶ P ⊞ P').hom ≫ p')) : χ.app _ p = χ'.app _ p' := by
  apply hom_ext
  · rw [χ.naturality, χ'.naturality, h₁]
  · rw [χ.naturality, χ'.naturality, h₂]

/-- The map `P ⊞ P ⟶ Y` with components `r` and `s`. -/
noncomputable def descMap {Y : A} {P : Proj A} (r s : P.obj ⟶ Y) : (P ⊞ P).obj ⟶ Y :=
  (biprod.fst : P ⊞ P ⟶ P).hom ≫ r + (biprod.snd : P ⊞ P ⟶ P).hom ≫ s

section
variable {Y : A} {P : Proj A} (r s : P.obj ⟶ Y)

theorem inl_descMap : (biprod.inl : P ⟶ P ⊞ P).hom ≫ descMap r s = r := by
  simp [descMap, Preadditive.comp_add, ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]

theorem inr_descMap : (biprod.inr : P ⟶ P ⊞ P).hom ≫ descMap r s = s := by
  simp [descMap, Preadditive.comp_add, ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]

theorem diag_descMap : (biprod.lift (𝟙 P) (𝟙 P)).hom ≫ descMap r s = r + s := by
  simp [descMap, Preadditive.comp_add, ← Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom]

end

/-- If a family has the same value at `s` and `t`, then it has the same value at `r + s` and
`r + t`. -/
theorem Family.app_add_eq {Y : A} {Z : B} (χ : Family f Y Z) {P : Proj A} (r s t : P.obj ⟶ Y)
    (h : χ.app P s = χ.app P t) : χ.app P (r + s) = χ.app P (r + t) := by
  rw [← diag_descMap r s, ← diag_descMap r t, ← χ.naturality, ← χ.naturality]
  congr 1
  apply χ.ext_biprod
  · rw [inl_descMap, inl_descMap]
  · rw [inr_descMap, inr_descMap, h]

/-- At the zero map a family has a value that does not depend on the family. -/
theorem Family.app_zero_eq {Y Y' : A} {Z : B} (χ : Family f Y Z) (χ' : Family f Y' Z)
    (P : Proj A) : χ.app P 0 = χ'.app P 0 := by
  have h₁ := χ.naturality (0 : P ⟶ 0) 0
  have h₂ := χ'.naturality (0 : P ⟶ 0) 0
  rw [comp_zero] at h₁ h₂
  rw [← h₁, ← h₂, (isInitialObj f (isZero_zero _)).hom_ext (χ.app 0 0) (χ'.app 0 0)]

/-- The family of all composites with a map `f P₀ ⟶ Z`. -/
def Family.ofMap (P₀ : Proj A) {Z : B} (φ : f.obj P₀ ⟶ Z) : Family f P₀.obj Z where
  app P p := f.map (ObjectProperty.homMk p) ≫ φ
  naturality a p := by
    rw [← Category.assoc, ← f.map_comp]
    rfl

/-! ### The Kan extension at one object -/

/-- A presentation of `X` by projective objects. The object `X` is the cokernel of `u`, and `u`
covers the kernel of `e` for maps from projective objects. -/
structure Presentation (X : A) where
  /-- The generators. -/
  P₀ : Proj A
  /-- The relations. -/
  P₁ : Proj A
  /-- The map from the generators. -/
  e : P₀.obj ⟶ X
  epi : Epi e
  /-- The map from the relations to the generators. -/
  u : P₁ ⟶ P₀
  w : u.hom ≫ e = 0
  exists_lift (P : Proj A) (x : P.obj ⟶ P₀.obj) : x ≫ e = 0 → ∃ y : P.obj ⟶ P₁.obj, y ≫ u.hom = x
  isColimit : Nonempty (IsColimit (Cofork.ofπ (f := u.hom) (g := 0) e (by simp [w])))

theorem nonempty_presentation [EnoughProjectives A] (X : A) : Nonempty (Presentation X) := by
  let e := Projective.π X
  let u := Projective.π (kernel e) ≫ kernel.ι e
  refine ⟨{
    P₀ := ⟨Projective.over X, inferInstance⟩
    P₁ := ⟨Projective.over (kernel e), inferInstance⟩
    e := e
    epi := inferInstance
    u := ObjectProperty.homMk u
    w := by simp [u]
    exists_lift := ?_
    isColimit := ⟨?_⟩ }⟩
  · intro P x hx
    have : Projective P.obj := P.property
    exact ⟨Projective.factorThru (kernel.lift e x hx) (Projective.π (kernel e)), by
      change _ ≫ Projective.π (kernel e) ≫ kernel.ι e = x
      rw [← Category.assoc, Projective.factorThru_comp, kernel.lift_ι]⟩
  · refine Cofork.IsColimit.mk _ (fun s ↦ Abelian.epiDesc e s.π ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)
    · have h : u ≫ s.π = 0 ≫ s.π := s.condition
      rw [← cancel_epi (Projective.π (kernel e)), ← Category.assoc]
      exact h.trans (by simp)
    · exact Abelian.comp_epiDesc e s.π _
    · exact (cancel_epi e).1 (hm.trans (Abelian.comp_epiDesc _ _ _).symm)

namespace Presentation

variable {X : A} (R : Presentation X)

theorem exists_factor {P : Proj A} (p : P.obj ⟶ X) : ∃ a : P ⟶ R.P₀, a.hom ≫ R.e = p := by
  have : Projective P.obj := P.property
  have := R.epi
  exact ⟨ObjectProperty.homMk (Projective.factorThru p R.e), Projective.factorThru_comp _ _⟩

/-- A map that coequalizes `f u` and `f 0` does not distinguish two lifts of the same map. -/
theorem map_comp_eq {Z : B} {φ : f.obj R.P₀ ⟶ Z} (hφ : f.map R.u ≫ φ = f.map 0 ≫ φ) {P : Proj A}
    {a a' : P ⟶ R.P₀} (h : a.hom ≫ R.e = a'.hom ≫ R.e) : f.map a ≫ φ = f.map a' ≫ φ := by
  obtain ⟨y, hy⟩ := R.exists_lift P (a.hom - a'.hom) (by simp [h])
  let χ := Family.ofMap R.P₀ φ
  have key := χ.app_add_eq a'.hom (y ≫ R.u.hom) 0 (by
    have h₁ := χ.naturality (P := R.P₁) (P' := P) (ObjectProperty.homMk y) R.u.hom
    have h₂ := χ.naturality (P := R.P₁) (P' := P) (ObjectProperty.homMk y) 0
    have h₃ : χ.app R.P₁ R.u.hom = χ.app R.P₁ 0 := hφ
    rw [h₃, h₂] at h₁
    simpa using h₁.symm)
  rw [show a'.hom + y ≫ R.u.hom = a.hom by rw [hy]; abel, add_zero] at key
  exact key

omit [PreservesFiniteCoproducts f] in
/-- A cocone over the projective objects over `X` is a colimit if its leg at the generators is the
coequalizer of `f u` and `f 0`. -/
theorem nonempty_isColimit (c : Cocone (CostructuredArrow.proj (isProjective A).ι X ⋙ f))
    (hc : ∀ (Z : B) (φ : f.obj R.P₀ ⟶ Z), f.map R.u ≫ φ = f.map 0 ≫ φ →
      ∃! d : c.pt ⟶ Z, c.ι.app (CostructuredArrow.mk (Y := R.P₀) R.e) ≫ d = φ) :
    Nonempty (IsColimit c) := by
  let g : CostructuredArrow (isProjective A).ι X := CostructuredArrow.mk (Y := R.P₀) R.e
  let r : CostructuredArrow (isProjective A).ι X :=
    CostructuredArrow.mk (Y := R.P₁) (R.u.hom ≫ R.e)
  have hφ (s : Cocone (CostructuredArrow.proj (isProjective A).ι X ⋙ f)) :
      f.map R.u ≫ s.ι.app g = f.map 0 ≫ s.ι.app g :=
    (s.w (CostructuredArrow.homMk R.u rfl : r ⟶ g)).trans
      (s.w (CostructuredArrow.homMk (0 : R.P₁ ⟶ R.P₀) (by simp [g, r, R.w]) : r ⟶ g)).symm
  refine ⟨{
    desc s := (hc _ _ (hφ s)).choose
    fac s j := ?_
    uniq s m hm := (hc _ _ (hφ s)).choose_spec.2 m (hm _) }⟩
  obtain ⟨a, ha⟩ := R.exists_factor j.hom
  let t : j ⟶ g := CostructuredArrow.homMk a ha
  rw [← c.w t, ← s.w t, Category.assoc, (hc _ _ (hφ s)).choose_spec.1]

end Presentation

/-- A functor on projective objects that preserves finite coproducts has a pointwise left Kan
extension to the abelian category. -/
public theorem hasPointwiseLeftKanExtension [EnoughProjectives A] [HasCoequalizers B]
    (f : (isProjective A).FullSubcategory ⥤ B) [PreservesFiniteCoproducts f] :
    (isProjective A).ι.HasPointwiseLeftKanExtension f := by
  intro X
  obtain ⟨R⟩ := nonempty_presentation X
  let q := coequalizer.π (f.map R.u) (f.map 0)
  have key {P : Proj A} {a a' : P ⟶ R.P₀} (h : a.hom ≫ R.e = a'.hom ≫ R.e) :
      f.map a ≫ q = f.map a' ≫ q := R.map_comp_eq (coequalizer.condition _ _) h
  choose l hl using fun j : CostructuredArrow (isProjective A).ι X ↦ R.exists_factor j.hom
  let c : Cocone (CostructuredArrow.proj (isProjective A).ι X ⋙ f) :=
    { pt := coequalizer (f.map R.u) (f.map 0)
      ι :=
        { app j := f.map (l j) ≫ q
          naturality i j t := by
            have := key (a := t.left ≫ l j) (a' := l i) (by
              rw [hl, ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hl]
              exact CostructuredArrow.w t)
            simpa using this } }
  obtain ⟨hc⟩ := R.nonempty_isColimit c fun Z φ hφ ↦ by
    have e : c.ι.app (CostructuredArrow.mk (Y := R.P₀) R.e) = q := by
      have := key (a := l (CostructuredArrow.mk (Y := R.P₀) R.e)) (a' := 𝟙 _)
        (by rw [hl]; simp)
      simpa using this
    rw [e]
    exact ⟨coequalizer.desc φ hφ, coequalizer.π_desc _ _, fun d hd ↦ by
      rw [← cancel_epi q, hd, coequalizer.π_desc]⟩
  exact ⟨⟨c, hc⟩⟩

/-- A right exact functor is the left Kan extension of its restriction to projective objects. -/
public theorem isLeftKanExtension_of_preservesFiniteColimits [EnoughProjectives A] (F : A ⥤ B)
    [PreservesFiniteColimits F] : F.IsLeftKanExtension (𝟙 ((isProjective A).ι ⋙ F)) := by
  suffices h : ∀ X, Nonempty ((Functor.LeftExtension.mk F
      (𝟙 ((isProjective A).ι ⋙ F))).IsPointwiseLeftKanExtensionAt X) from
    Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
      (E := Functor.LeftExtension.mk F (𝟙 _)) fun X ↦ (h X).some
  intro X
  obtain ⟨R⟩ := nonempty_presentation X
  refine R.nonempty_isColimit _ fun Z φ hφ ↦ ?_
  have hc := isColimitCoforkMapOfIsColimit F _ R.isColimit.some
  let d := hc.desc (Cofork.ofπ φ hφ)
  have hd : F.map R.e ≫ d = φ := hc.fac _ WalkingParallelPair.one
  refine ⟨d, by simpa using hd, fun m hm ↦ Cofork.IsColimit.hom_ext hc ?_⟩
  have hm' : F.map R.e ≫ m = φ := by simpa using hm
  exact hm'.trans hd.symm

/-! ### The Kan extension is right exact -/

section
variable {G : A ⥤ B} (η : f ⟶ (isProjective A).ι ⋙ G)

/-- The family of a map out of a value of an extension. -/
def Family.ofHom {Y : A} {Z : B} (ψ : G.obj Y ⟶ Z) : Family f Y Z where
  app P p := η.app P ≫ G.map p ≫ ψ
  naturality a p := by
    rw [η.naturality_assoc a (G.map p ≫ ψ)]
    simp

omit [Abelian A] [PreservesFiniteCoproducts f] in
theorem Family.ofHom_map {X Y : A} {Z : B} (g : X ⟶ Y) (ψ : G.obj Y ⟶ Z) (P : Proj A)
    (p : P.obj ⟶ X) : (ofHom η (G.map g ≫ ψ)).app P p = (ofHom η ψ).app P (p ≫ g) := by
  simp [ofHom]

variable (hG : (Functor.LeftExtension.mk _ η).IsPointwiseLeftKanExtension)

include hG

omit [Abelian A] [PreservesFiniteCoproducts f] in
theorem extension_hom_ext {Y : A} {Z : B} {ψ ψ' : G.obj Y ⟶ Z}
    (h : ∀ P p, (Family.ofHom η ψ).app P p = (Family.ofHom η ψ').app P p) : ψ = ψ' :=
  (hG Y).hom_ext' fun P p ↦ h P p

omit [Abelian A] [PreservesFiniteCoproducts f] in
theorem Family.exists_ofHom {Y : A} {Z : B} (χ : Family f Y Z) :
    ∃ ψ : G.obj Y ⟶ Z, ∀ P p, (ofHom η ψ).app P p = χ.app P p := by
  let c : Cocone (CostructuredArrow.proj (isProjective A).ι Y ⋙ f) :=
    { pt := Z
      ι :=
        { app j := χ.app j.left j.hom
          naturality i j t := by
            have h := χ.naturality t.left j.hom
            rw [show t.left.hom ≫ j.hom = i.hom from CostructuredArrow.w t] at h
            simpa using h } }
  refine ⟨(hG Y).desc c, fun P p ↦ ?_⟩
  simpa [ofHom, c] using (hG Y).fac c (CostructuredArrow.mk p)

theorem nonempty_isColimit_coequalizer {X Y C : A} {g h : X ⟶ Y} (q : Y ⟶ C) (w : g ≫ q = h ≫ q)
    (hq : IsColimit (Cofork.ofπ q w)) :
    Nonempty (IsColimit (Cofork.ofπ (f := G.map g) (g := G.map h) (G.map q)
      (by rw [← Functor.map_comp, w, Functor.map_comp]))) := by
  have : Epi q := epi_of_isColimit_cofork hq
  have exists_lift (P : Proj A) (x : P.obj ⟶ Y) (hx : x ≫ q = 0) :
      ∃ y : P.obj ⟶ X, y ≫ (g - h) = x := by
    have hc : IsColimit (CokernelCofork.ofπ (f := g - h) q (by simp [w])) :=
      Preadditive.isColimitCokernelCoforkOfCofork hq
    have : Projective P.obj := P.property
    have hS : (ShortComplex.mk (g - h) q (by simp [w])).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ hc
    exact ⟨hS.liftFromProjective x hx, hS.liftFromProjective_comp x hx⟩
  have exists_factor (P : Proj A) (p : P.obj ⟶ C) : ∃ a : P.obj ⟶ Y, a ≫ q = p := by
    have : Projective P.obj := P.property
    exact ⟨Projective.factorThru p q, Projective.factorThru_comp _ _⟩
  have key {Z : B} (ψ : G.obj Y ⟶ Z) (hψ : G.map g ≫ ψ = G.map h ≫ ψ)
      (P : Proj A) (a a' : P.obj ⟶ Y) (ha : a ≫ q = a' ≫ q) :
      (Family.ofHom η ψ).app P a = (Family.ofHom η ψ).app P a' := by
    obtain ⟨y, hy⟩ := exists_lift P (a - a') (by simp [ha])
    have := (Family.ofHom η ψ).app_add_eq (a' - y ≫ h) (y ≫ g) (y ≫ h) (by
      rw [← Family.ofHom_map η, ← Family.ofHom_map η, hψ])
    rw [Preadditive.comp_sub] at hy
    have e : a' - y ≫ h + y ≫ g = a := by
      rw [show y ≫ g = a - a' + y ≫ h by rw [← hy]; abel]
      abel
    rwa [e, sub_add_cancel] at this
  have exists_desc (s : Cofork (G.map g) (G.map h)) : ∃ d : G.obj C ⟶ s.pt, G.map q ≫ d = s.π := by
    choose l hl using exists_factor
    let χ : Family f C s.pt :=
      { app P p := (Family.ofHom η s.π).app P (l P p)
        naturality a p := by
          rw [(Family.ofHom η s.π).naturality]
          apply key _ s.condition
          rw [Category.assoc, hl, hl] }
    obtain ⟨d, hd⟩ := χ.exists_ofHom η hG
    refine ⟨d, extension_hom_ext η hG fun P p ↦ ?_⟩
    rw [Family.ofHom_map, hd]
    exact key _ s.condition _ _ _ (hl P (p ≫ q))
  choose d hd using exists_desc
  refine ⟨Cofork.IsColimit.mk _ d hd fun s m hm ↦ extension_hom_ext η hG fun P p ↦ ?_⟩
  obtain ⟨a, rfl⟩ := exists_factor P p
  have hm' : G.map q ≫ m = G.map q ≫ d s := Eq.trans hm (hd s).symm
  rw [← Family.ofHom_map η, hm', Family.ofHom_map]

theorem preservesColimit_empty : PreservesColimit (Functor.empty.{0} A) G := by
  refine preservesColimit_of_preserves_colimit_cocone (isZero_zero A).isInitial
    ((isColimitMapCoconeEmptyCoconeEquiv G (0 : A)).symm (IsInitial.ofUniqueHom
      (fun Z ↦ (Family.exists_ofHom η hG (Y := 0) (Z := Z)
        ⟨fun P _ ↦ f.map (0 : P ⟶ 0) ≫ (isInitialObj f (isZero_zero (Proj A))).to Z,
          fun a p ↦ ?_⟩).choose) fun Z m ↦ extension_hom_ext η hG fun P p ↦ ?_))
  · rw [← Category.assoc, ← f.map_comp, comp_zero]
  · obtain rfl : p = 0 := (isZero_zero A).eq_of_tgt _ _
    exact Family.app_zero_eq _ _ P

theorem biprod_hom_ext {X Y : A} {Z : B} {a b : G.obj (X ⊞ Y) ⟶ Z}
    (h₁ : G.map biprod.inl ≫ a = G.map biprod.inl ≫ b)
    (h₂ : G.map biprod.inr ≫ a = G.map biprod.inr ≫ b) : a = b := by
  refine extension_hom_ext η hG fun P p ↦ ?_
  have hp : p = p ≫ biprod.fst ≫ biprod.inl + p ≫ biprod.snd ≫ biprod.inr := by
    simp [← Preadditive.comp_add]
  rw [hp, ← diag_descMap, ← Family.naturality, ← Family.naturality]
  congr 1
  apply Family.ext_biprod
  · rw [inl_descMap, ← Category.assoc, ← Family.ofHom_map η biprod.inl a,
      ← Family.ofHom_map η biprod.inl b, h₁]
  · rw [inr_descMap, ← Category.assoc, ← Family.ofHom_map η biprod.inr a,
      ← Family.ofHom_map η biprod.inr b, h₂]

theorem exists_biprod_desc {X Y : A} {Z : B} (a : G.obj X ⟶ Z) (b : G.obj Y ⟶ Z) :
    ∃ d : G.obj (X ⊞ Y) ⟶ Z, G.map biprod.inl ≫ d = a ∧ G.map biprod.inr ≫ d = b := by
  let α := Family.ofHom η a
  let β := Family.ofHom η b
  choose g g₁ g₂ using fun (P : Proj A) (p : P.obj ⟶ X ⊞ Y) ↦
    exists_desc (f := f) (α.app P (p ≫ biprod.fst)) (β.app P (p ≫ biprod.snd))
  let χ : Family f (X ⊞ Y) Z :=
    { app P p := f.map (biprod.lift (𝟙 P) (𝟙 P)) ≫ g P p
      naturality {P P'} t p := by
        have h : f.map (biprod.map t t) ≫ g P p = g P' (t.hom ≫ p) := by
          apply hom_ext
          · rw [g₁, ← Category.assoc, ← f.map_comp, biprod.inl_map, f.map_comp, Category.assoc, g₁,
              α.naturality, Category.assoc]
          · rw [g₂, ← Category.assoc, ← f.map_comp, biprod.inr_map, f.map_comp, Category.assoc, g₂,
              β.naturality, Category.assoc]
        have e : t ≫ biprod.lift (𝟙 P) (𝟙 P) = biprod.lift (𝟙 P') (𝟙 P') ≫ biprod.map t t := by
          apply biprod.hom_ext <;> simp
        rw [← h, ← Category.assoc, ← Category.assoc, ← f.map_comp, ← f.map_comp, e] }
  obtain ⟨d, hd⟩ := χ.exists_ofHom η hG
  have zero_hom_comp {P : Proj A} {W : A} (p : P.obj ⟶ W) : (0 : P ⟶ P).hom ≫ p = 0 := zero_comp
  refine ⟨d, extension_hom_ext η hG fun P p ↦ ?_, extension_hom_ext η hG fun P p ↦ ?_⟩
  · have h : g P (p ≫ biprod.inl) = f.map biprod.fst ≫ α.app P p := by
      apply hom_ext
      · rw [g₁, ← Category.assoc, ← f.map_comp]
        simp
      · rw [g₂, ← Category.assoc, ← f.map_comp, biprod.inr_fst, α.naturality, zero_hom_comp,
          Category.assoc, biprod.inl_snd, comp_zero]
        exact Family.app_zero_eq _ _ P
    rw [Family.ofHom_map, hd]
    change f.map _ ≫ g P _ = _
    rw [h, ← Category.assoc, ← f.map_comp]
    simp [α]
  · have h : g P (p ≫ biprod.inr) = f.map biprod.snd ≫ β.app P p := by
      apply hom_ext
      · rw [g₁, ← Category.assoc, ← f.map_comp, biprod.inl_snd, β.naturality, zero_hom_comp,
          Category.assoc, biprod.inr_fst, comp_zero]
        exact Family.app_zero_eq _ _ P
      · rw [g₂, ← Category.assoc, ← f.map_comp]
        simp
    rw [Family.ofHom_map, hd]
    change f.map _ ≫ g P _ = _
    rw [h, ← Category.assoc, ← f.map_comp]
    simp [β]

end

/-- Let `f` be a functor on projective objects that preserves finite coproducts. Every pointwise
left Kan extension of `f` to the abelian category preserves finite colimits. -/
public theorem preservesFiniteColimits_of_isPointwiseLeftKanExtension
    {f : (isProjective A).FullSubcategory ⥤ B} [PreservesFiniteCoproducts f]
    {G : A ⥤ B} (η : f ⟶ (isProjective A).ι ⋙ G)
    (hG : (Functor.LeftExtension.mk _ η).IsPointwiseLeftKanExtension) :
    PreservesFiniteColimits G := by
  have : PreservesColimitsOfShape WalkingParallelPair G := by
    refine ⟨fun {K} ↦ ?_⟩
    have : PreservesColimit (parallelPair (K.map WalkingParallelPairHom.left)
        (K.map WalkingParallelPairHom.right)) G := by
      refine ⟨fun {c} hc ↦ ?_⟩
      obtain ⟨h⟩ := nonempty_isColimit_coequalizer η hG _ (Cofork.condition c)
        (IsColimit.ofIsoColimit hc (Cofork.isoCoforkOfπ c))
      exact ⟨(isColimitMapCoconeCoforkEquiv G (Cofork.condition c)).symm h |>.ofIsoColimit
        ((Cocone.functoriality _ G).mapIso (Cofork.isoCoforkOfπ c).symm)⟩
    exact preservesColimit_of_iso_diagram G (diagramIsoParallelPair K).symm
  have := preservesColimit_empty η hG
  have : PreservesColimitsOfShape (Discrete.{0} PEmpty) G :=
    preservesColimitsOfShape_pempty_of_preservesInitial G
  have : PreservesColimitsOfShape (Discrete WalkingPair) G := by
    refine ⟨fun {K} ↦ ?_⟩
    have : PreservesColimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) G := by
      refine preservesColimit_of_preserves_colimit_cocone
        (BinaryBiproduct.isColimit (K.obj ⟨.left⟩) (K.obj ⟨.right⟩))
        ((isColimitMapCoconeBinaryCofanEquiv G _ _).symm ?_)
      choose d h₁ h₂ using fun {Z : B} (a : G.obj (K.obj ⟨.left⟩) ⟶ Z)
        (b : G.obj (K.obj ⟨.right⟩) ⟶ Z) ↦ exists_biprod_desc η hG a b
      exact BinaryCofan.IsColimit.mk _ d h₁ h₂ fun a b m h h' ↦
        biprod_hom_ext η hG (Eq.trans h (h₁ a b).symm) (Eq.trans h' (h₂ a b).symm)
    exact preservesColimit_of_iso_diagram G (diagramIsoPair K).symm
  have : PreservesFiniteCoproducts G :=
    ⟨fun n ↦ preservesShape_fin_of_preserves_binary_and_initial G n⟩
  exact preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts G

/-! ### The equivalence -/

variable (A B) in
/-- Restriction of right exact functors to the projective objects. The restrictions preserve finite
coproducts. -/
@[expose] public def rightExactRestriction : (A ⥤ᵣ B) ⥤ ObjectProperty.FullSubcategory
    (fun f : (isProjective A).FullSubcategory ⥤ B ↦ PreservesFiniteCoproducts f) :=
  ObjectProperty.lift _ (RightExactFunctor.forget A B ⋙
    (Functor.whiskeringLeft _ _ B).obj (isProjective A).ι) fun F ↦ by
      have : PreservesFiniteColimits F.obj := F.property
      change PreservesFiniteCoproducts ((isProjective A).ι ⋙ F.obj)
      infer_instance

/-- Let `A` be an abelian category with enough projective objects and let `B` be a category with
finite colimits. Restriction from right exact functors on `A` to functors on the projective objects
that preserve finite coproducts is an equivalence of categories. -/
public theorem isEquivalence_rightExactRestriction [EnoughProjectives A] [HasFiniteColimits B] :
    (rightExactRestriction A B).IsEquivalence where
  faithful := ⟨fun {F F'} α β h ↦ by
    have : PreservesFiniteColimits F.obj := F.property
    have := isLeftKanExtension_of_preservesFiniteColimits F.obj
    refine ObjectProperty.hom_ext _
      (F.obj.hom_ext_of_isLeftKanExtension (𝟙 ((isProjective A).ι ⋙ F.obj)) _ _ ?_)
    rw [Category.id_comp, Category.id_comp]
    exact congrArg (·.hom) h⟩
  full := ⟨fun {F F'} α ↦ by
    have : PreservesFiniteColimits F.obj := F.property
    have := isLeftKanExtension_of_preservesFiniteColimits F.obj
    let ε := 𝟙 ((isProjective A).ι ⋙ F.obj)
    exact ⟨ObjectProperty.homMk (F.obj.descOfIsLeftKanExtension ε F'.obj α.hom),
      ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans
        (F.obj.descOfIsLeftKanExtension_fac ε F'.obj α.hom))⟩⟩
  essSurj := ⟨fun f ↦ by
    have : PreservesFiniteCoproducts f.obj := f.property
    have := hasPointwiseLeftKanExtension f.obj
    let η := (isProjective A).ι.pointwiseLeftKanExtensionUnit f.obj
    have hG := (isProjective A).ι.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension f.obj
    have : IsIso η := hG.isIso_hom
    exact ⟨⟨_, preservesFiniteColimits_of_isPointwiseLeftKanExtension η hG⟩,
      ⟨ObjectProperty.isoMk _ (asIso η).symm⟩⟩⟩

end HigherAlgebra.ProjectiveObjects
