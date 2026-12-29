module

public import HigherAlgebra.DGCategory.Nerve.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import HigherAlgebra.DGCategory.Nerve.LowSimplices

/-!
# The nerve of the underlying ordinary category

Let `D` be a differential graded category with objects `C`. Suppose that `C` is a category whose
morphisms are identified with the cycles of degree `0` of `D`, by bijections `u` that respect
identities and composites. A chain `F` of `n` morphisms gives the family
`D.ofComposableArrows u F`. Its element at a pair `{a, b}` is the composite from `a` to `b`, and its
elements at larger subsets are zero.

This identifies the ordinary nerve of `C` with a simplicial subset of the differential graded nerve,
namely with the simplices whose elements at all subsets with more than two elements are zero. In
dimensions `0` and `1` every simplex of the differential graded nerve has this property.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}

/-- The simplices whose elements at all subsets with more than two elements are zero. -/
def NerveModel.strictSubcomplex (M : D.NerveModel) : M.toSSet.Subcomplex where
  obj Δ := {s | ∀ (I : Finset (Fin (Δ.unop.len + 1))) (a b : Fin (Δ.unop.len + 1)) (m : ℤ)
    (h : HasEnds I a b m), 2 < #I → (M.equiv Δ.unop.len s).1.2 I h = 0}
  map {Δ Δ'} α s hs J a b q h hJ := by
    have hq : q ≠ 0 := by have := h.2.2.2.2; omega
    have h3 : (D.pullback α.unop.toOrderHom (M.equiv Δ.unop.len s).1).2 J h = 0 := by
      rw [pullback_snd h]
      by_cases hα : Set.InjOn α.unop.toOrderHom J
      · rw [pullbackCoeff_of_injOn _ _ h hα, coeff_of _ (h.image _ hα)]
        exact hs _ _ _ _ _ (by rw [card_image_of_injOn hα]; exact hJ)
      · exact pullbackCoeff_eq_zero _ _ hα (by tauto)
    have key : ∀ x y : D.Family Δ'.unop.len, x = y → y.2 J h = 0 → x.2 J h = 0 := by
      rintro x _ rfl hh; exact hh
    exact key _ _ (M.equiv_map _ _ α.unop s) h3

/-- The simplices of `NerveModel.strictSubcomplex`. -/
theorem NerveModel.mem_strictSubcomplex_iff (M : D.NerveModel) {n : ℕ} (s : M.toSSet _⦋n⦌) :
    s ∈ M.strictSubcomplex.obj (.op ⦋n⦌) ↔
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : HasEnds I a b m),
        2 < #I → (M.equiv n s).1.2 I h = 0 :=
  Iff.rfl

section

variable [Category.{v} C]
  (u : ∀ {X Y : C}, (X ⟶ Y) ≃ {f : (D.Map X Y).X 0 // (D.Map X Y).d 0 (-1) f = 0})

/-- The family of a chain of morphisms of the underlying category. The element at a pair is the
composite of the chain between its two elements, and the other elements are zero. -/
def ofComposableArrows {n : ℕ} (F : ComposableArrows C n) : D.Family n :=
  ⟨F.obj, fun I {_ _} {m} h =>
    if hI : #I = 2 then cast (by grind) (u (F.map (homOfLE h.2.2.1.le))).1 else 0⟩

variable {n : ℕ} {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)}

/-- The element of the family of a chain at a pair. -/
theorem ofComposableArrows_pair (F : ComposableArrows C n) (h : HasEnds I a b 0) :
    (ofComposableArrows (D := D) u F).2 I h = (u (F.map (homOfLE h.2.2.1.le))).1 :=
  dite_eq_left (by have := h.2.2.2.2; lia)

/-- The elements of the family of a chain at larger subsets are zero. -/
theorem ofComposableArrows_eq_zero (F : ComposableArrows C n) {m : ℤ} (h : HasEnds I a b m)
    (hm : m ≠ 0) : (ofComposableArrows (D := D) u F).2 I h = 0 :=
  dite_eq_right (by have := h.2.2.2.2; lia)

/-- A chain is determined by its family. -/
theorem ofComposableArrows_injective :
    Function.Injective (ofComposableArrows (D := D) u (n := n)) := by
  intro F G h
  have h1 : F.obj = G.obj := congrArg (fun x => x.1) h
  refine Functor.hext (fun a => congrFun h1 a) ?_
  intro a b f
  rcases (leOfHom f).lt_or_eq with l | e
  · have h2 := heq_snd h (hasEnds_pair l) (hasEnds_pair l) rfl rfl rfl
    rw [ofComposableArrows_pair, ofComposableArrows_pair] at h2
    have key : ∀ (X Y X' Y' : C) (p : X ⟶ Y) (q : X' ⟶ Y'), X = X' → Y = Y' →
        HEq (u p).1 (u q).1 → HEq p q := by
      rintro X Y _ _ p q rfl rfl hh
      exact heq_of_eq (u.injective (Subtype.ext (eq_of_heq hh)))
    exact key _ _ _ _ _ _ (congrFun h1 a) (congrFun h1 b) h2
  · subst e
    rw [show f = 𝟙 a from rfl, F.map_id, G.map_id, congrFun h1 a]

variable (hone : ∀ X : C, (u (𝟙 X)).1 = D.one X)
  (hcomp : ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
    (u (f ≫ g)).1 = D.comp (add_zero 0) (u g).1 (u f).1)

include hcomp in
/-- The family of a chain is coherent. -/
theorem isCoherent_ofComposableArrows (F : ComposableArrows C n) :
    D.IsCoherent (ofComposableArrows (D := D) u F) := by
  rw [isCoherent_iff]
  intro I a b m h
  by_cases h0 : m = 0
  · subst h0
    rw [boundary_zero _ _ h, coeff_of _ h, ofComposableArrows_pair]
    exact (u _).2
  rw [coeff_of _ h, ofComposableArrows_eq_zero u F h h0, diff_zero]
  by_cases h1 : m = 1
  · subst h1
    have : (between I a b).Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty] at hh
      have : I ⊆ {a, b} := by
        intro x hx
        by_contra hx'
        have : x ∈ between I a b := by clear hh hcomp; grind
        rw [hh] at this; simp at this
      have := (card_le_card this).trans card_le_two
      have := h.2.2.2.2; lia
    obtain ⟨i, hi⟩ := this
    have ne : a < i ∧ i < b := by grind
    rw [boundary_one _ _ h hi, coeff_of _ (hasEnds_pair h.2.2.1), coeff_of _ (hasEnds_pair ne.1),
      coeff_of _ (hasEnds_pair ne.2), ofComposableArrows_pair, ofComposableArrows_pair,
      ofComposableArrows_pair]
    refine (sub_eq_zero.2 ((hcomp _ _ _ _ _).symm.trans ?_)).symm
    refine congrArg (fun f => (u f).1) ?_
    exact (F.map_comp (homOfLE ne.1.le) (homOfLE ne.2.le)).symm
  · refine (sum_eq_zero fun i hi => ?_).symm
    have h2 := h.above hi; have h3 := h.below hi; have h4 := h.degree_add hi
    have := h2.nonneg; have := h3.nonneg
    have z1 : D.coeff (ofComposableArrows (D := D) u F) (I.erase i) a b (m - 1) = 0 := by
      rw [coeff_of _ (h.erase hi), ofComposableArrows_eq_zero u F _ (by lia)]
    have z2 : D.compose (m - 1)
        (D.coeff (ofComposableArrows (D := D) u F) (above I i) i b (#(above I i) - 2))
        (D.coeff (ofComposableArrows (D := D) u F) (below I i) a i (#(below I i) - 2)) = 0 := by
      by_cases a1 : (#(above I i) - 2 : ℤ) = 0
      · rw [coeff_of _ h3, ofComposableArrows_eq_zero u F h3 (by lia), compose_zero]
      · rw [coeff_of _ h2, ofComposableArrows_eq_zero u F h2 a1, zero_compose]
    rw [z1, z2, sub_zero, smul_zero]

include hone in
/-- The operators of the ordinary nerve correspond to the action of monotone maps on families. -/
theorem ofComposableArrows_whiskerLeft {m : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
    (F : ComposableArrows C n) :
    ofComposableArrows (D := D) u (F.whiskerLeft α.monotone.functor) =
      D.pullback α (ofComposableArrows u F) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext J a b q h
  by_cases hq : q = 0
  · subst hq
    by_cases hα : Set.InjOn α J
    · rw [pullback_snd_of_injOn α _ h hα, ofComposableArrows_pair]
      exact (ofComposableArrows_pair u F (h.image α hα)).symm
    · have e : α a = α b := by
        by_contra e
        refine hα fun i hi j hj hij => ?_
        rw [h.eq_pair] at hi hj
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          first | rfl | exact absurd hij e | exact absurd hij.symm e
      rw [ofComposableArrows_pair, pullback_snd h, pullbackCoeff_of_eq α _ h e rfl]
      change (u (F.map (homOfLE (α.monotone h.2.2.1.le)))).1 =
        D.castOne (F.obj (α a)) (F.obj (α b)) 0 _
      have key : ∀ (c d : Fin (n + 1)) (hcd : c = d) (l : c ≤ d),
          (u (F.map (homOfLE l))).1 = D.castOne (F.obj c) (F.obj d) 0 ⟨by rw [hcd], rfl⟩ := by
        intro c d hcd l; subst hcd
        rw [show homOfLE l = 𝟙 c from rfl, F.map_id]; exact hone _
      exact key _ _ e _
  · rw [ofComposableArrows_eq_zero u _ h hq, pullback_snd h]
    by_cases hα : Set.InjOn α J
    · rw [pullbackCoeff_of_injOn α _ h hα, coeff_of _ (h.image α hα),
        ofComposableArrows_eq_zero u F _ hq]
      rfl
    · rw [pullbackCoeff_eq_zero α _ hα (by tauto)]; rfl

include hcomp in
/-- A coherent family with zero elements at all subsets with more than two elements comes from a
chain of morphisms. -/
theorem exists_ofComposableArrows_eq (x : D.Family n) (hx : D.IsCoherent x)
    (h : ∀ I a b m (s : HasEnds I a b m), 2 < #I → x.2 I s = 0) :
    ∃ F, ofComposableArrows (D := D) u (n := n) F = x := by
  let M (a b : Fin (n + 1)) (l : a ≤ b) : x.1 a ⟶ x.1 b :=
    if e : a = b then eqToHom (by rw [e]) else
      u.symm ⟨_, hx.diff_eq_zero (hasEnds_pair (lt_of_le_of_ne l e))⟩
  have hM : ∀ a b (l : a < b), (u (M a b l.le)).1 = x.2 {a, b} (hasEnds_pair l) := by
    intro a b l
    simp only [M]
    rw [dite_eq_right l.ne, Equiv.apply_symm_apply]
  have hM1 : ∀ a, M a a le_rfl = 𝟙 _ := fun a => dite_eq_left (rfl : a = a)
  have hM2 : ∀ a i b (l : a ≤ i) (l' : i ≤ b), M a b (l.trans l') = M a i l ≫ M i b l' := by
    intro a i b l l'
    rcases l.eq_or_lt with rfl | l
    · rw [hM1, Category.id_comp]
    rcases l'.eq_or_lt with rfl | l'
    · rw [hM1, Category.comp_id]
    apply u.injective; apply Subtype.ext
    rw [hcomp, hM _ _ l, hM _ _ l', hM _ _ (l.trans l')]
    have s : HasEnds ({a, i, b} : Finset (Fin (n + 1))) a b 1 := hasEnds_triple l l'
    have := hx.diff_eq_comp_sub s (i := i) (by simp [l, l']) (hasEnds_pair (l.trans l'))
      (hasEnds_pair l') (hasEnds_pair l)
    rw [h _ _ _ _ s (by have := s.2.2.2.2; omega), diff_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine ⟨{ obj := x.1, map := fun f => M _ _ (leOfHom f), map_id := hM1,
            map_comp := fun f g => hM2 _ _ _ (leOfHom f) (leOfHom g) }, ?_⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext I a b m s
  by_cases hm : m = 0
  · subst hm
    rw [ofComposableArrows_pair]
    exact (hM _ _ s.2.2.1).trans (eq_of_heq (heq_snd rfl _ _ s.eq_pair.symm rfl rfl))
  · rw [ofComposableArrows_eq_zero u _ s hm]
    exact (h _ _ _ _ s (by have := s.nonneg; have := s.2.2.2.2; omega)).symm

include hone hcomp in
/-- The ordinary nerve is isomorphic to the simplicial subset `NerveModel.strictSubcomplex`, by the
map that sends a chain to its family. The resulting map to the differential graded nerve is
bijective on simplices of dimension at most one. -/
theorem NerveModel.exists_nerve_iso_strictSubcomplex (M : D.NerveModel) :
    ∃ φ : CategoryTheory.nerve C ≅ M.strictSubcomplex,
      (∀ (n : ℕ) (F : ComposableArrows C n),
        (M.equiv n (φ.hom.app (.op ⦋n⦌) F).1).1 = ofComposableArrows u F) ∧
      ∀ n : ℕ, n ≤ 1 →
        Function.Bijective ((φ.hom ≫ M.strictSubcomplex.ι).app (.op ⦋n⦌)) := by
  have mem : ∀ (n : ℕ) (F : ComposableArrows C n),
      (M.equiv n).symm ⟨ofComposableArrows u F, isCoherent_ofComposableArrows u hcomp F⟩ ∈
        M.strictSubcomplex.obj (.op ⦋n⦌) := by
    intro n F
    rw [M.mem_strictSubcomplex_iff]; intro I a b m h hI
    rw [Equiv.apply_symm_apply]
    exact ofComposableArrows_eq_zero u F h (by have := h.2.2.2.2; omega)
  let ψ : CategoryTheory.nerve C ⟶ M.strictSubcomplex.toSSet :=
    { app := fun Δ => ↾fun F => ⟨(M.equiv Δ.unop.len).symm
        ⟨ofComposableArrows u F, isCoherent_ofComposableArrows u hcomp F⟩, mem Δ.unop.len F⟩
      naturality := by
        intro Δ Δ' α
        apply ConcreteCategory.hom_ext
        intro F
        refine Subtype.ext ((M.equiv Δ'.unop.len).injective (Subtype.ext ?_))
        refine Eq.trans ?_ (M.equiv_map _ _ α.unop _).symm
        refine (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => D.pullback α.unop.toOrderHom z.1)
          (Equiv.apply_symm_apply (M.equiv Δ.unop.len) _).symm)
        exact ofComposableArrows_whiskerLeft u hone α.unop.toOrderHom F }
  have hψ : ∀ (n : ℕ) (F : ComposableArrows C n),
      (M.equiv n (ψ.app (.op ⦋n⦌) F).1).1 = ofComposableArrows u F := fun n F =>
    congrArg Subtype.val (Equiv.apply_symm_apply (M.equiv n) _)
  have bij : ∀ Δ, Function.Bijective (ψ.app Δ) := by
    intro Δ
    constructor
    · intro F G h
      apply ofComposableArrows_injective (D := D) u
      have := congrArg (fun z => (M.equiv Δ.unop.len z.1).1) h
      exact (hψ Δ.unop.len F).symm.trans (this.trans (hψ Δ.unop.len G))
    · rintro ⟨s, hs⟩
      obtain ⟨F, hF⟩ := exists_ofComposableArrows_eq u hcomp (M.equiv Δ.unop.len s).1
        (M.equiv Δ.unop.len s).2 hs
      exact ⟨F, Subtype.ext ((M.equiv Δ.unop.len).injective
        (Subtype.ext ((hψ Δ.unop.len F).trans hF)))⟩
  have : ∀ Δ, IsIso (ψ.app Δ) := fun Δ => (isIso_iff_bijective _).2 (bij Δ)
  have : IsIso ψ := NatIso.isIso_of_isIso_app ψ
  refine ⟨asIso ψ, hψ, fun n hn => ⟨fun F G h => (bij (.op ⦋n⦌)).1 (Subtype.ext h), fun s => ?_⟩⟩
  have hs : s ∈ M.strictSubcomplex.obj (.op ⦋n⦌) := by
    rw [M.mem_strictSubcomplex_iff]; intro I a b m h hI
    have := card_le_univ I
    simp at this; omega
  obtain ⟨F, hF⟩ := (bij (.op ⦋n⦌)).2 ⟨s, hs⟩
  exact ⟨F, congrArg Subtype.val hF⟩

end

end HigherAlgebra.DGCategory
