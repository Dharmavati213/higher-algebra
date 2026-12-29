module

public import HigherAlgebra.Homology.TruncatedChainMap
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks of truncated chain complexes

A chain map `φ : M ⟶ N` of unbounded chain complexes restricts to a chain map of the truncations of
`M` and `N` to degrees `≥ 0`. We prove that truncation preserves pullback squares. The squares are
described by elements in each degree. A chain map to the truncation of the corner is the same as a
chain map to the corner, and this is built from its two components.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' u

namespace HigherAlgebra.Homology.IsTruncation

variable {k : Type u} [Ring k] {M N P Q : ChainComplex (ModuleCat.{v} k) ℤ}
  {S T U V : ChainComplex AddCommGrpCat.{v'} ℕ}
  {iM : ∀ n : ℕ, S.X n →+ M.X (n : ℤ)} {iN : ∀ n : ℕ, T.X n →+ N.X (n : ℤ)}
  {iP : ∀ n : ℕ, U.X n →+ P.X (n : ℤ)} {iQ : ∀ n : ℕ, V.X n →+ Q.X (n : ℤ)}

private theorem hom_d_apply (φ : M ⟶ N) (p q : ℤ) (x : M.X p) :
    N.d p q (φ.f p x) = φ.f q (M.d p q x) :=
  ConcreteCategory.congr_hom (φ.comm p q) x

/-- A chain map restricts to the truncations. -/
theorem exists_map (hM : IsTruncation M S iM) (hN : IsTruncation N T iN) (φ : M ⟶ N) :
    ∃ t : S ⟶ T, ∀ n x, iN n (t.f n x) = φ.f n (iM n x) :=
  hN.exists_hom (φ := fun n => (φ.f n).hom.toAddMonoidHom.comp (iM n))
    ⟨fun n z => (hom_d_apply φ _ _ _).trans (congrArg (φ.f n) (hM.map_d n z).symm), fun z =>
      (hom_d_apply φ _ _ _).trans ((congrArg (φ.f (-1)) (hM.isChainMap.2 z)).trans (map_zero _))⟩

/-- A chain map that is surjective in positive degrees is still so after truncation. -/
theorem surjective_map (hM : IsTruncation M S iM) (hN : IsTruncation N T iN) {φ : M ⟶ N}
    {t : S ⟶ T} (ht : ∀ n x, iN n (t.f n x) = φ.f n (iM n x)) {n : ℕ} (hn : 0 < n)
    (hφ : Function.Surjective (φ.f n)) : Function.Surjective (t.f n) := fun x => by
  obtain ⟨y, hy⟩ := hφ (iN n x)
  obtain ⟨z, rfl⟩ := (hM.bijective n hn).2 y
  exact ⟨z, hN.injective n ((ht n z).trans hy)⟩

/-- Truncation preserves pullback squares. The hypotheses on `φ`, `ψ`, `α` and `β` say that the
elements of `M` in each degree are the pairs of elements of `N` and `P` with the same image in
`Q`. -/
theorem isPullback (hM : IsTruncation M S iM) (hN : IsTruncation N T iN)
    (hP : IsTruncation P U iP) (hQ : IsTruncation Q V iQ)
    {φ : M ⟶ N} {ψ : M ⟶ P} {α : N ⟶ Q} {β : P ⟶ Q} (w : φ ≫ α = ψ ≫ β)
    (inj : ∀ p x y, φ.f p x = φ.f p y → ψ.f p x = ψ.f p y → x = y)
    (surj : ∀ p x y, α.f p x = β.f p y → ∃ z, φ.f p z = x ∧ ψ.f p z = y)
    {f : S ⟶ T} {g : S ⟶ U} {a : T ⟶ V} {b : U ⟶ V}
    (hf : ∀ n x, iN n (f.f n x) = φ.f n (iM n x)) (hg : ∀ n x, iP n (g.f n x) = ψ.f n (iM n x))
    (ha : ∀ n x, iQ n (a.f n x) = α.f n (iN n x)) (hb : ∀ n x, iQ n (b.f n x) = β.f n (iP n x)) :
    IsPullback f g a b := by
  have hw : f ≫ a = g ≫ b := by
    ext n x
    refine hQ.injective n ((ha n _).trans ((congrArg (α.f n) (hf n x)).trans (Eq.trans ?_
      ((hb n _).trans (congrArg (β.f n) (hg n x))).symm)))
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom w n) (iM n x)
  have key : ∀ (K : ChainComplex AddCommGrpCat.{v'} ℕ) (x : K ⟶ T) (y : K ⟶ U), x ≫ a = y ≫ b →
      ∃ l : K ⟶ S, l ≫ f = x ∧ l ≫ g = y := by
    intro K x y hxy
    have h0 (n : ℕ) (z : K.X n) : α.f n (iN n (x.f n z)) = β.f n (iP n (y.f n z)) :=
      (ha n _).symm.trans ((congrArg (iQ n) (ConcreteCategory.congr_hom
        (HomologicalComplex.congr_hom hxy n) z)).trans (hb n _))
    choose m hx hy using fun (n : ℕ) (z : K.X n) => surj n _ _ (h0 n z)
    let m' (n : ℕ) : K.X n →+ M.X (n : ℤ) := .mk' (m n) fun z z' => inj n _ _
      (by simp only [hx, map_add]) (by simp only [hy, map_add])
    have cx := hN.isChainMap_comp x
    have cy := hP.isChainMap_comp y
    obtain ⟨l, hl⟩ := hM.exists_hom (φ := m') ⟨fun n z => inj n _ _
        ((hom_d_apply φ _ _ _).symm.trans ((congrArg _ (hx _ z)).trans
          ((cx.1 n z).trans (hx _ _).symm)))
        ((hom_d_apply ψ _ _ _).symm.trans ((congrArg _ (hy _ z)).trans
          ((cy.1 n z).trans (hy _ _).symm))),
      fun z => inj (-1) _ _
        ((hom_d_apply φ _ _ _).symm.trans ((congrArg _ (hx 0 z)).trans
          ((cx.2 z).trans (map_zero _).symm)))
        ((hom_d_apply ψ _ _ _).symm.trans ((congrArg _ (hy 0 z)).trans
          ((cy.2 z).trans (map_zero _).symm)))⟩
    refine ⟨l, ?_, ?_⟩
    · ext n z
      exact hN.injective n ((hf n _).trans ((congrArg (φ.f n) (hl n z)).trans (hx n z)))
    · ext n z
      exact hP.injective n ((hg n _).trans ((congrArg (ψ.f n) (hl n z)).trans (hy n z)))
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (key _ _ _ s.condition).choose)
    (fun s => (key _ _ _ s.condition).choose_spec.1)
    (fun s => (key _ _ _ s.condition).choose_spec.2) fun s l h1 h2 => ?_⟩⟩
  have h3 := h1.trans (key _ _ _ s.condition).choose_spec.1.symm
  have h4 := h2.trans (key _ _ _ s.condition).choose_spec.2.symm
  ext n z
  refine hM.injective n (inj n _ _ ?_ ?_)
  · exact (hf n _).symm.trans ((congrArg (iN n) (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom h3 n) z)).trans (hf n _))
  · exact (hg n _).symm.trans ((congrArg (iP n) (ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom h4 n) z)).trans (hg n _))

end HigherAlgebra.Homology.IsTruncation
