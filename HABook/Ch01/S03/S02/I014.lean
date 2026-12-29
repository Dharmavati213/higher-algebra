module

public import HASpec.Ch01.S03.S02.I014
import HigherToposTheory.Chapter4.DoldKanMappingFibers

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra SSet.modelCategoryQuillen

universe v u

namespace HABook

/-- A family of additive maps `S` into the groups `G n` defines a map of complexes to `C`, if the
terms of `C` are embedded in the groups `G n`, the values of `S` lie in the images, and both
families respect given operations `d` between the groups `G n`. -/
private theorem exists_hom_of_injective {ι : Type*} {c : ComplexShape ι}
    {C C' : HomologicalComplex AddCommGrpCat.{v} c} {G : ι → Type*} [∀ n, AddCommGroup (G n)]
    (e : ∀ n, C.X n →+ G n) (he : ∀ n, Function.Injective (e n)) (S : ∀ n, C'.X n →+ G n)
    (hS : ∀ n x, ∃ y, e n y = S n x) (d : ∀ i j, G i → G j)
    (hd : ∀ i j, c.Rel i j → ∀ y, e j (C.d i j y) = d i j (e i y))
    (hd' : ∀ i j, c.Rel i j → ∀ x, S j (C'.d i j x) = d i j (S i x)) :
    ∃ t : C' ⟶ C, ∀ n x, e n (t.f n x) = S n x := by
  choose s hs using hS
  let t (n : ι) : C'.X n ⟶ C.X n := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (s n) fun a b => he n (by simp only [hs, map_add]))
  have ht (n : ι) (x : C'.X n) : e n (t n x) = S n x := hs n x
  refine ⟨{ f := t, comm' := fun i j hij => ?_ }, ht⟩
  ext x
  exact he j ((hd i j hij _).trans ((congrArg (d i j) (ht i x)).trans
    ((hd' i j hij x).symm.trans (ht j _).symm)))

/-- Higher Algebra, Corollary 1.3.2.14. The map of mapping complexes is surjective in positive
degrees by assumption, so the Dold–Kan functor sends its truncation to a Kan fibration. -/
theorem mappingSpaceFibration : HASpec.mappingSpaceFibration.{v, u} := by
  intro A _ _ _ _ _ DK U M M' Q f hf C C' e e' T T' i i' hC hC' hT hT'
  obtain ⟨θ, hθ⟩ : ∃ θ : C' ⟶ C, ∀ p x, e p (θ.f p x) = fun n => f.f n ≫ e' p x n := by
    refine exists_hom_of_injective (fun p => (e p).toAddMonoidHom) (fun p => (e p).injective)
      (fun p => AddMonoidHom.mk' (fun x n => f.f n ≫ e' p x n) fun a b => ?_)
      (fun p x => (e p).surjective _)
      (fun p q y n => y n ≫ Q.d (n + p) (n + q) - p.negOnePow • M.d n (n - 1) ≫ y (n - 1) ≫
        if h : q + 1 = p then (Q.XIsoOfEq (by lia)).hom else 0) ?_ ?_
    · funext n
      simp
    · intro p q hpq x
      obtain rfl : q = p - 1 := by simp at hpq; lia
      funext n
      exact (hC p x n).trans (by simp)
    · intro p q hpq x
      obtain rfl : q = p - 1 := by simp at hpq; lia
      funext n
      exact (congrArg (f.f n ≫ ·) (hC' p x n)).trans
        (by simp [Preadditive.comp_sub, Linear.comp_units_smul])
  have hi (n : ℕ) : Function.Injective (i n) := by
    obtain rfl | hn := n.eq_zero_or_pos
    exacts [hT.2.2.1, (hT.2.1 n hn).1]
  have hc (p q : ℤ) (x : C'.X p) : C.d p q (θ.f p x) = θ.f q (C'.d p q x) :=
    ConcreteCategory.congr_hom (θ.comm p q) x
  obtain ⟨t, ht⟩ : ∃ t : T' ⟶ T, ∀ n x, i n (t.f n x) = θ.f n (i' n x) := by
    refine exists_hom_of_injective (fun n => (i n).hom) hi (fun n => (i' n ≫ θ.f n).hom)
      (fun n x => ?_) (fun p q => C.d p q) ?_ ?_
    · obtain rfl | hn := n.eq_zero_or_pos
      · exact (hT.2.2.2 _).2 ((hc _ _ _).trans
          ((congrArg _ ((hT'.2.2.2 _).1 ⟨x, rfl⟩)).trans (map_zero _)))
      · exact (hT.2.1 n hn).2 _
    · rintro p q rfl x
      exact hT.1 q x
    · rintro p q rfl x
      exact (congrArg (θ.f q) (hT'.1 q x)).trans (hc _ _ _).symm
  refine ⟨θ, t, fun p x n => congrFun (hθ p x) n, ht,
    HigherToposTheory.DoldKanMappingFibers.fibration_Γ_map t fun n y => ?_⟩
  choose g hg using fun k : ℤ => hf k (k + (n + 1 : ℕ)) (by lia) (e _ (i (n + 1) y) k)
  obtain ⟨x, hx⟩ := (hT'.2.1 (n + 1) n.succ_pos).2 ((e' _).symm g)
  refine ⟨x, hi (n + 1) ?_⟩
  rw [ht, hx]
  refine (e _).injective ((hθ _ _).trans (funext fun k => ?_))
  rw [AddEquiv.apply_symm_apply]
  exact hg k

end HABook
