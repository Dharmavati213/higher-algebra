module

public import HASpec.Ch01.S03.S01.I013
import HigherAlgebra.DGCategory.SimplicialCategory
import HigherAlgebra.DoldKan.LaxMonoidal

public section

open CategoryTheory HigherAlgebra HigherAlgebra.DoldKan HigherAlgebra.Homology

universe w v u

namespace HABook

/-- Higher Algebra, Construction 1.3.1.13. The underlying simplicial category of a differential
graded category. -/
theorem dgUnderlyingSimplicialCategory :
    HASpec.dgUnderlyingSimplicialCategory.{w, v, u} := by
  unfold HASpec.dgUnderlyingSimplicialCategory
  intro IsTrunc DK U top front back
  refine ⟨fun T n s s' h => gamma_simplex_ext h, ?_, ?_⟩
  · intro k _ _ t u₀ hT hu hf hA hU τ i hi hτ
    let P : ComplexTensorPairing.{v} k :=
      { mul := fun _ _ _ _ _ h => t h
        unit := u₀
        isLeibniz := fun M N _ _ _ h x y => (hT M N).1 _ _ _ h x y
        d_unit := (hu.2 (-1) (by lia)).elim _ _
        tensorHom_mul := fun φ ψ _ _ _ h x y => hf _ _ _ _ φ ψ _ _ _ h x y
        associator_mul := fun M N Q _ _ _ _ _ _ h1 h2 h3 h4 x y z =>
          hA M N Q _ _ _ _ _ _ h1 h2 h3 h4 x y z
        leftUnitor_mul := fun M _ x => (hU M _ x).1
        rightUnitor_mul := fun M _ x => (hU M _ x).2 }
    have hi' M : IsTruncation M (τ.obj M) (i M) :=
      ⟨(hi M).1, (hi M).2.1, (hi M).2.2.1, (hi M).2.2.2⟩
    obtain ⟨L, h1, h2⟩ := exists_laxMonoidal_gamma hi' (fun φ => hτ _ _ φ) P
    refine ⟨L, fun z => ?_, fun n z => ?_, fun M N n x y => ?_⟩
    · exact (gammaEquiv_apply_id (hi' _) 0 _).symm.trans (congrFun₂ (h1 0 z) 0 (𝟙 _))
    · exact (gammaEquiv_apply_id (hi' _) _ _).symm.trans (congrFun₂ (h1 (n + 1) z) (n + 1) (𝟙 _))
    · exact (gammaEquiv_apply_id (hi' _) n _).symm.trans ((congrFun₂ (h2 M N n x y) n (𝟙 _)).trans
        (prod_gammaEquiv_apply_id (hi' M) (hi' N) (P.mul M N) x y))
  · intro k _ C Map comp one h1 h2 h3 T i hi
    let D : DGCategory.{w, v} k C := ⟨Map, comp, one, h1 _ _ _ _ _ _, (h2 _ _ _).1, (h2 _ _ _).2,
      h3 _ _ _ _ _ _ _ _ _ _⟩
    have hi' X Y : IsTruncation (D.Map X Y) (T X Y) (i X Y) :=
      ⟨(hi X Y).1, (hi X Y).2.1, (hi X Y).2.2.1, (hi X Y).2.2.2⟩
    obtain ⟨E, θ, h1, h2⟩ := DGCategory.exists_simplicialCategory_gamma hi'
    refine ⟨E, θ, fun X z => ?_, fun X n z => ?_, fun X Y Z n f g => ?_⟩
    · exact (gammaEquiv_apply_id (hi' X X) 0 _).symm.trans (congrFun₂ (h1 X 0 z) 0 (𝟙 _))
    · exact (gammaEquiv_apply_id (hi' X X) _ _).symm.trans
        (congrFun₂ (h1 X (n + 1) z) (n + 1) (𝟙 _))
    · refine (gammaEquiv_apply_id (hi' X Z) n _).symm.trans
        ((congrFun₂ (h2 X Y Z n f g) n (𝟙 _)).trans
          ((prod_gammaEquiv_apply_id (hi' Y Z) (hi' X Y) (D.compPairing X Y Z) _ _).trans ?_))
      refine Finset.sum_congr rfl fun p _ => ?_
      exact congrArg₂ (fun s t => comp _ (i Y Z p (top s)) (i X Y (n - p) (top t)))
        (ConcreteCategory.congr_hom ((θ Y Z).hom.naturality _) g).symm
        (ConcreteCategory.congr_hom ((θ X Y).hom.naturality _) f).symm

end HABook
