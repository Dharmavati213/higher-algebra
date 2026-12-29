module

public import HASpec.Ch01.S02.S03.I025
import HigherAlgebra.DoldKan.AlexanderWhitney.Composition
import HigherAlgebra.DoldKan.QuasiInverse

public section

open CategoryTheory CategoryTheory.Limits HigherAlgebra.DoldKan HigherAlgebra.MultiAdditive

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HABook

/-- The formula for the differential does not depend on the way in which equality of variables is
decided. -/
private lemma ι_d_of_decidableEq {J : Type} [Fintype J] [LinearOrder J] (inst : DecidableEq J)
    {A : J → Type u₁} [∀ j, Category.{v₁} (A j)] [∀ j, Preadditive (A j)]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] {F : (∀ j, A j) ⥤ B}
    {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ}
    (ι : ∀ (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : J → ℕ), ∑ j, p j = k →
      (F.obj (termFamily K p) ⟶ (T.obj K).X k))
    (h : ∀ (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : J → ℕ) (hp : ∑ j, p j = k + 1),
      ι K (k + 1) p hp ≫ (T.obj K).d (k + 1) k =
        ∑ j, if h : ∑ j', @Function.update _ _ inst p j (p j - 1) j' = k then
          (-1 : ℤ) ^ (∑ j' with j' < j, p j') •
            F.map (X := termFamily K p)
              (Y := termFamily K (@Function.update _ _ inst p j (p j - 1)))
              (fun j' => if h : j' = j then (K j').d _ _
                else ((K j').XIsoOfEq (Function.update_of_ne h _ _).symm).hom) ≫
              ι K k (@Function.update _ _ inst p j (p j - 1)) h
        else 0)
    (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : J → ℕ) (hp : ∑ j, p j = k + 1) :
    ι K (k + 1) p hp ≫ (T.obj K).d (k + 1) k =
      ∑ j, if h : ∑ j', lowerDegree p j j' = k then
        (-1 : ℤ) ^ (∑ j' with j' < j, p j') •
          F.map (partialDifferential K p j) ≫ ι K k (lowerDegree p j) h else 0 := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact h K k p hp

/-- Higher Algebra, Remark 1.2.3.25. The Alexander–Whitney maps of a composite of multi-additive
functors are the composites of the Alexander–Whitney maps of the factors. -/
theorem alexanderWhitneyComposition :
    HASpec.alexanderWhitneyComposition.{v₁, v₂, v₃, u₁, u₂, u₃} := by
  intro n m α A _ _ _ _ B _ _ _ _ C _ _ _ _ F G hF hG H
  have hF : IsMultiAdditive F := (isMultiAdditive_iff_preservesFiniteCoproducts F).2 hF
  have hG (i) : IsMultiAdditive (dec := LinearOrder.toDecidableEq) (G i) := by
    convert (isMultiAdditive_iff_preservesFiniteCoproducts (G i)).2 (hG i)
  have hH : IsMultiAdditive H := hF.groupedComp α fun i => by convert hG i
  refine ⟨hH.preservesFiniteCoproducts, ?_⟩
  intro β δF δG δH TF ιF hF₁ hF₂ hF₃ TG ιG hG₁ hG₂ hG₃ TH ιH hH₁ hH₂ hH₃ R
  let tF : NatTotalComplexData F TF := ⟨ιF, fun K k => (hF₁ K k).some, hF₂, hF₃⟩
  let tG (i) : NatTotalComplexData (G i) (TG i) :=
    ⟨ιG i, fun K k => (hG₁ i K k).some, ι_d_of_decidableEq _ (ιG i) (hG₂ i), hG₃ i⟩
  let tH : NatTotalComplexData H TH := ⟨ιH, fun K k => (hH₁ K k).some, hH₂, hH₃⟩
  let t : NatTotalComplexData H (R ⋙ TF) := .groupedComp α tF tG hF
  have hκ (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : Fin n → ℕ) (hp : ∑ j, p j = k) :
      t.ι K k p hp ≫ ((t.iso tH).hom.app K).f k = ιH K k p hp := t.ι_iso_hom_app_f tH K k p hp
  have hι (κ : R ⋙ TF ≅ TH) (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : Fin n → ℕ)
      (hp : ∑ j, p j = k) : t.ι K k p hp ≫ (κ.hom.app K).f k =
        F.map (fun i => ιG i (fun j => K j) (∑ j : {j // α j = i}, p j) (fun j => p j) rfl) ≫
          ιF (R.obj K) k (fun i => ∑ j : {j // α j = i}, p j)
            ((Fintype.sum_fiberwise α p).trans hp) ≫ (κ.hom.app K).f k :=
    (congrArg (· ≫ (κ.hom.app K).f k) (TotalComplexData.groupedComp_ι α tF tG K p hF hp)).trans
      (Category.assoc _ _ _)
  refine ⟨t.iso tH, fun κ' => ⟨?_, fun h => ?_⟩, fun NA eA NB eB NC eC => ?_⟩
  · rintro rfl K k p hp
    exact (hι _ K k p hp).symm.trans (hκ K k p hp)
  · refine Iso.ext (NatTrans.ext (funext fun K => HomologicalComplex.hom_ext _ _ fun k =>
      t.hom_ext fun p hp => ?_))
    exact ((hι κ' K k p hp).trans (h K k p hp)).trans (hκ K k p hp).symm
  let sA (j) := Normalization.ofQuasiInverse (eA j)
  let sB (i) := Normalization.ofQuasiInverse (eB i)
  let sC := Normalization.ofQuasiInverse eC
  refine ⟨fun j => Normalization.projection (eA j), fun i => Normalization.projection (eB i),
    Normalization.projection eC, fun j => Normalization.ofQuasiInverse_r_f (eA j),
    fun i => Normalization.ofQuasiInverse_r_f (eB i), Normalization.ofQuasiInverse_r_f eC,
    alexanderWhitney hF tF, fun i => alexanderWhitney (hG i) (tG i), alexanderWhitney hH tH,
    fun Y => normalizedAlexanderWhitney hF tF (fun i => sB i (Y i)) (sC _),
    fun i X => normalizedAlexanderWhitney (hG i) (tG i) (fun j => sA j (X j)) (sB i _),
    fun X => normalizedAlexanderWhitney hH tH (fun j => sA j (X j)) (sC _),
    fun Y k => alexanderWhitney_f_eq_sum hF tF Y k _ (by simp),
    fun i X k => alexanderWhitney_f_eq_sum (hG i) (tG i) X k _ (by simp),
    fun X k => alexanderWhitney_f_eq_sum hH tH X k _ (by simp),
    fun Y => r_comp_normalizedAlexanderWhitney hF tF _ _,
    fun i X => r_comp_normalizedAlexanderWhitney (hG i) (tG i) _ _,
    fun X => r_comp_normalizedAlexanderWhitney hH tH _ _, fun X => ⟨?_, ?_⟩⟩
  · exact (alexanderWhitney_comp_iso_hom hH t X tH).symm.trans ((congrArg (· ≫ _)
      (alexanderWhitney_groupedComp α tF tG hF hG X)).trans (Category.assoc _ _ _))
  · exact (normalizedAlexanderWhitney_comp_iso_hom hH t (fun j => sA j (X j)) (sC _) tH).symm.trans
      ((congrArg (· ≫ _) (normalizedAlexanderWhitney_groupedComp α tF tG hF hG
        (fun j => sA j (X j)) (fun i => sB i _) (sC _))).trans (Category.assoc _ _ _))

end HABook
