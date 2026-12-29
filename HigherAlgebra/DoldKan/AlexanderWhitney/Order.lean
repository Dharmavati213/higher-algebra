module

public import HigherAlgebra.Additive.MultiAdditiveComposition
public import HigherAlgebra.DoldKan.AlexanderWhitney.Normalized
public import HigherAlgebra.Homology.MultiAdditiveTotalReindex
import HigherAlgebra.DoldKan.QuasiInverse
import Mathlib.Algebra.Homology.Double

/-!
# The Alexander–Whitney map and the order of the variables

Let `σ : J' ≃ J` be a bijection of finite linear orders that does not preserve the order, and let
`G` be a multi-additive functor of variables `A (σ i)`. The extensions of `G` to chain complexes for
the two orders of the variables are isomorphic, with the Koszul signs on the summands. We show that
the Alexander–Whitney maps for the two orders agree under this isomorphism if and only if all values
of `G` are zero. The same holds for the normalized maps.

For the proof let `i < j` be variables with `σ j < σ i`. Look at the component in total degree one
where the variable `i` has degree one and all others have degree zero. The block of `j` is the
vertex `0` for the order of `J`, and the vertex `1` for the order of `J'`. Take simplicial objects
`X l` whose normalized complexes have an isomorphism as the differential from degree one to degree
zero. Restrict the component to the normalized part of `X l` in degree one for `l = i` and `l = j`,
and to the image of a degeneracy for the other `l`. For the order of `J` the result is zero. For the
order of `J'` it is a split monomorphism from the value of `G` on the terms of degree one. So this
value is zero.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.MultiAdditive HigherAlgebra.SimplexCategory
open HigherAlgebra.LinearOrderSum
open scoped Simplicial DoldKan

universe v v' u u' w w'

namespace HigherAlgebra.DoldKan

section Interval

variable {C : Type u} [Category.{v} C] [Preadditive C]

section

variable {Y : SimplicialObject C} {L : ChainComplex C ℕ} (s : Normalization Y L) {c : ℕ}
  (θ : ⦋c⦌ ⟶ ⦋1⦌)

private lemma i_f_comp_map_zero (hc : c = 0) (h : ∀ j, (θ.toOrderHom j : ℕ) = 0) :
    s.i.f 1 ≫ Y.map θ.op = 0 := by
  subst hc
  obtain rfl : θ = SimplexCategory.δ 1 := hom_ext_val fun j => by
    rw [h, δ_val]
    have := j.isLt
    simp
  exact s.i_f_δ_succ 0 0

private lemma exists_retraction_id (hc : c = 1) (h : ∀ j, (θ.toOrderHom j : ℕ) = j) :
    ∃ r : L.X c ⟶ L.X 1, (s.i.f 1 ≫ Y.map θ.op ≫ s.r.f c) ≫ r = 𝟙 _ := by
  subst hc
  obtain rfl : θ = 𝟙 _ := hom_ext_val h
  refine ⟨𝟙 _, (Category.comp_id _).trans ?_⟩
  exact (congrArg (fun t => s.i.f 1 ≫ t ≫ s.r.f 1) (Y.map_id _)).trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (s.i_f_r_f 1))

private lemma exists_retraction_one [IsIso (L.d 1 0)] (hc : c = 0)
    (h : ∀ j, (θ.toOrderHom j : ℕ) = 1) :
    ∃ r : L.X c ⟶ L.X 1, (s.i.f 1 ≫ Y.map θ.op ≫ s.r.f c) ≫ r = 𝟙 _ := by
  subst hc
  obtain rfl : θ = SimplexCategory.δ 0 := hom_ext_val fun j => by
    rw [h, δ_val]
    have := j.isLt
    simp
  refine ⟨inv (L.d 1 0), (congrArg (· ≫ _) ?_).trans (IsIso.hom_inv_id (L.d 1 0))⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.r.f 0) (s.d_i_f 0).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (s.i_f_r_f 0)).trans (Category.comp_id _))))

private lemma exists_retraction_degenerate [IsIso (L.d 1 0)] (hc : c = 0) :
    ∃ r : L.X c ⟶ L.X 1,
      ((L.d 1 0 ≫ s.i.f 0 ≫ Y.σ 0) ≫ Y.map θ.op ≫ s.r.f c) ≫ r = 𝟙 _ := by
  subst hc
  refine ⟨inv (L.d 1 0), (congrArg (· ≫ _) ?_).trans (IsIso.hom_inv_id (L.d 1 0))⟩
  have h₀ : θ ≫ SimplexCategory.σ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h₁ : Y.σ 0 ≫ Y.map θ.op = 𝟙 _ :=
    (Y.map_comp _ _).symm.trans ((congrArg (fun φ => Y.map (Quiver.Hom.op φ)) h₀).trans
      (Y.map_id _))
  simp only [Category.assoc]
  rw [reassoc_of% h₁, s.i_f_r_f, Category.comp_id]

end

/-- For every object `y` there is a simplicial object whose normalized complexes consist of `y` in
degrees one and zero, with an isomorphism as the differential. -/
private lemma exists_normalization_isIso_d [HasFiniteBiproducts C] (y : C) :
    ∃ (X : SimplicialObject C) (K : ChainComplex C ℕ) (_ : Normalization X K),
      ∀ (L : ChainComplex C ℕ) (_ : Normalization X L),
        IsIso (L.d 1 0) ∧ Nonempty (L.X 1 ≅ y) := by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  have h : (ComplexShape.down ℕ).Rel 1 0 := rfl
  let K : ChainComplex C ℕ := HomologicalComplex.double (𝟙 y) h
  have hd : K.d 1 0 = _ := HomologicalComplex.double_d (𝟙 y) h (by simp)
  have : IsIso (K.d 1 0) := by
    rw [hd]
    infer_instance
  refine ⟨_, K, .gamma K, fun L s => ?_⟩
  let e : L ≅ K := s.iso (.gamma K)
  refine ⟨?_, ⟨(HomologicalComplex.eval _ _ 1).mapIso e ≪≫ HomologicalComplex.doubleXIso₀ (𝟙 y) h⟩⟩
  have he : L.d 1 0 = e.hom.f 1 ≫ K.d 1 0 ≫ e.inv.f 0 := by
    rw [← e.inv.comm, ← HomologicalComplex.comp_f_assoc, e.hom_inv_id]
    simp
  rw [he]
  infer_instance

end Interval

variable {J : Type w} [Fintype J] [LinearOrder J] {J' : Type w'} [Fintype J'] [LinearOrder J']
  (σ : J' ≃ J) {A : J → Type u} [∀ j, Category.{v} (A j)] [∀ j, Preadditive (A j)]
  {B : Type u'} [Category.{v'} B] [Preadditive B] {G : (∀ i, A (σ i)) ⥤ B}
  (hG : IsMultiAdditive G) {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ}
  {T' : (∀ i, ChainComplex (A (σ i)) ℕ) ⥤ ChainComplex B ℕ}
  (t : NatTotalComplexData (Pi.comap A σ ⋙ G) T) (t' : NatTotalComplexData G T')

/-- The equation of the two maps in degree one, for one family of simplicial objects whose
normalized complexes have an isomorphism as the differential from degree one to degree zero. -/
private lemma isZero_of_comp_eq (hσ : ¬ Monotone σ) {X : ∀ j, SimplicialObject (A j)}
    {L : ∀ j, ChainComplex (A j) ℕ} (s : ∀ j, Normalization (X j) (L j))
    [∀ j, IsIso ((L j).d 1 0)]
    (h : alexanderWhitney (hG.comap_comp σ) t X ≫
        T.map (X := fun j => K[X j]) (Y := L) (fun j => (s j).r) ≫
          (t.iso (t'.reindex σ)).hom.app L =
      alexanderWhitney hG t' (fun i => X (σ i)) ≫
        T'.map (X := fun i => K[X (σ i)]) (Y := fun i => L (σ i)) fun i => (s (σ i)).r) :
    IsZero (G.obj fun i => (L (σ i)).X 1) := by
  obtain ⟨i, j, hij, hji⟩ : ∃ i j, i < j ∧ σ j < σ i := by
    simp only [Monotone, not_forall, not_le] at hσ
    obtain ⟨i, j, hij, h⟩ := hσ
    exact ⟨i, j, hij.lt_of_ne fun h' => h.ne (congrArg σ h'.symm), h⟩
  let p : J → ℕ := Pi.single (σ i) 1
  have hp : ∑ k, p k = 1 := by simp [p]
  have hp' : ∑ k, p (σ k) = 1 := (Equiv.sum_comp σ p).trans hp
  have hp₁ : p (σ i) = 1 := by simp [p]
  have hp₀ (l) (hl : l ≠ i) : p (σ l) = 0 := by simp [p, hl]
  -- The components of both sides at the degrees `p`.
  have key : G.map (X := fun l => (X (σ l)) _⦋1⦌) (Y := fun l => (L (σ l)).X (p (σ l)))
        (fun l => (X (σ l)).map (blockInclusion p hp (σ l)).op ≫ (s (σ l)).r.f (p (σ l))) =
      koszulSign σ p • G.map (X := fun l => (X (σ l)) _⦋1⦌) (Y := fun l => (L (σ l)).X (p (σ l)))
        (fun l => (X (σ l)).map (blockInclusion (fun l => p (σ l)) hp' l).op ≫
          (s (σ l)).r.f (p (σ l))) := by
    have h := congrArg (· ≫ (t'.reindex σ).π L 1 p hp) (HomologicalComplex.congr_hom h 1)
    refine Eq.trans ?_ (h.trans ?_)
    · refine Eq.symm ((congrArg (· ≫ (t'.reindex σ).π L 1 p hp)
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (alexanderWhitney_comp_map_r_f (hG.comap_comp σ) t s 1))).trans
            (t.lift_comp_iso_hom_app_f (t'.reindex σ) _))).trans ?_)
      exact (t'.reindex σ).lift_π _ p hp
    · refine (congrArg₂ (· ≫ ·) (alexanderWhitney_comp_map_r_f hG t' (fun l => s (σ l)) 1)
        (t'.reindex_π σ L 1 p hp)).trans ((Preadditive.comp_zsmul _ _ _).trans ?_)
      exact congrArg _ (t'.lift_π _ _ hp')
  let g (l : J') : (L (σ l)).X 1 ⟶ (X (σ l)) _⦋1⦌ :=
    if l = i ∨ l = j then (s (σ l)).i.f 1 else (L (σ l)).d 1 0 ≫ (s (σ l)).i.f 0 ≫ (X (σ l)).σ 0
  -- For the first order the component of the variable `j` vanishes.
  have h₀ : G.map (X := fun l => (L (σ l)).X 1) (Y := fun l => (X (σ l)) _⦋1⦌) g ≫
      G.map (X := fun l => (X (σ l)) _⦋1⦌) (Y := fun l => (L (σ l)).X (p (σ l)))
        (fun l => (X (σ l)).map (blockInclusion p hp (σ l)).op ≫ (s (σ l)).r.f (p (σ l))) = 0 := by
    refine (G.map_comp _ _).symm.trans (hG.map_eq_zero _ j ?_)
    change g j ≫ _ ≫ _ = 0
    dsimp only [g]
    rw [ite_eq_left (.inr rfl), ← Category.assoc,
      i_f_comp_map_zero (s (σ j)) _ (hp₀ j hij.ne') fun l => ?_, zero_comp]
    have hs : ∑ k with k < σ j, p k = 0 := Finset.sum_eq_zero fun k hk => by
      have hk : k < σ j := (Finset.mem_filter.1 hk).2
      simp [p, (hk.trans hji).ne]
    have hl := l.isLt
    have := hp₀ j hij.ne'
    rw [blockInclusion_val, hs]
    simp only [SimplexCategory.len_mk] at hl
    omega
  -- For the second order every component has a retraction.
  have h₁ (l) : ∃ r : (L (σ l)).X (p (σ l)) ⟶ (L (σ l)).X 1,
      (g l ≫ (X (σ l)).map (blockInclusion (fun l => p (σ l)) hp' l).op ≫
        (s (σ l)).r.f (p (σ l))) ≫ r = 𝟙 _ := by
    dsimp only [g]
    have hl := sum_lt_add_le_sum (fun l => p (σ l)) l
    rw [hp'] at hl
    by_cases hli : l = i
    · subst hli
      rw [ite_eq_left (.inl rfl)]
      refine exists_retraction_id _ _ hp₁ fun k => ?_
      rw [blockInclusion_val]
      omega
    · by_cases hlj : l = j
      · subst hlj
        rw [ite_eq_left (.inr rfl)]
        refine exists_retraction_one _ _ (hp₀ l hli) fun k => ?_
        have h₂ := sum_lt_add_le_sum_lt (fun l => p (σ l)) hij
        have h₃ := k.isLt
        have h₄ := hp₀ l hli
        rw [blockInclusion_val]
        simp only [SimplexCategory.len_mk] at h₃
        omega
      · rw [ite_eq_right (by tauto)]
        exact exists_retraction_degenerate _ _ (hp₀ l hli)
  choose r hr using h₁
  have h₂ := (congrArg (G.map (X := fun l => (L (σ l)).X 1) (Y := fun l => (X (σ l)) _⦋1⦌) g ≫ ·)
    key).symm.trans h₀
  have h₃ := (koszulSign_smul_smul σ p _).symm.trans ((congrArg (koszulSign σ p • ·)
    ((Preadditive.comp_zsmul _ _ _).symm.trans h₂)).trans (smul_zero _))
  refine (IsZero.iff_id_eq_zero _).2 ?_
  refine Eq.trans ?_ ((congrArg (· ≫ G.map (Y := fun l => (L (σ l)).X 1) r) h₃).trans zero_comp)
  refine Eq.trans ?_ ((G.map_comp _ _).trans (congrArg (· ≫ _) (G.map_comp _ _)))
  exact (G.map_id _).symm.trans (congrArg G.map (funext fun l => (hr l).symm))

include t' in
/-- If all values of `G` are zero, then all maps to the total complex agree. -/
private lemma hom_eq_of_isZero (h : ∀ Y, IsZero ((Pi.comap A σ ⋙ G).obj Y))
    {K : ∀ j, ChainComplex (A j) ℕ} {Z : ChainComplex B ℕ} (f g : Z ⟶ T'.obj fun i => K (σ i)) :
    f = g := by
  ext m
  exact (t'.reindex σ).hom_ext_π (K := K) fun p hp => (h _).eq_of_tgt _ _

variable [∀ j, HasFiniteBiproducts (A j)]

/-- If the order of the variables is changed, then the Alexander–Whitney maps for the two orders
agree up to the canonical isomorphism if and only if all values of the functor are zero. -/
theorem forall_alexanderWhitney_comp_iso_reindex_eq_iff (hσ : ¬ Monotone σ) :
    (∀ X : ∀ j, SimplicialObject (A j), alexanderWhitney (hG.comap_comp σ) t X ≫
        (t.iso (t'.reindex σ)).hom.app (fun j => K[X j]) =
      alexanderWhitney hG t' fun i => X (σ i)) ↔
    ∀ Y, IsZero ((Pi.comap A σ ⋙ G).obj Y) := by
  refine ⟨fun h Y => ?_, fun h X => hom_eq_of_isZero σ t' h (K := fun j => K[X j]) _ _⟩
  choose X K s hX using fun j => exists_normalization_isIso_d (Y j)
  have : ∀ j, IsIso ((K j).d 1 0) := fun j => (hX j (K j) (s j)).1
  refine (isZero_of_comp_eq σ hG t t' hσ s ?_).of_iso
    (G.mapIso (Pi.isoMk fun i => (hX (σ i) (K (σ i)) (s (σ i))).2.some)).symm
  refine (congrArg (_ ≫ ·) ((t.iso (t'.reindex σ)).hom.naturality
    (X := fun j => K[X j]) (Y := K) fun j => (s j).r)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ _) (h X)

/-- If the order of the variables is changed, then the normalized Alexander–Whitney maps for the
two orders agree up to the canonical isomorphism if and only if all values of the functor are
zero. -/
theorem forall_normalizedAlexanderWhitney_comp_iso_reindex_eq_iff (hσ : ¬ Monotone σ)
    {N : ∀ j, SimplicialObject (A j) → ChainComplex (A j) ℕ}
    (s : ∀ j (Y : SimplicialObject (A j)), Normalization Y (N j Y))
    {NB : SimplicialObject B → ChainComplex B ℕ} (sB : ∀ Y, Normalization Y (NB Y)) :
    (∀ X : ∀ j, SimplicialObject (A j),
      normalizedAlexanderWhitney (hG.comap_comp σ) t (fun j => s j (X j)) (sB _) ≫
          (t.iso (t'.reindex σ)).hom.app (fun j => N j (X j)) =
        normalizedAlexanderWhitney hG t' (fun i => s (σ i) (X (σ i))) (sB _)) ↔
    ∀ Y, IsZero ((Pi.comap A σ ⋙ G).obj Y) := by
  refine ⟨fun h Y => ?_, fun h X => hom_eq_of_isZero σ t' h (K := fun j => N j (X j)) _ _⟩
  choose X _ _ hX using fun j => exists_normalization_isIso_d (Y j)
  have : ∀ j, IsIso ((N j (X j)).d 1 0) := fun j => (hX j _ (s j (X j))).1
  refine (isZero_of_comp_eq σ hG t t' hσ (fun j => s j (X j)) ?_).of_iso
    (G.mapIso (Pi.isoMk fun i => (hX (σ i) _ (s (σ i) (X (σ i)))).2.some)).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (r_comp_normalizedAlexanderWhitney (hG.comap_comp σ) t (fun j => s j (X j)) (sB _)).symm).trans
      ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (h X)).trans (r_comp_normalizedAlexanderWhitney hG t' _ _)

end HigherAlgebra.DoldKan
