module

public import HigherAlgebra.DoldKan.AlexanderWhitney.Basic
public import HigherAlgebra.DoldKan.Normalization

/-!
# The normalized Alexander–Whitney map

Let `F` be a multi-additive functor, `X j` simplicial objects and `T` the extension of `F` to
nonnegatively graded chain complexes. Let the complexes `L j` be normalizations of the `X j`, and
let `M` be a normalization of `Functor.pi' X ⋙ F`. The Alexander–Whitney map, followed by the
projections to the complexes `L j`, kills all degeneracies. The reason is that a degeneracy
`⦋m + 1⦌ ⟶ ⦋m⦌` identifies two neighbouring vertices of `⦋m + 1⦌`. They lie in the block of one
variable, and in this variable the restriction to the block is degenerate. So there is a unique map
from `M` to the value of `T` on the `L j` that is compatible with the projections. This is the
normalized Alexander–Whitney map. It is natural.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.MultiAdditive HigherAlgebra.SimplexCategory
open HigherAlgebra.LinearOrderSum
open scoped Simplicial DoldKan

universe v v' u u' w

namespace HigherAlgebra.DoldKan

/-- The projection to a normalization kills the simplicial operators of maps that are not
injective. -/
theorem Normalization.map_comp_r_f_eq_zero {C : Type u} [Category.{v} C] [Preadditive C]
    {Y : SimplicialObject C} {L : ChainComplex C ℕ} (s : Normalization Y L) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (hθ : ¬ Mono θ) : Y.map θ.op ≫ s.r.f a = 0 := by
  rw [← s.PInfty_r, HomologicalComplex.comp_f, ← Category.assoc]
  exact (congrArg (· ≫ _) (AlgebraicTopology.DoldKan.degeneracy_comp_PInfty Y a θ hθ)).trans
    zero_comp

variable {J : Type w} [Fintype J] [LinearOrder J] {A : J → Type u} [∀ j, Category.{v} (A j)]
  [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B] [Preadditive B]
  {F : (∀ j, A j) ⥤ B} (hF : IsMultiAdditive F)
  {T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ} (t : NatTotalComplexData F T)
  {X : ∀ j, SimplicialObject (A j)} {L : ∀ j, ChainComplex (A j) ℕ}
  (s : ∀ j, Normalization (X j) (L j))

/-- The Alexander–Whitney map with values in the normalized complexes, by components. -/
theorem alexanderWhitney_comp_map_r_f (m : ℕ) :
    (alexanderWhitney hF t X).f m ≫ (T.map (X := fun j => K[X j]) (Y := L) fun j => (s j).r).f m =
      t.lift (Y := K[Functor.pi' X ⋙ F].X m) fun p hp =>
        F.map (Y := termFamily L p) fun j =>
          (X j).map (blockInclusion p hp j).op ≫ (s j).r.f (p j) := by
  rw [alexanderWhitney_f, t.lift_comp_map_f]
  exact congrArg _ (funext fun p => funext fun hp => (F.map_comp _ _).symm)

private lemma σ_comp_alexanderWhitney (m : ℕ) (k : Fin (m + 1)) :
    SimplicialObject.σ (Functor.pi' X ⋙ F) k ≫ (alexanderWhitney hF t X ≫
      T.map (X := fun j => K[X j]) (Y := L) fun j => (s j).r).f (m + 1) = 0 := by
  refine (congrArg (_ ≫ ·) (alexanderWhitney_comp_map_r_f hF t s (m + 1))).trans ?_
  refine (t.comp_lift _ _).trans (t.lift_eq_zero fun p hp => ?_)
  obtain ⟨i, h₁, h₂⟩ := exists_mem_block p (k := k) (by have := k.isLt; omega)
  refine (F.map_comp _ _).symm.trans (hF.map_eq_zero _ i ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (s i).r.f (p i))
    ((X i).map_comp _ _).symm).trans ?_)
  refine (s i).map_comp_r_f_eq_zero (blockInclusion p hp i ≫ SimplexCategory.σ k) fun h => ?_
  -- The vertices `c` and `c + 1` of the block have the same image.
  let c := k - ∑ l with l < i, p l
  have h : (⟨c, by omega⟩ : Fin (p i + 1)) = ⟨c + 1, by omega⟩ :=
    SimplexCategory.mono_iff_injective.1 h (Fin.ext ?_)
  · simp at h
  refine (σ_val k _).trans (Eq.trans ?_ (σ_val k _).symm)
  rw [blockInclusion_val, blockInclusion_val]
  dsimp only
  split_ifs <;> omega

variable {M : ChainComplex B ℕ} (sB : Normalization (Functor.pi' X ⋙ F) M)

/-- The normalized Alexander–Whitney map of a multi-additive functor. -/
noncomputable def normalizedAlexanderWhitney : M ⟶ T.obj L :=
  sB.i ≫ alexanderWhitney hF t X ≫ T.map (X := fun j => K[X j]) (Y := L) fun j => (s j).r

/-- The normalized Alexander–Whitney map is compatible with the projections from the alternating
face map complexes to the normalized complexes. -/
@[reassoc]
theorem r_comp_normalizedAlexanderWhitney :
    sB.r ≫ normalizedAlexanderWhitney hF t s sB =
      alexanderWhitney hF t X ≫ T.map (X := fun j => K[X j]) (Y := L) fun j => (s j).r := by
  rw [normalizedAlexanderWhitney, sB.r_i_assoc]
  ext m
  cases m with
  | zero => exact Category.id_comp _
  | succ m => exact (PInfty_f_comp_eq_self_iff _).2 (σ_comp_alexanderWhitney hF t s m)

/-- In every degree the normalized Alexander–Whitney map is the only map that is compatible with the
projections. -/
theorem r_f_comp_eq_iff_eq_normalizedAlexanderWhitney_f (m : ℕ) (c : M.X m ⟶ (T.obj L).X m) :
    sB.r.f m ≫ c = (alexanderWhitney hF t X).f m ≫
        (T.map (X := fun j => K[X j]) (Y := L) fun j => (s j).r).f m ↔
      c = (normalizedAlexanderWhitney hF t s sB).f m := by
  have := sB.epi_r_f m
  rw [← cancel_epi (sB.r.f m)]
  exact Eq.congr_right
    (HomologicalComplex.congr_hom (r_comp_normalizedAlexanderWhitney hF t s sB) m).symm

/-- The normalized Alexander–Whitney map is natural in the simplicial objects and in their
normalizations. -/
@[reassoc]
theorem normalizedAlexanderWhitney_naturality {Y : ∀ j, SimplicialObject (A j)}
    {L' : ∀ j, ChainComplex (A j) ℕ} (s' : ∀ j, Normalization (Y j) (L' j))
    {M' : ChainComplex B ℕ} (sB' : Normalization (Functor.pi' Y ⋙ F) M') (f : X ⟶ Y)
    (g : L ⟶ L') (gB : M ⟶ M')
    (hg : ∀ j, g j ≫ (s' j).i = (s j).i ≫ AlternatingFaceMapComplex.map (f j))
    (hgB : gB ≫ sB'.i = sB.i ≫ AlternatingFaceMapComplex.map (X := Functor.pi' X ⋙ F)
      (Y := Functor.pi' Y ⋙ F) ((levelwise F).map f)) :
    gB ≫ normalizedAlexanderWhitney hF t s' sB' =
      normalizedAlexanderWhitney hF t s sB ≫ T.map g := by
  simp only [normalizedAlexanderWhitney, Category.assoc]
  rw [reassoc_of% hgB, alexanderWhitney_naturality_assoc, ← T.map_comp, ← T.map_comp]
  exact congrArg (fun h => _ ≫ _ ≫ T.map h)
    (funext fun j => Normalization.r_naturality _ _ (hg j))

/-- The normalized Alexander–Whitney maps for two choices of the extension of `F` agree under the
canonical isomorphism. -/
@[reassoc]
theorem normalizedAlexanderWhitney_comp_iso_hom
    {T' : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ} (t' : NatTotalComplexData F T') :
    normalizedAlexanderWhitney hF t s sB ≫ (t.iso t').hom.app L =
      normalizedAlexanderWhitney hF t' s sB := by
  simp only [normalizedAlexanderWhitney, Category.assoc]
  rw [(t.iso t').hom.naturality, alexanderWhitney_comp_iso_hom_assoc]

end HigherAlgebra.DoldKan
