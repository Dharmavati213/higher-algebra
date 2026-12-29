module

public import HigherAlgebra.DoldKan.AlexanderWhitney.Normalized
public import HigherAlgebra.Homology.MultiAdditiveTotalComp

/-!
# The Alexander–Whitney map of a composite functor

Let `α : J →o I` be an order-preserving map of finite linear orders. Let `F` be a multi-additive
functor of variables `i`, and let `G i` be multi-additive functors of the variables `j` with
`α j = i`. The Alexander–Whitney map of the composite functor is the composite of the
Alexander–Whitney map of `F` with the value of the extension of `F` on those of the `G i`.

This is checked on components. The block of a variable `j` in `⦋m⦌` is the block of `j` in the
simplex of its group, followed by the block of the group. The statement for the normalized maps
follows, because the projections to normalized complexes are epimorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open CategoryTheory.SimplicialObject HigherAlgebra.MultiAdditive HigherAlgebra.SimplexCategory
open scoped Simplicial DoldKan

universe v₁ v₂ v₃ u₁ u₂ u₃ w w'

namespace HigherAlgebra.DoldKan

-- `lowerDegree` uses the decidable equality of the linear order, which is not definitionally equal
-- to `Subtype.instDecidableEq`. The change is local to this file.
attribute [-instance] Subtype.instDecidableEq

variable {I : Type w} [Fintype I] [LinearOrder I] {J : Type w'} [Fintype J] [LinearOrder J]
  (α : J →o I) {A : J → Type u₁} [∀ j, Category.{v₁} (A j)] [∀ j, Preadditive (A j)]
  {B : I → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  {C : Type u₃} [Category.{v₃} C] [Preadditive C]
  {F : (∀ i, B i) ⥤ C} {G : ∀ i, (∀ j : {j // α j = i}, A j) ⥤ B i}
  {TF : (∀ i, ChainComplex (B i) ℕ) ⥤ ChainComplex C ℕ}
  {TG : ∀ i, (∀ j : {j // α j = i}, ChainComplex (A j) ℕ) ⥤ ChainComplex (B i) ℕ}
  (t : NatTotalComplexData F TF) (tG : ∀ i, NatTotalComplexData (G i) (TG i))
  (hF : IsMultiAdditive F) (hG : ∀ i, IsMultiAdditive (G i))

/-- The Alexander–Whitney map of a composite functor is the composite of the Alexander–Whitney
maps. -/
theorem alexanderWhitney_groupedComp (X : ∀ j, SimplicialObject (A j)) :
    alexanderWhitney (hF.groupedComp α hG) (.groupedComp α t tG hF) X =
      alexanderWhitney hF t (fun i => Functor.pi' (fun j : {j // α j = i} => X j) ⋙ G i) ≫
        TF.map (X := fun i => K[Functor.pi' (fun j : {j // α j = i} => X j) ⋙ G i])
          (Y := fun i => (TG i).obj fun j => K[X j])
          fun i => alexanderWhitney (hG i) (tG i) fun j => X j := by
  ext m
  refine (TotalComplexData.groupedComp α t tG hF).hom_ext_π (K := fun j => K[X j]) fun p hp => ?_
  let t' := TotalComplexData.groupedComp α t tG hF
  let Y (i : I) : SimplicialObject (B i) := Functor.pi' (fun j : {j // α j = i} => X j) ⋙ G i
  let g : (fun i => K[Y i]) ⟶ fun i => (TG i).obj fun j => K[X j] :=
    fun i => alexanderWhitney (hG i) (tG i) fun j => X j
  refine ((congrArg (· ≫ t'.π (fun j => K[X j]) m p hp)
    (alexanderWhitney_f (hF.groupedComp α hG) t' X m)).trans (t'.lift_π _ p hp)).trans (Eq.symm ?_)
  refine (congrArg₂ (· ≫ ·) ((congrArg (· ≫ (TF.map g).f m) (alexanderWhitney_f hF t Y m)).trans
    (t.lift_comp_map_f _ g))
      (TotalComplexData.groupedComp_π α t tG (fun j => K[X j]) p hF hp)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map _) (t.lift_π _ _ _)).trans ?_)
  refine (congrArg (· ≫ F.map _) (F.map_comp _ _).symm).trans ((F.map_comp _ _).symm.trans ?_)
  refine congrArg F.map (funext fun i => ?_)
  refine (Category.assoc _ _ _).trans ((congrArg ((G i).map _ ≫ ·)
    ((congrArg (· ≫ (tG i).π _ _ _ _) (alexanderWhitney_f (hG i) (tG i) _ _)).trans
      ((tG i).lift_π _ _ _))).trans ?_)
  refine ((G i).map_comp _ _).symm.trans (congrArg (G i).map (funext fun j => ?_))
  exact ((X j).map_comp _ _).symm.trans (congrArg (fun φ => (X j).map (Quiver.Hom.op φ))
    (blockInclusion_comp_blockInclusion α p hp i j))

/-- The normalized Alexander–Whitney map of a composite functor is the composite of the normalized
Alexander–Whitney maps. -/
theorem normalizedAlexanderWhitney_groupedComp {X : ∀ j, SimplicialObject (A j)}
    {L : ∀ j, ChainComplex (A j) ℕ} (s : ∀ j, Normalization (X j) (L j))
    {M : ∀ i, ChainComplex (B i) ℕ}
    (sB : ∀ i, Normalization (Functor.pi' (fun j : {j // α j = i} => X j) ⋙ G i) (M i))
    {N : ChainComplex C ℕ} (sC : Normalization (Functor.pi' X ⋙ groupedComp α F G) N) :
    normalizedAlexanderWhitney (hF.groupedComp α hG) (.groupedComp α t tG hF) s sC =
      normalizedAlexanderWhitney hF t sB sC ≫
        TF.map (X := M) (Y := fun i => (TG i).obj fun j => L j)
          fun i => normalizedAlexanderWhitney (hG i) (tG i) (fun j => s j) (sB i) := by
  have : Epi sC.r := epi_of_epi_fac sC.retract
  refine (cancel_epi sC.r).1 ?_
  refine (r_comp_normalizedAlexanderWhitney _ _ _ _).trans (Eq.symm ?_)
  refine ((r_comp_normalizedAlexanderWhitney_assoc hF t sB sC) _).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _)
    (alexanderWhitney_groupedComp α t tG hF hG X)).trans (Category.assoc _ _ _)).symm
  refine congrArg (alexanderWhitney hF t _ ≫ ·) ?_
  refine (TF.map_comp _ _).symm.trans (Eq.trans (congrArg TF.map (funext fun i => ?_))
    (TF.map_comp _ _))
  exact r_comp_normalizedAlexanderWhitney (hG i) (tG i) (fun j => s j) (sB i)

end HigherAlgebra.DoldKan
