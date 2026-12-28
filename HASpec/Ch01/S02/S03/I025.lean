module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace HASpec

/-- Higher Algebra, Remark 1.2.3.25. The Alexander–Whitney maps of a composite of multi-additive
functors are the composites of the Alexander–Whitney maps of the factors.

The variables are grouped by an order-preserving map `α` from `Fin n` to `Fin m`. The `i`th group is
the subtype `{j // α j = i}` with the order of `Fin n`. It indexes the variables of `G i`, so no
objects have to be moved between equal categories. The map `α` need not be surjective. For an empty
group, `G i` is a functor of no variables, that is, an object of `B i`. The cases `n = 0` and
`m = 0` are included. The functor `H` sends a family `X` to the value of `F` on the family of the
values of `G i` on the `X j` with `α j = i`.

The data are as in Construction 1.2.3.22, once for each of `F`, `G i` and `H`.
* The functors `TF`, `TG i` and `TH` with the inclusions `ιF`, `ιG i` and `ιH` are the extensions
  to nonnegatively graded complexes, described as in Remark 1.2.3.21. The sign of the differential
  of the `j`th variable uses the degrees of the earlier variables, for `G i` only those in the
  group. All claims hold for every choice of these extensions.
* The map `β k p j : [p j] → [k]` is the inclusion of the `j`th block. It adds the sum of the
  degrees `p j'` with `j' < j`. It is defined for every finite linearly ordered set of variables.
* The functors `NA j`, `NB i` and `NC` are normalized chain complex functors, given as
  quasi-inverses of the Dold–Kan construction `Γ₀`. The maps `VA j`, `VB i` and `VC` are the
  projections from the unnormalized complexes, as in Remark 1.2.3.16.

The functor `R` applies the `TG i` to the groups of a family of complexes. The claims are as
follows.
* The functor `H` is multi-additive. The source uses this without saying so.
* The composite of `R` and `TF` is isomorphic to `TH`. The isomorphism `κ` identifies the summands
  without a sign. For degrees `p`, the summand of `F` belongs to the sums of `p` over the groups,
  and the summand of `G i` to the restriction of `p` to the `i`th group. This formula holds for `κ`
  and for no other isomorphism.
* The Alexander–Whitney maps of `F`, `G i` and `H` exist. The unnormalized maps `aF`, `aG i` and
  `aH` are given by the printed sums. The normalized maps `bF`, `bG i` and `bH` are chain maps for
  which the printed squares commute. The projections are split epimorphisms, so this
  determines them.
* For every family `X` of simplicial objects, `aH X` is the map `aF` of the family of the
  `G i (X)`, followed by the value of `TF` on the maps `aG i`, followed by `κ`. The same holds for
  `bH`, `bF` and `bG`. The printed identification of `H (X)` with the composite is an equality by
  definition.

The set `Finset.univ.piAntidiag k` consists of the families of degrees with sum `k`. The
unnormalized complex is Mathlib's `alternatingFaceMapComplex`, and nonnegatively graded complexes
are taken as `ChainComplex _ ℕ`. Additivity of a category is read as a `Preadditive` structure and
finite biproducts. The categories `A j` share their universe levels, and so do the `B i`. -/
def alexanderWhitneyComposition : Prop :=
  ∀ (n m : ℕ) (α : Fin n →o Fin m)
    (A : Fin n → Type u₁) [∀ j, Category.{v₁} (A j)] [∀ j, Preadditive (A j)]
    [∀ j, HasFiniteBiproducts (A j)] [∀ j, IsIdempotentComplete (A j)]
    (B : Fin m → Type u₂) [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
    [∀ i, HasFiniteBiproducts (B i)] [∀ i, IsIdempotentComplete (B i)]
    (C : Type u₃) [Category.{v₃} C] [Preadditive C] [HasFiniteBiproducts C]
    [IsIdempotentComplete C]
    (F : (∀ i, B i) ⥤ C) (G : ∀ i, (∀ j : {j // α j = i}, A j) ⥤ B i),
    (∀ (i : Fin m) (Y : ∀ i, B i), PreservesFiniteCoproducts
      (Functor.pi' (fun i' => if h : i = i' then h ▸ 𝟭 (B i) else
        (Functor.const (B i)).obj (Y i')) ⋙ F)) →
    (∀ (i : Fin m) (j : {j // α j = i}) (X : ∀ j : {j // α j = i}, A j), PreservesFiniteCoproducts
      (Functor.pi' (fun j' : {j // α j = i} => if h : j = j' then h ▸ 𝟭 (A j) else
        (Functor.const (A j)).obj (X j')) ⋙ G i)) →
    let H : (∀ j, A j) ⥤ C :=
      Functor.pi' (fun i => Functor.pi' (fun j : {j // α j = i} => Pi.eval A j) ⋙ G i) ⋙ F
    (∀ (j : Fin n) (X : ∀ j, A j), PreservesFiniteCoproducts
      (Functor.pi' (fun j' => if h : j = j' then h ▸ 𝟭 (A j) else
        (Functor.const (A j)).obj (X j')) ⋙ H)) ∧
    let β {J : Type} [Fintype J] [LinearOrder J] (k : ℕ) (p : J → ℕ) (hp : ∑ j, p j = k) (j : J) :
        ⦋p j⦌ ⟶ ⦋k⦌ :=
      SimplexCategory.mkHom
        { toFun := fun l => ⟨(∑ j' with j' < j, p j') + l, by
            have h := Finset.sum_le_univ_sum_of_nonneg (f := p) (fun _ => Nat.zero_le _)
              (s := insert j (Finset.univ.filter (· < j)))
            rw [Finset.sum_insert (by simp), hp] at h
            omega⟩
          monotone' := fun l l' h => by
            have : (l : ℕ) ≤ l' := h
            exact Fin.mk_le_mk.2 (by omega) }
    let δF (L : ∀ i, ChainComplex (B i) ℕ) (q : Fin m → ℕ) (i : Fin m) :
        (fun i' => (L i').X (q i')) ⟶ fun i' => (L i').X (Function.update q i (q i - 1) i') :=
      fun i' => if h : i' = i then (L i').d _ _
        else ((L i').XIsoOfEq (Function.update_of_ne h _ _).symm).hom
    let δG (i : Fin m) (K : ∀ j : {j // α j = i}, ChainComplex (A j) ℕ)
        (p : {j // α j = i} → ℕ) (j : {j // α j = i}) :
        (fun j' => (K j').X (p j')) ⟶ fun j' => (K j').X (Function.update p j (p j - 1) j') :=
      fun j' => if h : j' = j then (K j').d _ _
        else ((K j').XIsoOfEq (Function.update_of_ne h _ _).symm).hom
    let δH (K : ∀ j, ChainComplex (A j) ℕ) (p : Fin n → ℕ) (j : Fin n) :
        (fun j' => (K j').X (p j')) ⟶ fun j' => (K j').X (Function.update p j (p j - 1) j') :=
      fun j' => if h : j' = j then (K j').d _ _
        else ((K j').XIsoOfEq (Function.update_of_ne h _ _).symm).hom
    ∀ (TF : (∀ i, ChainComplex (B i) ℕ) ⥤ ChainComplex C ℕ)
      (ιF : ∀ (L : ∀ i, ChainComplex (B i) ℕ) (k : ℕ) (q : Fin m → ℕ), ∑ i, q i = k →
        (F.obj (fun i => (L i).X (q i)) ⟶ (TF.obj L).X k)),
      (∀ (L : ∀ i, ChainComplex (B i) ℕ) (k : ℕ),
        Nonempty (IsColimit (Cofan.mk ((TF.obj L).X k)
          fun q : {q : Fin m → ℕ // ∑ i, q i = k} => ιF L k q.1 q.2))) →
      (∀ (L : ∀ i, ChainComplex (B i) ℕ) (k : ℕ) (q : Fin m → ℕ) (hq : ∑ i, q i = k + 1),
        ιF L (k + 1) q hq ≫ (TF.obj L).d (k + 1) k =
          ∑ i, if h : ∑ i', Function.update q i (q i - 1) i' = k then
              (-1 : ℤ) ^ (∑ i' with i' < i, q i') •
                F.map (δF L q i) ≫ ιF L k (Function.update q i (q i - 1)) h
            else 0) →
      (∀ (L L' : ∀ i, ChainComplex (B i) ℕ) (f : L ⟶ L') (k : ℕ) (q : Fin m → ℕ)
          (hq : ∑ i, q i = k),
        ιF L k q hq ≫ (TF.map f).f k = F.map (fun i => (f i).f (q i)) ≫ ιF L' k q hq) →
    ∀ (TG : ∀ i, (∀ j : {j // α j = i}, ChainComplex (A j) ℕ) ⥤ ChainComplex (B i) ℕ)
      (ιG : ∀ (i : Fin m) (K : ∀ j : {j // α j = i}, ChainComplex (A j) ℕ) (k : ℕ)
        (p : {j // α j = i} → ℕ), ∑ j, p j = k →
          ((G i).obj (fun j => (K j).X (p j)) ⟶ ((TG i).obj K).X k)),
      (∀ (i : Fin m) (K : ∀ j : {j // α j = i}, ChainComplex (A j) ℕ) (k : ℕ),
        Nonempty (IsColimit (Cofan.mk (((TG i).obj K).X k)
          fun p : {p : {j // α j = i} → ℕ // ∑ j, p j = k} => ιG i K k p.1 p.2))) →
      (∀ (i : Fin m) (K : ∀ j : {j // α j = i}, ChainComplex (A j) ℕ) (k : ℕ)
          (p : {j // α j = i} → ℕ) (hp : ∑ j, p j = k + 1),
        ιG i K (k + 1) p hp ≫ ((TG i).obj K).d (k + 1) k =
          ∑ j, if h : ∑ j', Function.update p j (p j - 1) j' = k then
              (-1 : ℤ) ^ (∑ j' with j' < j, p j') •
                (G i).map (δG i K p j) ≫ ιG i K k (Function.update p j (p j - 1)) h
            else 0) →
      (∀ (i : Fin m) (K K' : ∀ j : {j // α j = i}, ChainComplex (A j) ℕ) (f : K ⟶ K') (k : ℕ)
          (p : {j // α j = i} → ℕ) (hp : ∑ j, p j = k),
        ιG i K k p hp ≫ ((TG i).map f).f k =
          (G i).map (fun j => (f j).f (p j)) ≫ ιG i K' k p hp) →
    ∀ (TH : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex C ℕ)
      (ιH : ∀ (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : Fin n → ℕ), ∑ j, p j = k →
        (H.obj (fun j => (K j).X (p j)) ⟶ (TH.obj K).X k)),
      (∀ (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ),
        Nonempty (IsColimit (Cofan.mk ((TH.obj K).X k)
          fun p : {p : Fin n → ℕ // ∑ j, p j = k} => ιH K k p.1 p.2))) →
      (∀ (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : Fin n → ℕ) (hp : ∑ j, p j = k + 1),
        ιH K (k + 1) p hp ≫ (TH.obj K).d (k + 1) k =
          ∑ j, if h : ∑ j', Function.update p j (p j - 1) j' = k then
              (-1 : ℤ) ^ (∑ j' with j' < j, p j') •
                H.map (δH K p j) ≫ ιH K k (Function.update p j (p j - 1)) h
            else 0) →
      (∀ (K K' : ∀ j, ChainComplex (A j) ℕ) (f : K ⟶ K') (k : ℕ) (p : Fin n → ℕ)
          (hp : ∑ j, p j = k),
        ιH K k p hp ≫ (TH.map f).f k = H.map (fun j => (f j).f (p j)) ≫ ιH K' k p hp) →
    let R : (∀ j, ChainComplex (A j) ℕ) ⥤ ∀ i, ChainComplex (B i) ℕ :=
      Functor.pi' fun i =>
        Functor.pi' (fun j : {j // α j = i} => Pi.eval (fun j => ChainComplex (A j) ℕ) j) ⋙ TG i
    ∃ κ : R ⋙ TF ≅ TH,
      (∀ κ' : R ⋙ TF ≅ TH, κ' = κ ↔
        ∀ (K : ∀ j, ChainComplex (A j) ℕ) (k : ℕ) (p : Fin n → ℕ) (hp : ∑ j, p j = k),
          F.map (fun i => ιG i (fun j => K j) (∑ j : {j // α j = i}, p j) (fun j => p j) rfl) ≫
              ιF (R.obj K) k (fun i => ∑ j : {j // α j = i}, p j)
                ((Fintype.sum_fiberwise α p).trans hp) ≫ (κ'.hom.app K).f k =
            ιH K k p hp) ∧
      ∀ (NA : ∀ j, SimplicialObject (A j) ⥤ ChainComplex (A j) ℕ)
        (eA : ∀ j, NA j ⋙ AlgebraicTopology.DoldKan.Γ₀ ≅ 𝟭 (SimplicialObject (A j)))
        (NB : ∀ i, SimplicialObject (B i) ⥤ ChainComplex (B i) ℕ)
        (eB : ∀ i, NB i ⋙ AlgebraicTopology.DoldKan.Γ₀ ≅ 𝟭 (SimplicialObject (B i)))
        (NC : SimplicialObject C ⥤ ChainComplex C ℕ)
        (eC : NC ⋙ AlgebraicTopology.DoldKan.Γ₀ ≅ 𝟭 (SimplicialObject C)),
      ∃ (VA : ∀ j, AlgebraicTopology.alternatingFaceMapComplex (A j) ⟶ NA j)
        (VB : ∀ i, AlgebraicTopology.alternatingFaceMapComplex (B i) ⟶ NB i)
        (VC : AlgebraicTopology.alternatingFaceMapComplex C ⟶ NC),
        (∀ j (X : SimplicialObject (A j)) (k : ℕ), ((VA j).app X).f k =
          ((eA j).inv.app X).app (op ⦋k⦌) ≫
            (AlgebraicTopology.DoldKan.Γ₀.splitting ((NA j).obj X)).πSummand
              (SimplicialObject.Splitting.IndexSet.id (op ⦋k⦌))) ∧
        (∀ i (Y : SimplicialObject (B i)) (k : ℕ), ((VB i).app Y).f k =
          ((eB i).inv.app Y).app (op ⦋k⦌) ≫
            (AlgebraicTopology.DoldKan.Γ₀.splitting ((NB i).obj Y)).πSummand
              (SimplicialObject.Splitting.IndexSet.id (op ⦋k⦌))) ∧
        (∀ (Z : SimplicialObject C) (k : ℕ), (VC.app Z).f k =
          (eC.inv.app Z).app (op ⦋k⦌) ≫
            (AlgebraicTopology.DoldKan.Γ₀.splitting (NC.obj Z)).πSummand
              (SimplicialObject.Splitting.IndexSet.id (op ⦋k⦌))) ∧
        ∃ (aF : ∀ Y : ∀ i, SimplicialObject (B i),
            (AlgebraicTopology.alternatingFaceMapComplex C).obj (Functor.pi' Y ⋙ F) ⟶
              TF.obj fun i => (AlgebraicTopology.alternatingFaceMapComplex (B i)).obj (Y i))
          (aG : ∀ (i : Fin m) (X : ∀ j : {j // α j = i}, SimplicialObject (A j)),
            (AlgebraicTopology.alternatingFaceMapComplex (B i)).obj (Functor.pi' X ⋙ G i) ⟶
              (TG i).obj fun j => (AlgebraicTopology.alternatingFaceMapComplex (A j)).obj (X j))
          (aH : ∀ X : ∀ j, SimplicialObject (A j),
            (AlgebraicTopology.alternatingFaceMapComplex C).obj (Functor.pi' X ⋙ H) ⟶
              TH.obj fun j => (AlgebraicTopology.alternatingFaceMapComplex (A j)).obj (X j))
          (bF : ∀ Y : ∀ i, SimplicialObject (B i),
            NC.obj (Functor.pi' Y ⋙ F) ⟶ TF.obj fun i => (NB i).obj (Y i))
          (bG : ∀ (i : Fin m) (X : ∀ j : {j // α j = i}, SimplicialObject (A j)),
            (NB i).obj (Functor.pi' X ⋙ G i) ⟶ (TG i).obj fun j => (NA j).obj (X j))
          (bH : ∀ X : ∀ j, SimplicialObject (A j),
            NC.obj (Functor.pi' X ⋙ H) ⟶ TH.obj fun j => (NA j).obj (X j)),
          (∀ Y k, (aF Y).f k = ∑ q ∈ (Finset.univ.piAntidiag k).attach,
            F.map (fun i => (Y i).map (β k q.1 (Finset.mem_piAntidiag.1 q.2).1 i).op) ≫
              ιF (fun i => (AlgebraicTopology.alternatingFaceMapComplex (B i)).obj (Y i))
                k q.1 (Finset.mem_piAntidiag.1 q.2).1) ∧
          (∀ i X k, (aG i X).f k = ∑ p ∈ (Finset.univ.piAntidiag k).attach,
            (G i).map (fun j => (X j).map (β k p.1 (Finset.mem_piAntidiag.1 p.2).1 j).op) ≫
              ιG i (fun j => (AlgebraicTopology.alternatingFaceMapComplex (A j)).obj (X j))
                k p.1 (Finset.mem_piAntidiag.1 p.2).1) ∧
          (∀ X k, (aH X).f k = ∑ p ∈ (Finset.univ.piAntidiag k).attach,
            H.map (fun j => (X j).map (β k p.1 (Finset.mem_piAntidiag.1 p.2).1 j).op) ≫
              ιH (fun j => (AlgebraicTopology.alternatingFaceMapComplex (A j)).obj (X j))
                k p.1 (Finset.mem_piAntidiag.1 p.2).1) ∧
          (∀ Y, VC.app (Functor.pi' Y ⋙ F) ≫ bF Y = aF Y ≫ TF.map fun i => (VB i).app (Y i)) ∧
          (∀ i X, (VB i).app (Functor.pi' X ⋙ G i) ≫ bG i X =
            aG i X ≫ (TG i).map fun j => (VA j).app (X j)) ∧
          (∀ X, VC.app (Functor.pi' X ⋙ H) ≫ bH X = aH X ≫ TH.map fun j => (VA j).app (X j)) ∧
          ∀ X : ∀ j, SimplicialObject (A j),
            let Y (i : Fin m) : SimplicialObject (B i) :=
              Functor.pi' (fun j : {j // α j = i} => X j) ⋙ G i
            aH X = aF Y ≫ TF.map (fun i => aG i fun j => X j) ≫
              κ.hom.app (fun j => (AlgebraicTopology.alternatingFaceMapComplex (A j)).obj (X j)) ∧
            bH X = bF Y ≫ TF.map (fun i => bG i fun j => X j) ≫
              κ.hom.app fun j => (NA j).obj (X j)

end HASpec
