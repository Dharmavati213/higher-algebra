module

public import HigherAlgebra.DoldKan.SimplexFamilyProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Products on the simplicial sets of normalized families

The simplicial set `normalizedFamilies M` of a chain complex `M` is functorial in `M`. A cycle of
degree `0` gives a point of it. A pairing of `M` and `N` with values in `P` that satisfies the
Leibniz rule gives a map `normalizedFamilies M ⊗ normalizedFamilies N ⟶ normalizedFamilies P`, the
Alexander–Whitney product.

Let `T` be the truncation of `M` to degrees `≥ 0`. We describe these maps by the isomorphism
`gammaIso` with the simplicial set that underlies the Dold–Kan construction of `T`. The *chain* of
an `n`-simplex `y` of `Γ₀.obj T` is its projection to the summand `T.X n` of the identity of `⦋n⦌`.
It is the value at the identity of the family of `y`, see `gammaEquiv_apply_id`. The chain of a
product of `y` and `z` is the sum over `0 ≤ p ≤ n` of the products of the chain of the front face of
`y` on `0, …, p` and the chain of the back face of `z` on `p, …, n`, see `prod_gammaEquiv_apply_id`.

A simplex of `Γ₀.obj T` is determined by the chains of all its restrictions, see
`gamma_simplex_ext`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open HigherToposTheory.ChainComplexMappingComposition HigherAlgebra.Homology
open CategoryTheory.SimplicialObject
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan

variable {k : Type u} [CommRing k] {M N P Q : ChainComplex (ModuleCat.{v} k) ℤ}

/-- Two maps to the simplicial set of normalized families are equal if they have the same values. -/
theorem normalizedFamilies_hom_ext {K : SSet.{v}} {f g : K ⟶ normalizedFamilies M}
    (h : ∀ (n : ℕ) (x : K _⦋n⦌), (f.app (op ⦋n⦌) x).1 = (g.app (op ⦋n⦌) x).1) : f = g :=
  NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (h Δ.unop.len x))

/-- The simplicial set of normalized families is functorial in the chain complex. -/
@[simps obj]
def normalizedFamiliesFunctor (k : Type u) [CommRing k] :
    ChainComplex (ModuleCat.{v} k) ℤ ⥤ SSet.{v} where
  obj M := normalizedFamilies M
  map φ := { app n := ↾fun c => ⟨c.1.map φ, c.2.map φ⟩ }

/-- The family of a simplex of the image under a chain map. -/
theorem normalizedFamiliesFunctor_map_app (φ : M ⟶ N) {n : ℕ} (c : (normalizedFamilies M) _⦋n⦌) :
    (((normalizedFamiliesFunctor k).map φ).app (op ⦋n⦌) c).1 = c.1.map φ :=
  rfl

/-- The point of the simplicial set of normalized families that belongs to a cycle of degree
`0`. -/
def normalizedFamiliesUnit (e : M.X 0) (he : M.d 0 (-1) e = 0) :
    𝟙_ SSet.{v} ⟶ normalizedFamilies M where
  app n := ↾fun _ => ⟨SimplexFamily.unit n.unop.len e, SimplexFamily.isNormalized_unit he⟩
  naturality _ _ β := ConcreteCategory.hom_ext _ _ fun _ =>
    Subtype.ext (SimplexFamily.unit_pullback e β.unop).symm

/-- The Alexander–Whitney product of normalized families for a pairing with the Leibniz rule. -/
def normalizedFamiliesProd (b : ComplexPairing M N P) (hb : b.IsLeibniz) :
    normalizedFamilies M ⊗ normalizedFamilies N ⟶ normalizedFamilies P where
  app _ := ↾fun x => ⟨SimplexFamily.prod b x.1.1 x.2.1, x.1.2.prod hb x.2.2⟩
  naturality _ _ β := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (SimplexFamily.prod_pullback b x.1.1 x.2.1 β.unop).symm

section Gamma

variable {T : ChainComplex AddCommGrpCat.{v} ℕ} {i : ∀ n : ℕ, T.X n →+ M.X (n : ℤ)}
  (hi : IsTruncation M T i)

/-- The value at the identity of the family of `y` is the chain of `y`. -/
theorem gammaEquiv_apply_id (n : ℕ) (y : (Γ₀.obj T) _⦋n⦌) :
    (gammaEquiv hi n y).1 n (𝟙 _) =
      i n ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋n⦌)) y) := by
  rw [gammaEquiv_apply, op_id, (Γ₀.obj T).map_id]
  rfl

/-- The family of a restriction is the restriction of the family. -/
theorem gammaEquiv_map {n l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) (y : (Γ₀.obj T) _⦋n⦌) :
    (gammaEquiv hi l ((Γ₀.obj T).map β.op y)).1 = (gammaEquiv hi n y).1.pullback β := by
  funext m α
  refine (gammaEquiv_apply hi l _ m α).trans (Eq.trans ?_ (gammaEquiv_apply hi n y m _).symm)
  exact congrArg (fun t => i m ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) t))
    (ConcreteCategory.congr_hom ((Γ₀.obj T).map_comp β.op α.op) y).symm

/-- The family of a sum is the sum of the families. -/
theorem gammaEquiv_add (n : ℕ) (y z : (Γ₀.obj T) _⦋n⦌) :
    (gammaEquiv hi n (y + z)).1 = (gammaEquiv hi n y).1 + (gammaEquiv hi n z).1 := by
  funext m α
  refine (gammaEquiv_apply hi n _ m α).trans (Eq.trans ?_
    (congrArg₂ (· + ·) (gammaEquiv_apply hi n y m α) (gammaEquiv_apply hi n z m α)).symm)
  rw [map_add, map_add]
  exact map_add (i m) _ _

private theorem front_eq {n : ℕ} (p : Fin (n + 1)) :
    front p = SimplexCategory.subinterval 0 p (by lia) := by
  ext j : 3
  exact Fin.ext (Nat.add_comm _ _)

private theorem back_eq {n : ℕ} (p : Fin (n + 1)) :
    back p = SimplexCategory.subinterval p (n - p) (by lia) := by
  ext j : 3
  exact Fin.ext (Nat.add_comm _ _)

/-- The chain of the product of two simplices, in terms of the chains of the front faces of the
first and of the back faces of the second. -/
theorem prod_gammaEquiv_apply_id {T' : ChainComplex AddCommGrpCat.{v} ℕ}
    {i' : ∀ n : ℕ, T'.X n →+ N.X (n : ℤ)} (hi' : IsTruncation N T' i') (b : ComplexPairing M N P)
    {n : ℕ} (y : (Γ₀.obj T) _⦋n⦌) (z : (Γ₀.obj T') _⦋n⦌) :
    SimplexFamily.prod b (gammaEquiv hi n y).1 (gammaEquiv hi' n z).1 n (𝟙 _) =
      ∑ p : Fin (n + 1), b (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
        (i p ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋p⦌))
          ((Γ₀.obj T).map (SimplexCategory.subinterval 0 p (by lia)).op y)))
        (i' (n - p) ((Γ₀.splitting T').πSummand (Splitting.IndexSet.id (op ⦋n - p⦌))
          ((Γ₀.obj T').map (SimplexCategory.subinterval p (n - p) (by lia)).op z))) := by
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Category.comp_id, Category.comp_id, front_eq, back_eq]
  exact congrArg₂ (fun s t => b _ s t) (gammaEquiv_apply hi n y _ _) (gammaEquiv_apply hi' n z _ _)

/-- A chain map and a compatible map of the truncations induce the same map on simplices. -/
theorem gammaEquiv_naturality {T' : ChainComplex AddCommGrpCat.{v} ℕ}
    {i' : ∀ n : ℕ, T'.X n →+ N.X (n : ℤ)} (hi' : IsTruncation N T' i') (φ : M ⟶ N) (f : T ⟶ T')
    (h : ∀ (n : ℕ) (x : T.X n), i' n (f.f n x) = φ.f n (i n x)) {n : ℕ} (y : (Γ₀.obj T) _⦋n⦌) :
    (gammaEquiv hi' n ((Γ₀.map f).app (op ⦋n⦌) y)).1 = (gammaEquiv hi n y).1.map φ := by
  funext m α
  refine (gammaEquiv_apply hi' n _ m α).trans (Eq.trans ?_
    ((h m _).trans (congrArg (φ.f m) (gammaEquiv_apply hi n y m α).symm)))
  refine congrArg (i' m) ?_
  rw [← Normalization.gamma_r_f, ← Normalization.gamma_r_f]
  refine (congrArg _ (ConcreteCategory.congr_hom ((Γ₀.map f).naturality α.op) y).symm).trans ?_
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (Normalization.r_naturality _ _ (Normalization.gamma_naturality f)) m) _

/-- A simplex of the Dold–Kan construction is determined by the chains of its restrictions. -/
theorem gamma_simplex_ext {T : ChainComplex AddCommGrpCat.{v} ℕ} {n : ℕ}
    {y z : (Γ₀.obj T) _⦋n⦌}
    (h : ∀ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
      (Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) ((Γ₀.obj T).map α.op y) =
        (Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) ((Γ₀.obj T).map α.op z)) :
    y = z := by
  refine (freeStdSimplexHomEquiv (Γ₀.obj T) n).symm.injective
    ((homΓ₀Equiv _ T).injective ?_)
  have key (f : freeStdSimplex.{v} n ⟶ Γ₀.obj T) : homΓ₀Equiv _ T f =
      (Normalization.moore _).i ≫
        AlternatingFaceMapComplex.map f ≫ (Normalization.gamma T).r := by
    rw [← r_comp_homΓ₀Equiv, Retract.retract_assoc]
  rw [key, key]
  refine congrArg _ (HomologicalComplex.hom_ext _ _ fun m => freeStdSimplex_obj_hom_ext fun α => ?_)
  refine ((congrArg ((Normalization.gamma T).r.f m) (freeStdSimplexLift_app_simplexGen y α)).trans
    ?_).trans (congrArg ((Normalization.gamma T).r.f m)
      (freeStdSimplexLift_app_simplexGen z α)).symm
  rw [Normalization.gamma_r_f]
  exact h m α

end Gamma

end HigherAlgebra.DoldKan
