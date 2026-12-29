module

public import HigherAlgebra.DoldKan.Normalization
public import Mathlib.AlgebraicTopology.DoldKan.GammaCompN
import Mathlib.AlgebraicTopology.DoldKan.Equivalence

/-!
# Normalizations from quasi-inverses of the Dold–Kan construction

Let `Γ₀` be the Dold–Kan construction, from chain complexes to simplicial objects of an additive
category. By definition `Γ₀.obj L` is a direct sum in each degree, and `L.X n` is the summand that
belongs to the identity of `⦋n⦌`. The inclusion of this summand and the projection to it make `L` a
normalization of `Γ₀.obj L`.

Let `N` be a functor with an isomorphism `e : N ⋙ Γ₀ ≅ 𝟭 _`. Transport along `e` makes `N.obj X` a
normalization of `X`, naturally in `X`. So all properties of normalizations hold for `N`. The
category does not have to be idempotent complete for this. If it is, then `Γ₀` is an equivalence,
and such functors `N` exist.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The Dold–Kan construction is an equivalence for every idempotent complete additive category. -/
theorem isEquivalence_Γ₀ [HasFiniteCoproducts C] [IsIdempotentComplete C] :
    (Γ₀ : ChainComplex C ℕ ⥤ SimplicialObject C).IsEquivalence :=
  inferInstanceAs (Idempotents.DoldKan.equivalence (C := C)).inverse.IsEquivalence

namespace Normalization

variable [HasFiniteCoproducts C]

/-- A chain complex `L` is a normalization of `Γ₀.obj L`. -/
noncomputable def gamma (L : ChainComplex C ℕ) : Normalization (Γ₀.obj L) L where
  i := (Γ₀NondegComplexIso L).inv ≫ (Γ₀.splitting L).fromNondegComplex
  r := (Γ₀.splitting L).toNondegComplex ≫ (Γ₀NondegComplexIso L).hom
  r_i := by simp

/-- In degree `n` the map `i` is the inclusion of the summand of the identity of `⦋n⦌`. -/
theorem gamma_i_f (L : ChainComplex C ℕ) (n : ℕ) :
    (gamma L).i.f n =
      ((Γ₀.splitting L).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌)) := by
  refine (Category.id_comp _).trans ((Γ₀.splitting L).fromNondegComplex_f n |>.trans ?_)
  rw [← Splitting.cofan_inj_id]
  exact PInfty_on_Γ₀_splitting_summand_eq_self L

/-- In degree `n` the map `r` is the projection to the summand of the identity of `⦋n⦌`. -/
theorem gamma_r_f (L : ChainComplex C ℕ) (n : ℕ) :
    (gamma L).r.f n = (Γ₀.splitting L).πSummand (Splitting.IndexSet.id (op ⦋n⦌)) := by
  refine (Category.comp_id _).trans (((Γ₀.splitting L).toNondegComplex_f n).trans ?_)
  exact (Γ₀.splitting L).PInfty_comp_πSummand_id n

/-- The normalization of `Γ₀.obj L` by `L` is natural in `L`. -/
theorem gamma_naturality {L M : ChainComplex C ℕ} (f : L ⟶ M) :
    f ≫ (gamma M).i = (gamma L).i ≫ AlternatingFaceMapComplex.map (Γ₀.map f) := by
  ext n
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, gamma_i_f, gamma_i_f,
    AlternatingFaceMapComplex.map_f]
  exact ((Γ₀.splitting L).ι_desc (op ⦋n⦌)
    (fun B => f.f B.1.unop.len ≫ ((Γ₀.splitting M).cofan _).inj B)
    (Splitting.IndexSet.id (op ⦋n⦌))).symm

variable {N : SimplicialObject C ⥤ ChainComplex C ℕ} (e : N ⋙ Γ₀ ≅ 𝟭 (SimplicialObject C))

/-- If `N ⋙ Γ₀` is isomorphic to the identity, then `N.obj X` is a normalization of `X`. -/
noncomputable def ofQuasiInverse (X : SimplicialObject C) : Normalization X (N.obj X) :=
  (gamma (N.obj X)).map (e.app X)

/-- The map `i` is the inclusion of the summand of the identity of `⦋n⦌`, followed by `e`. -/
theorem ofQuasiInverse_i_f (X : SimplicialObject C) (n : ℕ) :
    (ofQuasiInverse e X).i.f n =
      ((Γ₀.splitting (N.obj X)).cofan (op ⦋n⦌)).inj (Splitting.IndexSet.id (op ⦋n⦌)) ≫
        (e.hom.app X).app (op ⦋n⦌) :=
  congrArg (· ≫ (e.hom.app X).app (op ⦋n⦌)) (gamma_i_f (N.obj X) n)

/-- The map `r` is the inverse of `e`, followed by the projection to the summand of the identity of
`⦋n⦌`. -/
theorem ofQuasiInverse_r_f (X : SimplicialObject C) (n : ℕ) :
    (ofQuasiInverse e X).r.f n =
      (e.inv.app X).app (op ⦋n⦌) ≫
        (Γ₀.splitting (N.obj X)).πSummand (Splitting.IndexSet.id (op ⦋n⦌)) :=
  congrArg ((e.inv.app X).app (op ⦋n⦌) ≫ ·) (gamma_r_f (N.obj X) n)

/-- The normalization of `X` by `N.obj X` is natural in `X`. -/
theorem ofQuasiInverse_naturality {X Y : SimplicialObject C} (f : X ⟶ Y) :
    N.map f ≫ (ofQuasiInverse e Y).i =
      (ofQuasiInverse e X).i ≫ AlternatingFaceMapComplex.map f := by
  have h : AlternatingFaceMapComplex.map (Γ₀.map (N.map f)) ≫
      AlternatingFaceMapComplex.map (e.hom.app Y) =
        AlternatingFaceMapComplex.map (e.hom.app X) ≫ AlternatingFaceMapComplex.map f := by
    have := congrArg (alternatingFaceMapComplex C).map (e.hom.naturality f)
    rwa [Functor.map_comp, Functor.map_comp] at this
  change N.map f ≫ (gamma (N.obj Y)).i ≫ AlternatingFaceMapComplex.map (e.hom.app Y) =
    ((gamma (N.obj X)).i ≫ AlternatingFaceMapComplex.map (e.hom.app X)) ≫
      AlternatingFaceMapComplex.map f
  rw [reassoc_of% gamma_naturality (N.map f), h, Category.assoc]
  rfl

/-- The inclusions `N.obj X ⟶ K[X]` as a natural transformation. -/
noncomputable def inclusion : N ⟶ alternatingFaceMapComplex C where
  app X := (ofQuasiInverse e X).i
  naturality _ _ f := ofQuasiInverse_naturality e f

/-- The projections `K[X] ⟶ N.obj X` as a natural transformation. -/
noncomputable def projection : alternatingFaceMapComplex C ⟶ N where
  app X := (ofQuasiInverse e X).r
  naturality _ _ f := r_naturality _ _ (ofQuasiInverse_naturality e f)

/-- The projection is a left inverse of the inclusion. -/
theorem inclusion_projection : inclusion e ≫ projection e = 𝟙 N := by
  ext X : 2
  exact (ofQuasiInverse e X).retract

/-- A functor `N` with `N ⋙ Γ₀ ≅ 𝟭 _` also satisfies `Γ₀ ⋙ N ≅ 𝟭 _`. Both `N.obj (Γ₀.obj L)` and
`L` are normalizations of `Γ₀.obj L`. -/
noncomputable def compIso : Γ₀ ⋙ N ≅ 𝟭 (ChainComplex C ℕ) :=
  natIso (F := Γ₀) (fun L => ofQuasiInverse e (Γ₀.obj L)) gamma
    (fun _ _ f => ofQuasiInverse_naturality e (Γ₀.map f)) (fun _ _ f => gamma_naturality f)

end Normalization

end HigherAlgebra.DoldKan
