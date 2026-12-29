module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Free simplicial abelian groups

The free simplicial abelian group on a simplicial set `K` is `K` followed by the free abelian group
functor. This gives a left adjoint of the forgetful functor from simplicial abelian groups to
simplicial sets.

Maps out of a free simplicial abelian group are determined on simplices. Maps out of the free
simplicial abelian group on `Δ[n]` are determined on the simplex that belongs to the identity
of `⦋n⦌`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

/-- The functor that sends a simplicial set to its free simplicial abelian group. -/
abbrev free : SSet.{u} ⥤ SimplicialObject AddCommGrpCat.{u} :=
  (SimplicialObject.whiskering _ _).obj AddCommGrpCat.free

/-- The functor that sends a simplicial abelian group to its underlying simplicial set. -/
local macro "𝐔" : term =>
  `(Functor.obj (SimplicialObject.whiskering _ _) (forget AddCommGrpCat))

/-- The free simplicial abelian group is left adjoint to the underlying simplicial set. -/
def freeAdjunction : free.{u} ⊣ 𝐔 :=
  AddCommGrpCat.adj.whiskerRight _

/-- A simplex, as a basis element of the free simplicial abelian group. -/
abbrev ofSimplex {K : SSet.{u}} {Δ : SimplexCategoryᵒᵖ} (x : K.obj Δ) : (free.obj K).obj Δ :=
  FreeAbelianGroup.of x

/-- The unit of the adjunction sends a simplex to its basis element. -/
theorem freeAdjunction_unit_app_app (K : SSet.{u}) (Δ : SimplexCategoryᵒᵖ) (x : K.obj Δ) :
    (freeAdjunction.unit.app K).app Δ x = ofSimplex x :=
  rfl

/-- A map to a simplicial abelian group extends uniquely to the free simplicial abelian group. -/
theorem existsUnique_unit_comp_eq {K : SSet.{u}} {A : SimplicialObject AddCommGrpCat.{u}}
    (f : K ⟶ (𝐔).obj A) :
    ∃! g : free.obj K ⟶ A, freeAdjunction.unit.app K ≫ (𝐔).map g = f :=
  (freeAdjunction.homEquiv K A).bijective.existsUnique f

variable {K L : SSet.{u}} {A : SimplicialObject AddCommGrpCat.{u}}

/-- Homomorphisms from a free abelian group are determined on the basis elements. -/
theorem free_obj_hom_ext {T : Type u} {G : AddCommGrpCat.{u}} {f g : AddCommGrpCat.free.obj T ⟶ G}
    (h : ∀ x : T, f (FreeAbelianGroup.of x) = g (FreeAbelianGroup.of x)) : f = g :=
  AddCommGrpCat.hom_ext (FreeAbelianGroup.lift.symm.injective (funext h))

/-- Maps out of a free simplicial abelian group are determined on simplices. -/
theorem free_hom_ext {f g : free.obj K ⟶ A}
    (h : ∀ (m : ℕ) (x : K _⦋m⦌), f.app (op ⦋m⦌) (ofSimplex x) = g.app (op ⦋m⦌) (ofSimplex x)) :
    f = g :=
  NatTrans.ext (funext fun Δ => free_obj_hom_ext (h Δ.unop.len))

/-- A map of simplicial sets induces the expected map on basis elements. -/
theorem free_map_app_ofSimplex (f : K ⟶ L) {Δ : SimplexCategoryᵒᵖ} (x : K.obj Δ) :
    (free.map f).app Δ (ofSimplex x) = ofSimplex (f.app Δ x) :=
  FreeAbelianGroup.map_of_apply x

/-- The structure maps of a free simplicial abelian group on basis elements. -/
theorem free_obj_map_ofSimplex {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (x : K.obj Δ) :
    (free.obj K).map θ (ofSimplex x) = ofSimplex (K.map θ x) :=
  FreeAbelianGroup.map_of_apply x

/-- The basis element of the free simplicial abelian group on `Δ[n]` that belongs to a map
`⦋m⦌ ⟶ ⦋n⦌`. -/
abbrev ofHom {m n : ℕ} (β : ⦋m⦌ ⟶ ⦋n⦌) : free.obj (Δ[n] : SSet.{u}) _⦋m⦌ :=
  ofSimplex (SSet.stdSimplex.objEquiv.symm β)

/-- A map out of the free simplicial abelian group on `Δ[n]` is determined by its value on the
identity of `⦋n⦌`. -/
theorem app_ofHom {m n : ℕ} (f : free.obj (Δ[n] : SSet.{u}) ⟶ A) (β : ⦋m⦌ ⟶ ⦋n⦌) :
    f.app (op ⦋m⦌) (ofHom β) = A.map β.op (f.app (op ⦋n⦌) (ofHom (𝟙 ⦋n⦌))) := by
  have h : (free.obj (Δ[n] : SSet.{u})).map β.op (ofHom (𝟙 ⦋n⦌)) = ofHom β :=
    (free_obj_map_ofSimplex _ _).trans
      (congrArg (fun γ => ofHom γ) (Category.comp_id β : β ≫ 𝟙 _ = β))
  rw [← h]
  exact ConcreteCategory.congr_hom (f.naturality β.op) _

/-- Maps out of the free simplicial abelian group on `Δ[n]` correspond to elements of degree `n`. -/
def freeStdSimplexHomEquiv (A : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    (free.obj (Δ[n] : SSet.{u}) ⟶ A) ≃ A _⦋n⦌ :=
  (freeAdjunction.homEquiv _ A).trans SSet.yonedaEquiv

/-- The equivalence `freeStdSimplexHomEquiv` is evaluation at the identity of `⦋n⦌`. -/
theorem freeStdSimplexHomEquiv_apply {n : ℕ} (f : free.obj (Δ[n] : SSet.{u}) ⟶ A) :
    freeStdSimplexHomEquiv A n f = f.app (op ⦋n⦌) (ofHom (𝟙 ⦋n⦌)) :=
  rfl

/-- Two maps out of the free simplicial abelian group on `Δ[n]` are equal if they agree on the
identity of `⦋n⦌`. -/
theorem free_stdSimplex_hom_ext {n : ℕ} {f g : free.obj (Δ[n] : SSet.{u}) ⟶ A}
    (h : f.app (op ⦋n⦌) (ofHom (𝟙 ⦋n⦌)) = g.app (op ⦋n⦌) (ofHom (𝟙 ⦋n⦌))) : f = g :=
  (freeStdSimplexHomEquiv A n).injective h

end HigherAlgebra.SimplicialAbelian
