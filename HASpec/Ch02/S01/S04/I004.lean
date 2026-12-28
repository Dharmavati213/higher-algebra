module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter3.SharpSliceEnrichment
public import HigherToposTheory.Chapter5.FactorizationSystems

@[expose] public section

open CategoryTheory CartesianMonoidalCategory HigherAlgebra MonoidalCategory MonoidalClosed
open Opposite SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveEdge)
open HigherToposTheory.MarkedSSet (sharp sharpHomEquiv sharpMapOver sharpMapOverComp sharpMapOverId
  sharpMapOverUnitEquiv sharpMapOverUnitEquiv_comp sharpMapOverUnitEquiv_id)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.4.4. For an ∞-preoperad `X` and a simplicial set `K` the tensor
`X ⊗ K` is the product `X × K♯` of marked simplicial sets, where `K♯` has all edges marked. Its map
to `N(Fin∗)` is the projection to `X` followed by the map of `X`. The functor `tensor` writes this
out, also on morphisms in both variables.

There are three claims.
* `tensor` behaves like an action of simplicial sets. The projection `pr X K : X ⊗ K ⟶ X` is an
  isomorphism for the point `K = Δ[0]`. The rebracketing map
  `assoc X K L : (X ⊗ K) ⊗ L ⟶ X ⊗ (K × L)` is an isomorphism. The coherence of these maps is not
  stated.
* `tensor` makes the category `POp` of ∞-preoperads a simplicial category. The mapping space
  `Map X Y` has as `n`-simplices the morphisms `X ⊗ Δⁿ ⟶ Y`, with the evident restriction maps. The
  composite of `a : X ⊗ Δⁿ ⟶ Y` and `b : Y ⊗ Δⁿ ⟶ Z` is `X ⊗ Δⁿ ⟶ (X ⊗ Δⁿ) ⊗ Δⁿ ⟶ Y ⊗ Δⁿ ⟶ Z`, where
  the first map `dup` is the diagonal of `Δⁿ`. A morphism `f : X ⟶ Y` corresponds to the simplices
  `X ⊗ Δⁿ ⟶ X ⟶ Y`. In particular the identity of `X` corresponds to the projections.
* The simplicial category is tensored, with `X ⊗ K` as tensor. The simplex of `Map X (X ⊗ K)` given
  by a simplex `k : Δⁿ ⟶ K` is `X ⊗ k`. This is `family X K`. Composition with it is an isomorphism
  from the mapping space `Map (X ⊗ K) Y` to the simplicial set `Map X Y ^ K`.

The simplicial category is given as an instance of the class `EnrichedOrdinaryCategory SSet`. The
instance restricts the library enrichment of the category `MarkedSSetOver N(Fin∗)`, whose mapping
spaces are written `Map♯` in Higher Topos Theory, §3.1.3. The isomorphisms `θ` identify it with the
structure described above. The same instance is used in Proposition 2.1.4.6.

`POp` is the full subcategory of `MarkedSSetOver N(Fin∗)` on the objects whose marked edges have
inert image. It is compared with the printed definition in Definition 2.1.4.2. -/
def preoperadTensor : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let isPreoperad : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let POp := isPreoperad.FullSubcategory
  let tensor : POp ⥤ SSet.{u} ⥤ POp :=
    { obj := fun X ↦
        { obj := fun K ↦ ⟨Over.mk (fst X.obj.left (sharp.obj K) ≫ X.obj.hom),
            fun e he ↦ X.property (e ≫ fst X.obj.left.obj K) he.1⟩
          map := fun k ↦ ObjectProperty.homMk (Over.homMk (X.obj.left ◁ sharp.map k)
            (whiskerLeft_fst_assoc _ _ _))
          map_id := fun K ↦ by ext : 3; simp; rfl
          map_comp := fun k l ↦ by ext : 3; simp; rfl }
      map := fun g ↦
        { app := fun K ↦ ObjectProperty.homMk (Over.homMk (g.hom.left ▷ sharp.obj K)
            ((whiskerRight_fst_assoc _ _ _).trans (by rw [Over.w]; rfl)))
          naturality := fun K L k ↦ by ext : 3; simp; rfl }
      map_id := fun X ↦ by ext : 5; simp; rfl
      map_comp := fun g h ↦ by ext : 5; simp; rfl }
  let pr (X : POp) (K : SSet.{u}) : (tensor.obj X).obj K ⟶ X :=
    ObjectProperty.homMk (Over.homMk (fst X.obj.left (sharp.obj K)) rfl)
  let dup (X : POp) (K : SSet.{u}) :
      (tensor.obj X).obj K ⟶ (tensor.obj ((tensor.obj X).obj K)).obj K :=
    ObjectProperty.homMk (Over.homMk (lift (𝟙 _) (snd X.obj.left (sharp.obj K)))
      (lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)))
  let assoc (X : POp) (K L : SSet.{u}) :
      (tensor.obj ((tensor.obj X).obj K)).obj L ⟶ (tensor.obj X).obj (K ⊗ L) :=
    ObjectProperty.homMk (Over.homMk
      (lift (fst (X.obj.left ⊗ sharp.obj K) (sharp.obj L) ≫ fst X.obj.left (sharp.obj K))
        ((sharpHomEquiv _ (K ⊗ L)).symm ((α_ X.obj.left.obj K L).hom ≫ snd _ _)))
      ((lift_fst_assoc _ _ _).trans (Category.assoc _ _ _)))
  let Map (X Y : POp) : SSet.{u} := (SSet.stdSimplex ⋙ tensor.obj X).op ⋙ yoneda.obj Y
  let family (X : POp) (K : SSet.{u}) : K ⟶ Map X ((tensor.obj X).obj K) :=
    { app := fun n ↦ ↾fun k ↦ (tensor.obj X).map (SSet.yonedaEquiv.symm k)
      naturality := fun m n a ↦ by
        ext k
        change (tensor.obj X).map (SSet.yonedaEquiv.symm (K.map a k)) =
          (tensor.obj X).map (SSet.stdSimplex.map a.unop) ≫
            (tensor.obj X).map (SSet.yonedaEquiv.symm k)
        rw [← Functor.map_comp, SSet.yonedaEquiv_symm_naturality_left]
        rfl }
  letI : EnrichedOrdinaryCategory SSet.{u} POp :=
    { Hom := fun X Y ↦ sharpMapOver X.obj Y.obj
      id := fun X ↦ sharpMapOverId X.obj
      comp := fun X Y Z ↦ sharpMapOverComp X.obj Y.obj Z.obj
      id_comp := fun X Y ↦ e_id_comp SSet.{u} X.obj Y.obj
      comp_id := fun X Y ↦ e_comp_id SSet.{u} X.obj Y.obj
      assoc := fun W X Y Z ↦ e_assoc SSet.{u} W.obj X.obj Y.obj Z.obj
      homEquiv := fun {X Y} ↦
        isPreoperad.fullyFaithfulι.homEquiv.trans (sharpMapOverUnitEquiv X.obj Y.obj)
      homEquiv_id := fun X ↦ sharpMapOverUnitEquiv_id X.obj
      homEquiv_comp := fun f g ↦ sharpMapOverUnitEquiv_comp f.hom g.hom }
  (∀ X : POp, IsIso (pr X Δ[0])) ∧ (∀ (X : POp) (K L : SSet.{u}), IsIso (assoc X K L)) ∧
  ∃ θ : ∀ X Y : POp, (X ⟶[SSet.{u}] Y) ≅ Map X Y,
    (∀ (X Y : POp) (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ),
      (θ X Y).hom.app n ((eHomEquiv SSet.{u} f).app n PUnit.unit) =
        pr X (SSet.stdSimplex.obj n.unop) ≫ f) ∧
    (∀ (X Y Z : POp) (n : SimplexCategoryᵒᵖ) (a : (X ⟶[SSet.{u}] Y).obj n)
      (b : (Y ⟶[SSet.{u}] Z).obj n),
      (θ X Z).hom.app n ((eComp SSet.{u} X Y Z).app n (a, b)) =
        dup X (SSet.stdSimplex.obj n.unop) ≫
          (tensor.map ((θ X Y).hom.app n a)).app (SSet.stdSimplex.obj n.unop) ≫
            (θ Y Z).hom.app n b) ∧
    ∀ (X Y : POp) (K : SSet.{u}), IsIso (curry
      (((family X K ≫ (θ X ((tensor.obj X).obj K)).inv) ⊗ₘ
        𝟙 ((tensor.obj X).obj K ⟶[SSet.{u}] Y)) ≫ eComp SSet.{u} X ((tensor.obj X).obj K) Y))

end HASpec
