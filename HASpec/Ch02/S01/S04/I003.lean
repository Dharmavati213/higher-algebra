module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter5.FactorizationSystems

@[expose] public section

open CategoryTheory HigherAlgebra SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveEdge)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.4.3. The category of ∞-preoperads is the category of marked
simplicial sets over `B`. Here `B` is `N(Fin∗)` with exactly the inert morphisms marked. The functor
`Φ` fixes the identification. It sends an ∞-preoperad `X` with structure map `f : X ⟶ N(Fin∗)` to
the same marked simplicial set `X` with the same map `f`, now read as a map of marked simplicial
sets `X ⟶ B`. It sends a morphism to the same map of marked simplicial sets. The claim is that `Φ`
is an isomorphism of categories: it is an equivalence and a bijection on objects.

`POp` is the category of ∞-preoperads as in Definition 2.1.4.2. It is the full subcategory of the
library category `MarkedSSetOver N(Fin∗)` on the objects whose marked edges have inert image. That
statement compares `POp` with the printed definition. Edges are maps `Δ[1] ⟶ X`, and `nerveEdge f`
is the edge of `N(Fin∗)` given by `f`. -/
def preoperadsSlice : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let inertArrow (e : (Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) : Prop :=
    ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e = nerveEdge f ∧ inert f
  let POp : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, inertArrow (e ≫ X.hom.hom)
  let B : MarkedSSet.{u} :=
    { obj := FinitePointed.nerve.{u}
      marked := {e | inertArrow e}
      const_mem := fun x ↦ ⟨x.obj 0, x.obj 0, 𝟙 _,
        (Equiv.eq_symm_apply _).2 (ComposableArrows.ext₁ rfl rfl
          ((x.map_id 0).trans (Category.comp_id _).symm)),
        fun i ↦ ⟨some i, rfl, fun _ h ↦ h⟩⟩ }
  let Φ : POp.FullSubcategory ⥤ Over B :=
    { obj := fun X ↦ Over.mk (⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩ : X.obj.left ⟶ B)
      map := fun g ↦ Over.homMk g.hom.left
        (MarkedSSet.hom_ext (congrArg (fun k ↦ k.hom) (Over.w g.hom))) }
  Φ.IsEquivalence ∧ Function.Bijective Φ.obj

end HASpec
