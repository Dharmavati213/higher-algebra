module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter3.MarkedSimplicialSets
public import HigherToposTheory.Chapter5.FactorizationSystems

@[expose] public section

open CategoryTheory HigherAlgebra Opposite SSet
open HigherToposTheory (MarkedSSet MarkedSSetOver nerveEdge)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Definition 2.1.4.2. The category of ∞-preoperads is written out as `Pre`.
* An object is a triple `(X, M, f)`. Here `X` is a simplicial set, `M` is a set of edges of `X` that
  contains all degenerate edges, and `f : X ⟶ N(Fin∗)` is a map of simplicial sets that sends every
  edge in `M` to an inert morphism.
* A morphism from `(X, M, f)` to `(Y, N, f')` is a map `g : X ⟶ Y` of simplicial sets that carries
  `M` into `N` and satisfies `g ≫ f' = f`. Identities and composites are those of simplicial sets.

The statement compares `Pre` with the library. `MarkedSSetOver S` is the library category of marked
simplicial sets with a map to `S`, and `POp` is the full subcategory of the objects over `N(Fin∗)`
whose marked edges have inert image. The functor `Φ` sends `(X, M, f)` to the marked simplicial set
`(X, M)` with the map `f`, and it sends `g` to `g`. The claim is that `Φ` is an isomorphism of
categories: it is an equivalence and a bijection on objects. The library records an edge of `X` as a
map `Δ[1] ⟶ X`, which corresponds to a 1-simplex by `SSet.yonedaEquiv`.

A morphism of finite pointed sets is inert if every ordinary element of the target has exactly one
preimage (Definition 2.1.1.8). The simplicial sets lie in one universe `u`. -/
def infinityPreoperads : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let Pre : Type (u + 1) :=
    {P : Σ X : SSet.{u}, Set (X _⦋1⦌) × (X ⟶ FinitePointed.nerve.{u}) //
      P.1.degenerate 1 ⊆ P.2.1 ∧
      ∀ e ∈ P.2.1, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
        P.2.2.app (op ⦋1⦌) e = ComposableArrows.mk₁ f ∧ inert f}
  let Mor (P Q : Pre) : Type u :=
    {g : P.1.1 ⟶ Q.1.1 // (∀ e ∈ P.1.2.1, g.app (op ⦋1⦌) e ∈ Q.1.2.1) ∧ g ≫ Q.1.2.2 = P.1.2.2}
  letI : Category.{u} Pre :=
    { Hom := Mor
      id := fun P ↦ ⟨𝟙 P.1.1, fun _ h ↦ h, Category.id_comp _⟩
      comp := fun g h ↦ ⟨g.1 ≫ h.1, fun e he ↦ h.2.1 _ (g.2.1 e he),
        by rw [Category.assoc, h.2.2, g.2.2]⟩ }
  let POp : ObjectProperty (MarkedSSetOver FinitePointed.nerve.{u}) := fun X ↦
    ∀ e ∈ X.left.marked, ∃ (M N : FinitePointed.{u}) (f : M ⟶ N),
      e ≫ X.hom.hom = nerveEdge f ∧ inert f
  let marked (P : Pre) : MarkedSSet.{u} :=
    { obj := P.1.1
      marked := {e | SSet.yonedaEquiv e ∈ P.1.2.1}
      const_mem := fun x ↦ P.2.1 ⟨0, by lia, SimplexCategory.const _ _ 0, x, rfl⟩ }
  let Φ : Pre ⥤ POp.FullSubcategory :=
    { obj := fun P ↦ ⟨MarkedSSetOver.mk (marked P) P.1.2.2, fun _ he ↦ by
        obtain ⟨M, N, f, h, hf⟩ := P.2.2 _ he
        exact ⟨M, N, f, (Equiv.eq_symm_apply _).2 ((SSet.yonedaEquiv_comp _ _).trans h), hf⟩⟩
      map := fun {P Q} g ↦ ObjectProperty.homMk (Over.homMk
        (⟨g.1, fun he ↦
          (congrArg (· ∈ Q.1.2.1) (SSet.yonedaEquiv_comp _ _)).mpr (g.2.1 _ he)⟩ :
            marked P ⟶ marked Q) (MarkedSSet.hom_ext g.2.2)) }
  Φ.IsEquivalence ∧ Function.Bijective Φ.obj

end HASpec
