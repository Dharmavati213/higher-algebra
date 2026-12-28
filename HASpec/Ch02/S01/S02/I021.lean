module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped Simplicial

universe u v

namespace HASpec

/-- Higher Algebra, Example 2.1.2.21. Let `C` be a symmetric monoidal category, regarded as a
colored operad. The nerve of its category of operators is a symmetric monoidal ∞-category over
`N(Fin∗)`. Its underlying ∞-category, the fiber over `⟨1⟩`, is the nerve of `C`.

The category of operators is Construction 2.1.1.7 for the colored operad of Example 2.1.1.5. An
object of `Obj` is a finite sequence of objects of `C`. A morphism from `X` to `Y` is a map `α` of
finite pointed sets with, for each ordinary element `j` of the target, a morphism in `C` from the
tensor product of the `Xᵢ` with `α(i) = j` to `Y_j`.

This tensor product is indexed by a set without an order. `order α j l` says that the list `l` is an
order of the set, and `tens` is the tensor product along a list, bracketed to the right. A morphism
out of the unordered product is a family of morphisms, one for each order, that is compatible with
the symmetry when two neighbours are exchanged (`swap`). The third condition on the category says
that such a family is determined by its member for one order, and that this member is arbitrary. So
the operations are the morphisms out of the tensor product, as printed.

`h` identifies the morphisms of the category with these data. The identities are given by the right
unitors `X ⊗ 𝟙 ⟶ X`. For a composite, `l j` is an order of the fiber of `α` over `j`, and `m` is an
order of the fiber of the second map over `k`. The lists `l j` are put together in the order `m`,
and `join` is the resulting map of tensor products. The equation `hX` always holds, and so does
`hc`. These conditions determine the category up to a unique isomorphism that is compatible with
`h`.

A symmetric monoidal ∞-category is meant in the sense of Definition 2.0.0.7. This is a coCartesian
fibration with condition (∗), which is `starForAll`. By Example 2.1.2.18 it is the same as a
coCartesian fibration of ∞-operads over `N(Fin∗)`. That the nerve is an ∞-operad is Example
2.1.1.21. The isomorphism `e` sends an object `X` to the sequence with the one term `X`, and a
morphism `f` to the operation given by `f`.

The objects and the morphisms of `C` may lie in different universes. The index sets are taken in the
universe of the nerve. -/
def symmetricMonoidalNerve : Prop :=
  let ρ (N : FinitePointed.{max u v}) (i : ULift.{max u v} (Fin N.arity)) :
      N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
  -- The tensor product along a list, and the exchange of two neighbours `x` and `y`.
  let tens (L : List C) : C := L.foldr (· ⊗ ·) (𝟙_ C)
  let swap {I : Type (max u v)} (X : I → C) (p : List I) (x y : I) (r : List I) :
      tens ((p ++ x :: y :: r).map X) ⟶ tens ((p ++ y :: x :: r).map X) :=
    List.rec ((α_ _ _ _).inv ≫ (β_ (X x) (X y)).hom ▷ _ ≫ (α_ _ _ _).hom) (fun i _ f ↦ X i ◁ f) p
  -- The tensor product of the maps `φ j` for `j` in `m`, after the brackets are moved.
  let split (L R : List C) : tens (L ++ R) ⟶ tens L ⊗ tens R :=
    List.rec (λ_ _).inv (fun X _ f ↦ X ◁ f ≫ (α_ _ _ _).inv) L
  let join {J : Type (max u v)} (L : J → List C) (Y : J → C) (φ : ∀ j, tens (L j) ⟶ Y j)
      (m : List J) : tens (m.flatMap L) ⟶ tens (m.map Y) :=
    List.rec (𝟙 _) (fun j _ f ↦ split _ _ ≫ (φ j ⊗ₘ f)) m
  -- The list `l` is an order of the set `α⁻¹{j}`.
  let order {S T : FinitePointed.{max u v}} (α : S ⟶ T) (j : ULift.{max u v} (Fin T.arity))
      (l : List (ULift.{max u v} (Fin S.arity))) : Prop :=
    l.Nodup ∧ ∀ i, i ∈ l ↔ α.toFun (some i) = some j
  let Obj : Type (max u v) := Σ S : FinitePointed.{max u v}, ULift.{max u v} (Fin S.arity) → C
  let Hom (A B : Obj) : Type (max u v) :=
    {f : Σ α : A.1 ⟶ B.1, ∀ j l, order α j l → (tens (l.map A.2) ⟶ B.2 j) //
      ∀ j p x y r h h', f.2 j (p ++ x :: y :: r) h = swap A.2 p x y r ≫ f.2 j (p ++ y :: x :: r) h'}
  ∃ (_ : Category.{max u v} Obj) (h : ∀ A B : Obj, (A ⟶ B) ≃ Hom A B)
    (h_id : ∀ A, (h A A (𝟙 A)).1.1 = 𝟙 A.1)
    (h_comp : ∀ (A B D : Obj) (f : A ⟶ B) (g : B ⟶ D),
      (h A D (f ≫ g)).1.1 = (h A B f).1.1 ≫ (h B D g).1.1),
    (∀ A j hj, (h A A (𝟙 A)).1.2 j [j] hj = (ρ_ (A.2 j)).hom) ∧
    (∀ (A B D : Obj) (f : A ⟶ B) (g : B ⟶ D) k m hm l
      (hl : ∀ j, order (h A B f).1.1 j (l j)) (hc : order (h A D (f ≫ g)).1.1 k (m.flatMap l))
      (hX : (m.flatMap l).map A.2 = m.flatMap fun j ↦ (l j).map A.2),
        (h A D (f ≫ g)).1.2 k (m.flatMap l) hc = eqToHom (congrArg tens hX) ≫
          join _ B.2 (fun j ↦ (h A B f).1.2 j (l j) (hl j)) m ≫ (h B D g).1.2 k m hm) ∧
    (∀ (A B : Obj) (α : A.1 ⟶ B.1) (l : ∀ j, List _) (hl : ∀ j, order α j (l j))
      (φ : ∀ j, tens ((l j).map A.2) ⟶ B.2 j),
        ∃! f : A ⟶ B, (h A B f).1.1 = α ∧ ∀ j hj, (h A B f).1.2 j (l j) hj = φ j) ∧
    let π : Obj ⥤ FinitePointed.{max u v} :=
      { obj A := A.1
        map f := (h _ _ f).1.1
        map_id := h_id
        map_comp f g := h_comp _ _ _ f g }
    let p : nerve Obj ⟶ FinitePointed.nerve.{max u v} := nerveMap π
    let fiber (M : FinitePointed.{max u v}) : SSet.{max u v} :=
      pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{max u v}) ⟶ _)
    let induced {M N : FinitePointed.{max u v}} (f : M ⟶ N) (F : fiber M ⟶ fiber N) : Prop :=
      ∃ H : fiber M ⊗ Δ[1] ⟶ nerve Obj,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧
        H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ c : (fiber M) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
    let starForAll : Prop := ∀ (N : FinitePointed.{max u v})
      (F : ULift.{max u v} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1))),
        (∀ i, induced (ρ N i) (F i)) → categoricalEquivalences (Pi.lift F)
    (IsCocartesianFibration p ∧ starForAll) ∧
    let single (X : C) : Obj := ⟨FinitePointed.obj 1, fun _ ↦ X⟩
    ∃ e : nerve C ≅ fiber (FinitePointed.obj 1), ∀ (X Y : C) (f : X ⟶ Y),
      ∃ g : single X ⟶ single Y, (∀ hj, (h _ _ g).1.2 ⟨0⟩ [⟨0⟩] hj = (ρ_ X).hom ≫ f) ∧
        (e.hom ≫ pullback.fst _ _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ g

end HASpec
