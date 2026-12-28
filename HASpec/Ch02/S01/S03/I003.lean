module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.FactorizationSystems
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.Data.List.FinRange

@[expose] public section

open CategoryTheory HigherAlgebra MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HigherToposTheory (IsCocartesianEdge fullSubcategory nerveEdge overMappingSpace
  overMappingSpaceVertexEquiv)
open scoped Simplicial


universe u v

namespace HASpec

/-- Higher Algebra, Example 2.1.3.3. Let `C` be a symmetric monoidal category. The nerve of `C` is
regarded as a symmetric monoidal ∞-category as in Example 2.1.2.21. The ∞-category `CAlg` of its
commutative algebra objects is equivalent to the nerve of the category of commutative monoid objects
of `C`. The equivalence `Φ` is compatible with the underlying objects, the units, the
multiplications and the underlying maps.

The symmetric monoidal ∞-category is the nerve of the category `C⊗` of Construction 2.1.1.7, for the
colored operad of Example 2.1.1.5, with its projection `π` to `Fin∗`. It is written out as follows.
* `T X l` is the tensor product of the `X i` for `i` in the list `l`, bracketed to the right and
  with a unit at the end.
* `c` consists of the canonical maps that permute the factors. It is fixed by its values on the four
  generators of permutations. The lists have no repetitions, because otherwise the braiding of an
  object with itself would have to be the identity. That `c` exists is the coherence theorem.
* `merge` and `gather` compare a tensor product over a concatenated list with an iterated one.
* An object is a finite sequence of objects of `C`. A morphism from `A` to `B` is a map `α` in
  `Fin∗` with a map from the tensor product of the `A i` for `i` in `α⁻¹{j}` to `B j`, for each `j`.
  The list `fiber α j` contains the elements of `α⁻¹{j}` in increasing order.
* `h` identifies the morphisms with these data. `h_id` and `h_comp` give the identities and the
  composition. They determine the category up to an isomorphism over `Fin∗` that fixes the objects.

`CAlg` is the ∞-category of Definition 2.1.3.1 for `O' = O = N(Fin∗)`, the full subcategory of the
sections of the projection on the ∞-operad maps. Its objects are the sections that carry inert edges
to inert edges. The commutative algebra objects of `C` are the objects of Mathlib's `CommMon C`.
They have a unit and a multiplication that is commutative, unital and associative.

The source identifies an algebra with its underlying object, its unit and its multiplication. The
last two clauses say this for `Φ`.
* The section `Φ(M)` sends a map `α` of `Fin∗` to the map of constant sequences given by `mul M` on
  the fibers of `α`. Here `mul M l` is the iterated multiplication of `M` over the list `l`. For
  `⟨0⟩ ⟶ ⟨1⟩` it is the unit of `M`. For the active map `⟨2⟩ ⟶ ⟨1⟩` it is the multiplication of
  `M`, up to the unit factor at the end of `T`.
* `Φ` followed by evaluation at `⟨1⟩` sends a map `f` of commutative monoid objects to the map of
  sequences of length one given by the underlying map of `f`.
Without the first of these clauses, `Φ` could for some `C` be composed with an autoequivalence that
changes the multiplications and keeps the underlying objects and maps.

The source only says that the two can be identified. An equivalence of ∞-categories is our reading.
The nerve of `C` and `N(Fin∗)` must lie in one universe, so `Fin∗` is taken in a universe that
contains the objects and the morphisms of `C`. -/
def commutativeAlgebrasNerve : Prop :=
  let inert {M N : FinitePointed.{max u v}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{max u v} (Fin N.arity),
      ∃! x : Option (ULift.{max u v} (Fin M.arity)), f.toFun x = some i
  let inertEdge {X : SSet.{max u v}} (p : X ⟶ FinitePointed.nerve.{max u v})
      (e : (Δ[1] : SSet.{max u v}) ⟶ X) : Prop :=
    (∃ (M N : FinitePointed.{max u v}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ inert f) ∧
      IsCocartesianEdge p e
  let isOperadMap {X Y : SSet.{max u v}} (p : X ⟶ FinitePointed.nerve.{max u v})
      (q : Y ⟶ FinitePointed.nerve.{max u v}) (F : X ⟶ Y) : Prop :=
    F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{max u v}) ⟶ X, inertEdge p e → inertEdge q (e ≫ F)
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
    let T {I : Type (max u v)} (X : I → C) (l : List I) : C := l.foldr (fun i t ↦ X i ⊗ t) (𝟙_ C)
    let merge {I : Type (max u v)} (X : I → C) (l l' : List I) : T X (l ++ l') ⟶ T X l ⊗ T X l' :=
      List.rec (motive := fun l ↦ T X (l ++ l') ⟶ T X l ⊗ T X l') (λ_ _).inv
        (fun i _ m ↦ X i ◁ m ≫ (α_ _ _ _).inv) l
    let gather {I J : Type (max u v)} (X : I → C) (Y : J → C) (l : J → List I)
        (φ : ∀ j, T X (l j) ⟶ Y j) (m : List J) : T X (m.flatMap l) ⟶ T Y m :=
      List.rec (motive := fun m ↦ T X (m.flatMap l) ⟶ T Y m) (𝟙 _)
        (fun j _ g ↦ merge X _ _ ≫ (φ j ⊗ₘ g)) m
    let fiber {S S' : FinitePointed.{max u v}} (α : S ⟶ S') (j : ULift.{max u v} (Fin S'.arity)) :
        List (ULift.{max u v} (Fin S.arity)) :=
      ((List.finRange S.arity).map ULift.up).filter fun i ↦ α.toFun (some i) = some j
    let Obj : Type (max u v) := Σ S : FinitePointed.{max u v}, ULift.{max u v} (Fin S.arity) → C
    let Hom (A B : Obj) : Type (max u v) := Σ α : A.1 ⟶ B.1, ∀ j, T A.2 (fiber α j) ⟶ B.2 j
    have mem_fiber {S S' : FinitePointed.{max u v}} (α : S ⟶ S') (j) (i) :
        i ∈ fiber α j ↔ α.toFun (some i) = some j := by
      simp [fiber, List.mem_map, List.mem_finRange]
    have nodup {S S' : FinitePointed.{max u v}} (α : S ⟶ S') (j) : (fiber α j).Nodup :=
      ((List.nodup_finRange _).map ULift.up_injective).filter _
    have perm_id (S : FinitePointed.{max u v}) (j) : (fiber (𝟙 S) j).Perm [j] :=
      (List.perm_ext_iff_of_nodup (nodup _ _) (List.nodup_singleton _)).2 fun i ↦ by
        rw [mem_fiber, List.mem_singleton]
        exact Option.some_inj
    have perm_comp {S S' S'' : FinitePointed.{max u v}} (α : S ⟶ S') (β : S' ⟶ S'') (k) :
        (fiber (α ≫ β) k).Perm ((fiber β k).flatMap (fiber α)) := by
      refine (List.perm_ext_iff_of_nodup (nodup _ _) (List.nodup_flatMap.2 ⟨fun _ _ ↦ nodup _ _,
        (nodup β k).imp fun hab i hi hj ↦ hab (Option.some_inj.1
          (((mem_fiber _ _ _).1 hi).symm.trans ((mem_fiber _ _ _).1 hj)))⟩)).2 fun i ↦ ?_
      simp only [List.mem_flatMap, mem_fiber]
      change β.toFun (α.toFun (some i)) = some k ↔ _
      constructor
      · intro hi
        cases hj : α.toFun (some i) with
        | none => rw [hj, β.map_point] at hi; cases hi
        | some j => exact ⟨j, hj ▸ hi, rfl⟩
      · rintro ⟨j, hj, hi⟩
        rw [hi, hj]
    ∃ c : ∀ {I : Type (max u v)} (X : I → C) {l l' : List I}, l.Nodup → l.Perm l' →
        (T X l ⟶ T X l'),
      (∀ {I : Type (max u v)} (X : I → C),
        (∀ (l : List I) (h : l.Nodup), c X h (.refl l) = 𝟙 _) ∧
        (∀ (l l' l'' : List I) (h : l.Nodup) (h' : l'.Nodup) (p : l.Perm l') (q : l'.Perm l''),
          c X h (p.trans q) = c X h p ≫ c X h' q) ∧
        (∀ (a : I) (l l' : List I) (h : (a :: l).Nodup) (p : l.Perm l'),
          c X h (p.cons a) = X a ◁ c X (List.nodup_cons.1 h).2 p) ∧
        ∀ (a b : I) (l : List I) (h : (b :: a :: l).Nodup), c X h (.swap a b l) =
          (α_ (X b) (X a) (T X l)).inv ≫ (β_ (X b) (X a)).hom ▷ T X l ≫ (α_ _ _ _).hom) ∧
      ∃ (_ : Category.{max u v} Obj) (h : ∀ A B : Obj, (A ⟶ B) ≃ Hom A B)
        (h_id : ∀ A, h A A (𝟙 A) =
          ⟨𝟙 A.1, fun j ↦ c A.2 (nodup _ _) (perm_id A.1 j) ≫ (ρ_ (A.2 j)).hom⟩)
        (h_comp : ∀ (A B D : Obj) (f : A ⟶ B) (g : B ⟶ D), h A D (f ≫ g) =
          ⟨(h A B f).1 ≫ (h B D g).1, fun k ↦ c A.2 (nodup _ _) (perm_comp _ _ k) ≫
            gather A.2 B.2 _ (h A B f).2 _ ≫ (h B D g).2 k⟩),
        let π : Obj ⥤ FinitePointed.{max u v} :=
          { obj A := A.1
            map f := (h _ _ f).1
            map_id A := congrArg Sigma.fst (h_id A)
            map_comp f g := congrArg Sigma.fst (h_comp _ _ _ f g) }
        let Sect : SSet.{max u v} :=
          overMappingSpace (Over.mk (𝟙 FinitePointed.nerve)) (Over.mk (nerveMap π))
        let CAlg : Sect.Subcomplex := fullSubcategory Sect fun F ↦
          isOperadMap (𝟙 _) (nerveMap π)
            (overMappingSpaceVertexEquiv _ _ (HomotopyCategory.objEquiv F)).left
        let ev : (CAlg : SSet.{max u v}) ⟶ nerve Obj :=
          CAlg.ι ≫ Limits.pullback.fst _ _ ≫
            lift (SSet.const (ComposableArrows.mk₀ (FinitePointed.obj 1))) (𝟙 _) ≫
              (ihom.ev FinitePointed.nerve).app _
        let sect (A : (CAlg : SSet.{max u v}) _⦋0⦌) : FinitePointed.nerve.{max u v} ⟶ nerve Obj :=
          (overMappingSpaceVertexEquiv _ _ A.1).left
        let mul (M : CommMon C) {I : Type (max u v)} (l : List I) : T (fun _ ↦ M.X) l ⟶ M.X :=
          List.rec (motive := fun l ↦ T (fun _ ↦ M.X) l ⟶ M.X) MonObj.one
            (fun _ _ m ↦ M.X ◁ m ≫ MonObj.mul) l
        ∃ Φ : nerve (CommMon C) ⟶ (CAlg : SSet.{max u v}), categoricalEquivalences Φ ∧
          (∀ (M : CommMon C) (S S' : FinitePointed.{max u v}) (α : S ⟶ S'),
            (sect (Φ.app (op ⦋0⦌) (ComposableArrows.mk₀ M))).app (op ⦋1⦌) (ComposableArrows.mk₁ α) =
              ComposableArrows.mk₁ ((h ⟨S, fun _ ↦ M.X⟩ ⟨S', fun _ ↦ M.X⟩).symm
                ⟨α, fun j ↦ mul M (fiber α j)⟩)) ∧
          ∀ (M M' : CommMon C) (f : M ⟶ M'),
            (Φ ≫ ev).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
              ComposableArrows.mk₁ ((h ⟨FinitePointed.obj 1, fun _ ↦ M.X⟩
                ⟨FinitePointed.obj 1, fun _ ↦ M'.X⟩).symm ⟨𝟙 _, fun j ↦
                  c (fun _ ↦ M.X) (nodup _ _) (perm_id _ j) ≫ (ρ_ _).hom ≫ f.hom.hom⟩)

end HASpec
