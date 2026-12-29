module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.2.4.2 (p. 67). Let `C` be a stable quasicategory and let `X` be a
simplicial object of `C`. The filtered object `D` that belongs to `X` under the equivalence of
1.2.4.1 has as `D k` the colimit of the `k`-skeleton of `X`, and the colimit of `D` is the geometric
realization of `X`.

**The equivalence.** `Associated X F` is the description of the equivalence in the proof of 1.2.4.1.
The functor `F` is defined on the pairs `(n, [m])` with `-1 ≤ m ≤ n`. On the pairs with `0 ≤ m` it
is the composite of the projection to `[m]` with `X`, and it is a left Kan extension of this part.
Then `D n` is `F (n, [-1])`. The first clause says that `F` exists. All other clauses hold for every
such `F`.

**Skeleta.** Colimits are written with augmented simplicial objects. The opposite of the augmented
simplex category is the cone on the opposite of the simplex category, and the empty ordinal is the
cone point. `IsColimitOf V X` says that `V` is a colimit cone on `X`, that is, a left Kan extension
of `X`. The `k`-skeleton of `X` is a left Kan extension `Y` of the restriction of `X` to the
ordinals `[m]` with `m ≤ k`. The clauses are as follows.
1. The row `F (k, -)` is a colimit cone on the restriction of `X` to the `[m]` with `m ≤ k`.
2. The `k`-skeleton exists. For each choice `Y` of it there is a colimit cone `V` on `Y` which
   extends the row `F (k, -)`. In particular its cone point is `D k`.
3. The map `D k ⟶ D (k + 1)` is the one given by the map of skeleta. Take colimit cones `V` and `V'`
   as in 2 on the skeleta for `k` and `k + 1`. There is a map from `V` to `V'` which is constant on
   the `[m]` with `m ≤ k`, and each such map has the component `D k ⟶ D (k + 1)` at the cone point.

**The colimit of `D`.** The set of stages gets a last element `∞`. A diagram `E` on the pairs
`(n, [m])` with `n ≤ ∞` and `-1 ≤ m ≤ n` compares a cone `V` on `X` with a cone `d` on `D`, if it
extends `F`, is given by `X` at the pairs with `0 ≤ m`, is `V` at the stage `∞`, and is `d` at the
pairs with `m = -1`. So `V` and `d` have the same cone point, with compatible maps. The clauses say
that every cone on `X` has such a cone on `D` and conversely, and that one is a colimit cone if and
only if the other is. The category `C` need not have infinite colimits. The last clause says that
`X` has a geometric realization if and only if `D` has a colimit.

`Stable` lists the three conditions of 1.1.1.9. `N J` is the nerve of a small category `J`, moved to
the universe `u` by `AsSmall`. `along G` is the map of nerves given by a functor `G`, `ob F a` is
the value of a diagram at `a`, and `ho F` is the functor to the homotopy category which `F` defines.
-/
@[expose] public def HASpec.doldKanSkeleta : Prop :=
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C,
      (∃ σ, IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (IsPullbackSquare σ ↔ IsPushoutSquare σ)
  -- diagrams on the nerve of a small category, and the diagrams in the homotopy category
  let N (J : Type) [SmallCategory J] : SSet.{u} := nerve (AsSmall.{u} J)
  let along {J K : Type} [SmallCategory J] [SmallCategory K] (G : J ⥤ K) : N J ⟶ N K :=
    nerveMap (AsSmall.down ⋙ G ⋙ AsSmall.up)
  let ob {J : Type} [SmallCategory J] {C : SSet.{u}} (F : N J ⟶ C) (a : J) : C _⦋0⦌ :=
    F.app _ (nerveEquiv.symm (AsSmall.up.obj a))
  let ho {J : Type} [SmallCategory J] {C : SSet.{u}} (F : N J ⟶ C) : J ⥤ C.HomotopyCategory :=
    { obj a := mk (ob F a)
      map a := homMk ((nerve.edgeMk (AsSmall.up.map a)).map F)
      map_id a := (congrArg (fun e ↦ homMk (SSet.Edge.map e F)) (nerve.edgeMk_id _)).trans
        ((congrArg homMk (SSet.Edge.map_id _ F)).trans (SSet.HomotopyCategory.homMk_id _))
      map_comp a b := (SSet.HomotopyCategory.homMk_comp_homMk
        ((nerve.nonempty_compStruct_iff _ _ _).2
          (Functor.map_comp AsSmall.up a b).symm |>.some.map F)).symm }
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C →
    let LeftKan {J : Type} [SmallCategory J] (P : ObjectProperty J) (F : N J ⟶ C) : Prop :=
      IsPointwiseLeftKan
        (fun x : (N J).HomotopyCategory ↦
          P (AsSmall.down.obj ((SSet.HomotopyCategory.objEquiv x).obj 0))) F
    -- transformations which are constant along a functor, and their components
    let ConstantOn {J K : Type} [SmallCategory J] [SmallCategory K] {F F' : N J ⟶ C}
        (α : SSet.Homotopy F F') (G : K ⥤ J) : Prop :=
      along G ▷ Δ[1] ≫ α.h = CartesianMonoidalCategory.fst _ _ ≫ along G ≫ F
    let Component {J : Type} [SmallCategory J] {F F' : N J ⟶ C} (α : SSet.Homotopy F F') (a : J)
        {x y : C _⦋0⦌} (f : mk x ⟶ mk y) : Prop :=
      ∃ e : SSet.Edge x y, homMk e = f ∧ e.edge =
        α.h.app (op ⦋1⦌) ((N J).σ 0 (nerveEquiv.symm (AsSmall.up.obj a)), SSet.yonedaEquiv (𝟙 Δ[1]))
    -- augmented simplicial objects, and the ordinals `[m]` with `m ≤ k`
    let Δop : Type := SimplexCategoryᵒᵖ
    let Aug : Type := AugmentedSimplexCategoryᵒᵖ
    let empty : Aug := op WithInitial.star
    let incl : Δop ⥤ Aug := AugmentedSimplexCategory.inclusion.op
    let upTo (k : ℕ) : ObjectProperty Δop := fun a ↦ a.unop.len ≤ k
    let augUpTo (k : ℕ) : ObjectProperty Aug := fun a ↦ augmentedSimplexDegree a.unop ≤ k
    let IsColimitOf (V : N Aug ⟶ C) (X : N Δop ⟶ C) : Prop :=
      along incl ≫ V = X ∧ LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.unop) V
    let IsSkeleton (k : ℕ) (X Y : N Δop ⟶ C) : Prop :=
      along (upTo k).ι ≫ Y = along (upTo k).ι ≫ X ∧ LeftKan (upTo k) Y
    -- the filtered objects of 1.2.4.1
    let Pos : ObjectProperty (ℕ × Δop) := fun a ↦ a.2.unop.len ≤ a.1
    let Plus : ObjectProperty (ℕ × Aug) := fun a ↦ augmentedSimplexDegree a.2.unop ≤ a.1
    let j : Pos.FullSubcategory ⥤ Plus.FullSubcategory :=
      Plus.lift (Pos.ι ⋙ (𝟭 ℕ).prod incl) fun a ↦ Int.ofNat_le.2 a.property
    let i : ℕ ⥤ Plus.FullSubcategory :=
      Plus.lift (Functor.prod' (𝟭 ℕ) ((Functor.const ℕ).obj empty)) fun n ↦ (by lia : (-1 : ℤ) ≤ n)
    let row (k : ℕ) : (augUpTo k).FullSubcategory ⥤ Plus.FullSubcategory :=
      Plus.lift (Functor.prod' ((Functor.const _).obj k) (augUpTo k).ι) fun a ↦ a.property
    let Associated (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C) : Prop :=
      along j ≫ F = along (Pos.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
        LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.obj.2.unop) F
    -- the same index with a last stage `∞`
    let PosTop : ObjectProperty (WithTop ℕ × Δop) := fun a ↦ ∀ n : ℕ, a.1 = n → a.2.unop.len ≤ n
    let PlusTop : ObjectProperty (WithTop ℕ × Aug) := fun a ↦
      ∀ n : ℕ, a.1 = n → augmentedSimplexDegree a.2.unop ≤ n
    let coe : ℕ ⥤ WithTop ℕ := Monotone.functor (f := WithTop.some) WithTop.coe_mono
    let finite : Plus.FullSubcategory ⥤ PlusTop.FullSubcategory :=
      PlusTop.lift (Plus.ι ⋙ coe.prod (𝟭 Aug)) fun a n h ↦
        a.property.trans_eq (congrArg Nat.cast (WithTop.coe_injective h))
    let jTop : PosTop.FullSubcategory ⥤ PlusTop.FullSubcategory :=
      PlusTop.lift (PosTop.ι ⋙ (𝟭 (WithTop ℕ)).prod incl) fun a n h ↦
        Int.ofNat_le.2 (a.property n h)
    let iTop : WithTop ℕ ⥤ PlusTop.FullSubcategory :=
      PlusTop.lift (Functor.prod' (𝟭 _) ((Functor.const _).obj empty)) fun _ n _ ↦
        (by lia : (-1 : ℤ) ≤ n)
    let last : Aug ⥤ PlusTop.FullSubcategory :=
      PlusTop.lift (Functor.prod' ((Functor.const _).obj ⊤) (𝟭 Aug)) fun _ _ h ↦
        (WithTop.top_ne_coe h).elim
    let IsSequentialColimit (d : N (WithTop ℕ) ⟶ C) (D : N ℕ ⟶ C) : Prop :=
      along coe ≫ d = D ∧ LeftKan (· ≠ ⊤) d
    ∀ X : N Δop ⟶ C, (∃ F, Associated X F) ∧ ∀ F, Associated X F →
      let D : N ℕ ⟶ C := along i ≫ F
      let step (k : ℕ) : mk (ob D k) ⟶ mk (ob D (k + 1)) := (ho D).map (homOfLE k.le_succ)
      -- `D k` is the colimit of the `k`-skeleton
      (∀ k, LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.obj.unop) (along (row k) ≫ F)) ∧
      (∀ k, ∃ Y, IsSkeleton k X Y) ∧
      (∀ k Y, IsSkeleton k X Y →
        ∃ V, IsColimitOf V Y ∧ along (augUpTo k).ι ≫ V = along (row k) ≫ F) ∧
      (∀ k Y Y' V V', IsSkeleton k X Y → IsSkeleton (k + 1) X Y' → IsColimitOf V Y →
        IsColimitOf V' Y' → along (augUpTo k).ι ≫ V = along (row k) ≫ F →
          along (augUpTo (k + 1)).ι ≫ V' = along (row (k + 1)) ≫ F →
          (∃ α : SSet.Homotopy V V', ConstantOn α ((upTo k).ι ⋙ incl)) ∧
          ∀ α : SSet.Homotopy V V', ConstantOn α ((upTo k).ι ⋙ incl) →
            Component α empty (step k)) ∧
      -- the colimit of `D` is the geometric realization
      let Compatible (V : N Aug ⟶ C) (d : N (WithTop ℕ) ⟶ C) : Prop :=
        ∃ E : N PlusTop.FullSubcategory ⟶ C, along finite ≫ E = F ∧
          along jTop ≫ E = along (PosTop.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
          along last ≫ E = V ∧ along iTop ≫ E = d
      (∀ V, along incl ≫ V = X → ∃ d, Compatible V d) ∧
      (∀ d, along coe ≫ d = D → ∃ V, Compatible V d) ∧
      (∀ V d, Compatible V d → (IsColimitOf V X ↔ IsSequentialColimit d D)) ∧
      ((∃ V, IsColimitOf V X) ↔ ∃ d, IsSequentialColimit d D)
