module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.AlgebraicTopology.MooreComplex
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Remark 1.2.4.4 (pp. 67–68), with the paragraph after it. Let `C` be a stable
quasicategory with a t-structure whose heart is equivalent, by `e`, to the nerve of an abelian
category `A`. Let `X` be a simplicial object of `C`. The filtered object of `X` has a spectral
sequence, its first page is given by normalized chain complexes, and it converges to the homotopy
objects of the geometric realization of `X`.

**The filtered object.** `Filtered X F` is the relation of 1.2.4.1 and 1.2.4.2. The diagram `F` is
defined on the pairs `(n, [m])` with `-1 ≤ m ≤ n`, it is given by `X` at the pairs with `0 ≤ m`, and
it is a left Kan extension of this part. The printed object `D(n)` is `F (n, [-1])`, and `i` is the
inclusion of these pairs. A filtered object in the sense of 1.2.2.9 is indexed by all integers.
`ExtendedByZero F D` says that `D` is the printed sequence in degrees `n ≥ 0` and is zero in degrees
`n < 0`. `Extension D Y` is the relation of 1.2.2.9. It says that `Y` is a complex for the ordered
set `{-∞} ∪ ℤ` with first row `D`. The first three clauses say that `F`, `D` and `Y` exist.
`Data X F Y` collects the three relations.

**The spectral sequence.** `Associated (restrict ≫ Y) S u` says, as in 1.2.2.9, that `S` is the
spectral sequence of `D`. The isomorphisms `u` identify its objects with the images `E` of 1.2.2.6.
Such an `S` exists, and `E 1 p q` is zero for `p < 0`.

**The first page.** `normalized X q` is the normalized chain complex of the simplicial object
`π q X` of `A`, in the sense of 1.2.3.9. An `Identification q Θ` consists of isomorphisms `Θ p` from
`E 1 p q` to its term in degree `p`, for all `p ≥ 0` and all data `(X, F, Y)`, with the following
properties.
* For `p = 0` it is induced by `X 0 ⟶ D(0)` and by the map from `D(0)` to the cofiber of
  `D(-1) ⟶ D(0)`. Both are isomorphisms.
* The isomorphisms `Θ p` commute with the differentials `d 1` and those of the normalized complex.
  So they form an isomorphism of chain complexes, and no sign is left over.
* They are natural in the data. A `Morphism` from `(X, F, Y)` to `(X', F', Y')` is given by a map
  `α` of diagrams from `F` to `F'` and a map `β` from `Y` to `Y'` which agree on the printed
  filtered objects. The map `τ` from `ho X` to `ho X'` and the maps `σ p` of cofibers are its
  components.

The clause says that for every `q` there is exactly one `Θ` with these properties. So the statement
determines the isomorphism. It is not possible to change `Θ` by signs or by other automorphisms.
Naturality is needed for this. For one fixed `X` the first two properties do not determine `Θ` in
general. The source obtains the isomorphism from 1.2.2.8 and 1.2.4.3. The isomorphisms of 1.2.4.3
commute with the differentials only after a change by the signs `(-1)^(p (p + 1) / 2)`, as explained
there. This sign is `1` for `p = 0`. After this change, and after applying `π q` and the shift
isomorphisms, they have the three properties, so they give `Θ`.

**Convergence.** The source assumes that `C` has small colimits and that the t-structure is
compatible with filtered colimits. Only the part of this for sequential colimits is needed, and it
is all that is assumed here. `Admits` and `Compatible` are the conditions of 1.2.2.12. They follow
from the assumptions of the source.
* `X` has a geometric realization. It is a colimit cone `V` on `X`, so `V` is a diagram on augmented
  simplicial degrees and its value at `empty` is the cone point `|X|`.
* `Realizes X F V d` is the comparison of 1.2.4.2 between a cone `V` on `X` and a cone `d` on the
  sequence of the `D(n)`, with the same cone point and compatible maps. For every `V` there is such
  a `d`, and every such `d` is a colimit cone. This is the equivalence of `|X|` with the colimit of
  the `D(n)`.
* The maps `leg n` from `D(n)` to `|X|` are those of `d`. There is no choice for `n < 0`, because
  then `D(n)` is zero.
* The last three clauses are the conclusion of 1.2.2.14 for these maps. The filtration `Fil m n` of
  `π n |X|` is given by the images of the `π n D(m)`. The differentials out of `(p, q)` vanish on
  later pages, the filtration is exhaustive and zero for small `m`, and there is exactly one
  isomorphism `Φ` from the limit page to the graded pieces which is compatible with the maps from
  `π (p + q) D(p)`.

`N J` is the nerve of a small category `J`, moved to the right universe by `AsSmall`. `along G` is
the map of nerves given by a functor `G`, `val F a` is the value of a diagram, and `ho F` is the
functor to the homotopy category `hC` which `F` defines. `Value F r f` says that `f` is the class of
the value of `F` at the morphism `r`. The notions `Stable`, `IsTStructure`, `Pi₀`, `Boundary`,
`connecting`, `transition`, `E`, `Differential` and `Canonical`, and the choices `s`, `ι`, `π₀` and
`e`, are those of 1.2.2.6, 1.2.2.7 and 1.2.2.9. -/
@[expose] public def HASpec.simplicialObjectSpectralSequence : Prop :=
  let vertex {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{max w v}} (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{max w v}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{max w v}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{max w v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧ P (mk (s 0)) ∧ mk (s n) = X
  let IsTStructure {C : SSet.{max w v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (mk (vertex σ 0 0)) ∧ shift Q (-1) (mk (vertex σ 1 1))
  let Squares (C : SSet.{max w v}) : SSet.{max w v} :=
    (ihom ((Δ[1] : SSet.{max w v}) ⊗ Δ[1])).obj C
  let square {C : SSet.{max w v}} (S : (Squares C) _⦋0⦌) : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C :=
    (SSet.functionSpaceVertexEquiv _ C).symm S
  let SuspensionSection {C : SSet.{max w v}} (s : C ⟶ Squares C) : Prop :=
    s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsZero C (vertex (square (s.app _ x)) 1 0) ∧
        CofiberSequence (square (s.app _ x))
  let Represents {C : SSet.{max w v}} {A B : C _⦋0⦌} (a : (Δ[1] : SSet.{max w v}) ⟶ C)
      (f : mk A ⟶ mk B) : Prop :=
    ∃ e : SSet.Edge A B, SSet.yonedaEquiv.symm e.edge = a ∧ homMk e = f
  let Classifies {C : SSet.{max w v}} (X : C _⦋0⦌) {S B : C _⦋0⦌}
      (σ τ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C) (θ : mk S ⟶ mk B) : Prop :=
    ∃ N : ((Δ[1] : SSet.{max w v}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
      lift (SSet.const (squareShapeVertex 0 0)) (𝟙 _) ≫ N = SSet.const X ∧
        Represents (lift (SSet.const (squareShapeVertex 1 1)) (𝟙 _) ≫ N) θ
  let Pairs (I : Type (max w v)) [LinearOrder I] : Type (max w v) := {p : I × I // p.1 ≤ p.2}
  let corners {I : Type (max w v)} [LinearOrder I] {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
      SquarePoset.{max w v} →o Pairs I :=
    { toFun p := ⟨(if p.down.2 = 0 then i else j, if p.down.1 = 0 then j else k), by
        dsimp only; split_ifs <;> order⟩
      monotone' := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
        dsimp only at ha hb
        refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega) }
  let gapSquare {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}}
      (X : nerve (Pairs I) ⟶ C) {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
      (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C :=
    squareIsoNerve.hom ≫ nerveMap (corners hij hjk).monotone.functor ≫ X
  let ob {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}} (X : nerve (Pairs I) ⟶ C)
      (a : Pairs I) : C _⦋0⦌ :=
    X.app _ (nerveEquiv.symm a)
  let map {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}} (X : nerve (Pairs I) ⟶ C)
      {a b : Pairs I} (h : a ≤ b) : mk (ob X a) ⟶ mk (ob X b) :=
    homMk ((nerve.edgeMk (homOfLE h)).map X)
  let Complex {I : Type (max w v)} [LinearOrder I] {C : SSet.{max w v}}
      (X : nerve (Pairs I) ⟶ C) : Prop :=
    (∀ i : I, IsZero C (ob X ⟨(i, i), le_rfl⟩)) ∧
      ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (gapSquare X hij hjk)
  let Z : Type (max w v) := ULift.{max w v} ℤ
  let pair (i j : ℤ) (h : i ≤ j) : Pairs Z := ⟨(⟨i⟩, ⟨j⟩), h⟩
  let fromBot (n : ℤ) : Pairs (WithBot Z) := ⟨(⊥, ((⟨n⟩ : Z) : WithBot Z)), bot_le⟩
  let column : nerve Z ⟶ nerve (Pairs (WithBot Z)) :=
    nerveMap (Monotone.functor (f := fun n : Z ↦ fromBot n.down) fun _ _ h ↦
      ⟨le_rfl, WithBot.coe_le_coe.2 h⟩)
  let finite (a : Pairs Z) : Pairs (WithBot Z) := ⟨(a.1.1, a.1.2), WithBot.coe_le_coe.2 a.2⟩
  let restrict : nerve (Pairs Z) ⟶ nerve (Pairs (WithBot Z)) :=
    nerveMap (Monotone.functor (f := finite) fun _ _ h ↦
      ⟨WithBot.coe_le_coe.2 h.1, WithBot.coe_le_coe.2 h.2⟩)
  let Extension {C : SSet.{max w v}} (X : nerve Z ⟶ C) (Y : nerve (Pairs (WithBot Z)) ⟶ C) :
      Prop :=
    Complex Y ∧ column ≫ Y = X
  -- diagrams on the nerve of a small category, and the diagrams in the homotopy category
  let N (J : Type) [SmallCategory J] : SSet.{max w v} := nerve (AsSmall.{max w v} J)
  let along {J K : Type} [SmallCategory J] [SmallCategory K] (G : J ⥤ K) : N J ⟶ N K :=
    nerveMap (AsSmall.down ⋙ G ⋙ AsSmall.up)
  let val {J : Type} [SmallCategory J] {C : SSet.{max w v}} (F : N J ⟶ C) (a : J) : C _⦋0⦌ :=
    F.app _ (nerveEquiv.symm (AsSmall.up.obj a))
  let ho {J : Type} [SmallCategory J] {C : SSet.{max w v}} (F : N J ⟶ C) :
      J ⥤ C.HomotopyCategory :=
    { obj a := mk (val F a)
      map a := homMk ((nerve.edgeMk (AsSmall.up.map a)).map F)
      map_id a := (congrArg (fun e ↦ homMk (SSet.Edge.map e F)) (nerve.edgeMk_id _)).trans
        ((congrArg homMk (SSet.Edge.map_id _ F)).trans (SSet.HomotopyCategory.homMk_id _))
      map_comp a b := (SSet.HomotopyCategory.homMk_comp_homMk
        ((nerve.nonempty_compStruct_iff _ _ _).2
          (Functor.map_comp AsSmall.up a b).symm |>.some.map F)).symm }
  let Value {J : Type} [SmallCategory J] {C : SSet.{max w v}} (F : N J ⟶ C) {a b : J} (r : a ⟶ b)
      {x y : C _⦋0⦌} (f : mk x ⟶ mk y) : Prop :=
    Represents (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map r)).edge ≫ F) f
  let LeftKan {J : Type} [SmallCategory J] {C : SSet.{max w v}} (P : ObjectProperty J)
      (F : N J ⟶ C) : Prop :=
    IsPointwiseLeftKan
      (fun x : (N J).HomotopyCategory ↦
        P (AsSmall.down.obj ((SSet.HomotopyCategory.objEquiv x).obj 0))) F
  -- simplicial objects, their colimit cones and their filtered objects, as in 1.2.4.1 and 1.2.4.2
  let Δop : Type := SimplexCategoryᵒᵖ
  let Aug : Type := AugmentedSimplexCategoryᵒᵖ
  let empty : Aug := op WithInitial.star
  let incl : Δop ⥤ Aug := AugmentedSimplexCategory.inclusion.op
  let IsColimitOf {C : SSet.{max w v}} (V : N Aug ⟶ C) (X : N Δop ⟶ C) : Prop :=
    along incl ≫ V = X ∧ LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.unop) V
  let Pos : ObjectProperty (ℕ × Δop) := fun a ↦ a.2.unop.len ≤ a.1
  let Plus : ObjectProperty (ℕ × Aug) := fun a ↦ augmentedSimplexDegree a.2.unop ≤ a.1
  let j : Pos.FullSubcategory ⥤ Plus.FullSubcategory :=
    Plus.lift (Pos.ι ⋙ (𝟭 ℕ).prod incl) fun a ↦ Int.ofNat_le.2 a.property
  let i : ℕ ⥤ Plus.FullSubcategory :=
    Plus.lift (Functor.prod' (𝟭 ℕ) ((Functor.const ℕ).obj empty)) fun n ↦ (by lia : (-1 : ℤ) ≤ n)
  let Filtered {C : SSet.{max w v}} (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C) : Prop :=
    along j ≫ F = along (Pos.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
      LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.obj.2.unop) F
  let toZ : N ℕ ⟶ nerve Z :=
    nerveMap (AsSmall.down ⋙ Monotone.functor (f := fun n : ℕ ↦ (⟨n⟩ : Z)) fun _ _ h ↦
      Int.ofNat_le.2 h)
  let ExtendedByZero {C : SSet.{max w v}} (F : N Plus.FullSubcategory ⟶ C) (D : nerve Z ⟶ C) :
      Prop :=
    toZ ≫ D = along i ≫ F ∧
      ∀ n < 0, IsZero C (D.app (op ⦋0⦌) (nerveEquiv.symm (⟨n⟩ : Z)))
  -- the comparison of a cone on `X` with a cone on the filtered object, as in 1.2.4.2
  let PosTop : ObjectProperty (WithTop ℕ × Δop) := fun a ↦ ∀ n : ℕ, a.1 = n → a.2.unop.len ≤ n
  let PlusTop : ObjectProperty (WithTop ℕ × Aug) := fun a ↦
    ∀ n : ℕ, a.1 = n → augmentedSimplexDegree a.2.unop ≤ n
  let coe : ℕ ⥤ WithTop ℕ := Monotone.functor (f := WithTop.some) WithTop.coe_mono
  let finiteStages : Plus.FullSubcategory ⥤ PlusTop.FullSubcategory :=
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
  let Realizes {C : SSet.{max w v}} (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C)
      (V : N Aug ⟶ C) (d : N (WithTop ℕ) ⟶ C) : Prop :=
    ∃ G : N PlusTop.FullSubcategory ⟶ C, along finiteStages ≫ G = F ∧
      along jTop ≫ G = along (PosTop.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
      along last ≫ G = V ∧ along iTop ≫ G = d
  let IsSequentialColimit {C : SSet.{max w v}} (d : N (WithTop ℕ) ⟶ C) (D : N ℕ ⟶ C) : Prop :=
    along coe ≫ d = D ∧ LeftKan (· ≠ ⊤) d
  -- maps between the diagrams of two simplicial objects
  let Component {J : Type (max w v)} [SmallCategory J] {C : SSet.{max w v}} {F F' : nerve J ⟶ C}
      (α : SSet.Homotopy F F') (a : J) {x y : C _⦋0⦌} (f : mk x ⟶ mk y) : Prop :=
    Represents (lift (SSet.const (nerveEquiv.symm a)) (𝟙 _) ≫ α.h) f
  let layer {C : SSet.{max w v}} (Y : nerve (Pairs (WithBot Z)) ⟶ C) (p : ℕ) :
      C.HomotopyCategory :=
    mk (ob (restrict ≫ Y) (pair (p - 1) p (by lia)))
  let Morphism {C : SSet.{max w v}} {X X' : N Δop ⟶ C} {F F' : N Plus.FullSubcategory ⟶ C}
      {Y Y' : nerve (Pairs (WithBot Z)) ⟶ C} (α : SSet.Homotopy F F') (β : SSet.Homotopy Y Y')
      (τ : ho X ⟶ ho X') (σ : ∀ p : ℕ, layer Y p ⟶ layer Y' p) : Prop :=
    along i ▷ Δ[1] ≫ α.h = (toZ ≫ column) ▷ Δ[1] ≫ β.h ∧
      (∀ m : ℕ, Component α (AsSmall.up.obj (j.obj ⟨(m, op ⦋m⦌), le_refl m⟩)) (τ.app (op ⦋m⦌))) ∧
      ∀ p : ℕ, Component β (finite (pair (p - 1) p (by lia))) (σ p)
  let ω : SSet.{max w v} := nerve (ULift.{max w v} ℕ)
  let Admits (D : SSet.{max w v}) : Prop := ∀ p : ω ⟶ D, ∃ q : simplicialRightCone ω ⟶ D,
    simplicialRightConeDiagram.app ω ≫ q = p ∧ IsColimitDiagram q
  let Compatible {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∀ q : simplicialRightCone ω ⟶ C, IsColimitDiagram q →
      (∀ k : ω _⦋0⦌, Q (mk ((simplicialRightConeDiagram.app ω ≫ q).app _ k))) →
        Q (mk (colimitConeApex q))
  ∀ (C : SSet.{max w v}) [C.Quasicategory], Stable C →
    (∀ X : N Δop ⟶ C, ∃ F, Filtered X F) ∧
    (∀ (X : N Δop ⟶ C) (F), Filtered X F → ∃ D, ExtendedByZero F D) ∧
    (∀ D : nerve Z ⟶ C, ∃ Y, Extension D Y) ∧
    ∀ (P Q : ObjectProperty C.HomotopyCategory), IsTStructure P Q →
      ∀ s : C ⟶ Squares C, SuspensionSection s →
        have h₁ {p r : ℤ} (h : 1 ≤ r) : p - r ≤ p := by lia
        have h₂ {p r : ℤ} (h : 1 ≤ r) : p - 1 ≤ p + r - 1 := by lia
        have h₃ {p r : ℤ} (h : 1 ≤ r) : p - r ≤ p - 1 ∧ p ≤ p + r - 1 := by lia
        have h₄ {r : ℤ} (h : 1 ≤ r) : 1 ≤ r + 1 := by lia
        have h₅ (p r : ℤ) : p - (r + 1) ≤ p - r ∧ p + r - 1 ≤ p + (r + 1) - 1 := by lia
        have h₆ {p q r p' q' : ℤ} (hp : p' = p - r) (hq : q' = q + r - 1) :
            p' + q' = p + q - 1 := by lia
        have h₇ {n n' : ℤ} (hn : n' = n - 1) : 1 + -n = -n' := by lia
        let hC := C.HomotopyCategory
        let T : hC ⥤ hC := mapHomotopyCategory (s ≫ evalAtVertex (squareShapeVertex 1 1) C)
        let below : C.Subcomplex := fullSubcategory C (shift Q 0)
        let above : C.Subcomplex := fullSubcategory C (shift P 0)
        let heart : C.Subcomplex := fullSubcategory C (P ⊓ Q)
        let Pi₀ (π : C ⟶ heart) : Prop :=
          ∃ (τle : C ⟶ below) (τge : C ⟶ above), IsQuasicategoryLeftAdjoint τle below.ι ∧
            IsQuasicategoryLeftAdjoint above.ι τge ∧
              π ≫ heart.ι = (τge ≫ above.ι) ≫ τle ≫ below.ι
        ∀ [HasShift hC ℤ] (ι : shiftFunctor hC (1 : ℤ) ≅ T)
          (A : Type w) [Category.{v} A] [Abelian A] (π₀ : C ⟶ heart)
          (e : (heart : SSet.{max w v}) ⟶ nerve A), Pi₀ π₀ → SSet.categoricalEquivalences e →
          let c : (nerve A).HomotopyCategory ⥤ A :=
            SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj (nerve A))
              (fun x ↦ nerveEquiv x)
              (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
              (fun x ↦ nerve.homEquiv_id x) (fun h ↦ nerve.homEquiv_comp h)
          let π (n : ℤ) : hC ⥤ A := shiftFunctor hC (-n) ⋙ mapHomotopyCategory (π₀ ≫ e) ⋙ c
          let connecting {n n' : ℤ} (hn : n' = n - 1) {x y : C _⦋0⦌} (θ : mk y ⟶ T.obj (mk x)) :
              (π n).obj (mk y) ⟶ (π n').obj (mk x) :=
            (π n).map (θ ≫ ι.inv.app (mk x)) ≫ (mapHomotopyCategory (π₀ ≫ e) ⋙ c).map
              ((shiftFunctorAdd' hC (1 : ℤ) (-n) (-n') (h₇ hn)).inv.app (mk x))
          let Boundary (X : nerve (Pairs Z) ⟶ C) (a b : Pairs Z)
              (θ : mk (ob X b) ⟶ T.obj (mk (ob X a))) : Prop :=
            ∃ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k), a = pair i j hij ∧ b = pair j k hjk ∧
              Classifies (ob X a) (gapSquare X (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk)
                (square (s.app _ (ob X a))) θ
          let source (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
            (π (p + q)).obj (mk (ob X (pair (p - r) p (h₁ h))))
          let target (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
            (π (p + q)).obj (mk (ob X (pair (p - 1) (p + r - 1) (h₂ h))))
          let transition (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) :
              source X r h p q ⟶ target X r h p q :=
            (π (p + q)).map (map X (show pair _ _ _ ≤ pair _ _ _ from h₃ h))
          let E (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
            image (transition X r h p q)
          let Differential (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) {p q p' q' : ℤ}
              (hp : p' = p - r) (hq : q' = q + r - 1) (d : E X r h p q ⟶ E X r h p' q') : Prop :=
            (∀ θ, Boundary X (pair (p' - r) p' (h₁ h)) (pair (p - r) p (h₁ h)) θ →
              factorThruImage (transition X r h p q) ≫ d =
                connecting (h₆ hp hq) θ ≫ factorThruImage (transition X r h p' q')) ∧
            ∀ θ, Boundary X (pair (p' - 1) (p' + r - 1) (h₂ h))
                (pair (p - 1) (p + r - 1) (h₂ h)) θ →
              d ≫ image.ι (transition X r h p' q') =
                image.ι (transition X r h p q) ≫ connecting (h₆ hp hq) θ
          let next (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) :
              source X (r + 1) (h₄ h) p q ⟶ E X r h p q :=
            (π (p + q)).map (map X (show pair _ _ _ ≤ pair _ _ _ from
              ⟨(h₅ p r).1, le_refl p⟩)) ≫ factorThruImage (transition X r h p q)
          let next' (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ) :
              E X r h p q ⟶ target X (r + 1) (h₄ h) p q :=
            image.ι (transition X r h p q) ≫ (π (p + q)).map (map X
              (show pair _ _ _ ≤ pair _ _ _ from
                ⟨le_refl (p - 1), (h₅ p r).2⟩))
          let Canonical (X : nerve (Pairs Z) ⟶ C) (r : ℤ) (h : 1 ≤ r) (p q : ℤ)
              (S : ShortComplex A) (u : S.X₂ ≅ E X r h p q)
              (φ : E X (r + 1) (h₄ h) p q ≅ S.homology) : Prop :=
            (∃ z : source X (r + 1) (h₄ h) p q ⟶ S.cycles,
              z ≫ S.iCycles ≫ u.hom = next X r h p q ∧
              z ≫ S.homologyπ = factorThruImage (transition X (r + 1) (h₄ h) p q) ≫ φ.hom) ∧
            ∃ y : S.opcycles ⟶ target X (r + 1) (h₄ h) p q,
              S.pOpcycles ≫ y = u.hom ≫ next' X r h p q ∧
              S.homologyι ≫ y = φ.inv ≫ image.ι (transition X (r + 1) (h₄ h) p q)
          let Associated (X : nerve (Pairs Z) ⟶ C)
              (S : SpectralSequence A (fun r ↦ ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) 1)
              (u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ E X r h p q) : Prop :=
            (∀ r h p q p' q' hp hq, Differential X r h hp hq
              ((u r h p q).inv ≫ (S.page r h).d (p, q) (p', q') ≫ (u r h p' q').hom)) ∧
            ∀ r h p q, Canonical X r h p q ((S.page r h).sc (p, q)) (u r h p q)
              ((u (r + 1) (h₄ h) p q).symm ≪≫ (S.iso r (r + 1) (p, q) rfl h).symm)
          -- the diagrams that belong to a simplicial object
          let Data (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C)
              (Y : nerve (Pairs (WithBot Z)) ⟶ C) : Prop :=
            Filtered X F ∧ ∃ D, ExtendedByZero F D ∧ Extension D Y
          -- the normalized chain complex of `π q X`
          let normalized (X : N Δop ⟶ C) (q : ℤ) : ChainComplex A ℕ :=
            (AlgebraicTopology.normalizedMooreComplex A).obj (ho X ⋙ π q)
          let first {Y : nerve (Pairs (WithBot Z)) ⟶ C} (p : ℕ) (q : ℤ) :
              (π (p + q)).obj (layer Y p) ⟶ E (restrict ≫ Y) 1 le_rfl p q :=
            factorThruImage (transition (restrict ≫ Y) 1 le_rfl p q)
          let Identification (q : ℤ) (Θ : ∀ X F Y, Data X F Y → ∀ p : ℕ,
              E (restrict ≫ Y) 1 le_rfl p q ≅ (normalized X q).X p) : Prop :=
            (∀ X F Y (h : Data X F Y), ∀ a : mk (val X (op ⦋0⦌)) ⟶ mk (ob Y (fromBot (0 : ℕ))),
              Value F (show j.obj ⟨(0, op ⦋0⦌), le_refl 0⟩ ⟶ i.obj 0 from
                ObjectProperty.homMk (𝟙 0, (WithInitial.starInitial.to _).op)) a →
              (π ((0 : ℕ) + q)).map (a ≫ map Y (show fromBot (0 : ℕ) ≤
                  finite (pair ((0 : ℕ) - 1) (0 : ℕ) (by lia)) from ⟨bot_le, le_rfl⟩)) ≫
                first 0 q ≫ (Θ X F Y h 0).hom ≫
                  (AlgebraicTopology.NormalizedMooreComplex.objX (ho X ⋙ π q) 0).arrow =
                (eqToHom (by simp) : π ((0 : ℕ) + q) ⟶ π q).app _) ∧
            (∀ X F Y (h : Data X F Y), ∀ S u, Associated (restrict ≫ Y) S u → ∀ p : ℕ,
              (S.page 1 le_rfl).d (((p + 1 : ℕ) : ℤ), q) ((p : ℤ), q) ≫
                  (u 1 le_rfl p q).hom ≫ (Θ X F Y h p).hom =
                (u 1 le_rfl (p + 1 : ℕ) q).hom ≫ (Θ X F Y h (p + 1)).hom ≫
                  (normalized X q).d (p + 1) p) ∧
            ∀ X F Y (h : Data X F Y) X' F' Y' (h' : Data X' F' Y') α β τ σ,
              Morphism (X := X) (X' := X') (F := F) (F' := F') (Y := Y) (Y' := Y') α β τ σ →
              ∀ p : ℕ, (π (p + q)).map (σ p) ≫ first p q ≫ (Θ X' F' Y' h' p).hom =
                first p q ≫ (Θ X F Y h p).hom ≫
                  ((AlgebraicTopology.normalizedMooreComplex A).map
                    (Functor.whiskerRight τ (π q))).f p
          (∀ X F Y, Data X F Y → (∃ S u, Associated (restrict ≫ Y) S u) ∧
            ∀ S u, Associated (restrict ≫ Y) S u →
              ∀ p < 0, ∀ q : ℤ, CategoryTheory.Limits.IsZero ((S.page 1 le_rfl).X (p, q))) ∧
          (∀ q : ℤ, ∃! Θ, Identification q Θ) ∧
          -- convergence
          (Admits C → Compatible Q → ∀ X : N Δop ⟶ C, (∃ V, IsColimitOf V X) ∧
            ∀ F Y V, Data X F Y → IsColimitOf V X → (∃ d, Realizes X F V d) ∧
            ∀ d, Realizes X F V d → IsSequentialColimit d (along i ≫ F) ∧
            let colim : hC := mk (val V empty)
            ∀ leg : ∀ n : ℤ, mk (ob Y (fromBot n)) ⟶ colim,
              (∀ n : ℕ, Value d (show coe.obj n ⟶ ⊤ from homOfLE le_top) (leg n)) →
            ∀ S u, Associated (restrict ≫ Y) S u →
            let Fil (m n : ℤ) : Subobject ((π n).obj colim) := imageSubobject ((π n).map (leg m))
            (∀ p q : ℤ, ∃ r₀ : ℤ, ∀ (r : ℤ) (h : 1 ≤ r), r₀ ≤ r →
              ∀ i : ℤ × ℤ, (S.page r h).d (p, q) i = 0) ∧
            (∀ n : ℤ, ∃ mono : Monotone fun m ↦ Fil m n, (∃ M : ℤ, ∀ m ≤ M, Fil m n = ⊥) ∧
              Nonempty (IsColimit (Cocone.mk ((π n).obj colim)
                { app := fun m ↦ (Fil m n).arrow
                  naturality := fun _ _ _ ↦ (Subobject.ofLE_arrow _).trans
                    (Category.comp_id _).symm } :
                Cocone (mono.functor ⋙ Subobject.underlying)))) ∧
            ∀ (p q r₀ : ℤ) (h₀ : 1 ≤ r₀),
              (∀ (r : ℤ) (h : 1 ≤ r), r₀ ≤ r → ∀ i : ℤ × ℤ, (S.page r h).d (p, q) i = 0) →
              have hr (k : ℕ) : 1 ≤ r₀ + (k : ℤ) := by lia
              have hk (k : ℕ) : r₀ + (k : ℤ) + 1 = r₀ + ((k + 1 : ℕ) : ℤ) := by lia
              let Page (k : ℕ) : A := (S.page (r₀ + k) (hr k)).X (p, q)
              let Canon (ε : ∀ k : ℕ, Page k ⟶ Page (k + 1)) : Prop :=
                ∀ k : ℕ, ((S.page (r₀ + k) (hr k)).sc (p, q)).iCycles ≫ ε k =
                  ((S.page (r₀ + k) (hr k)).sc (p, q)).homologyπ ≫
                    (S.iso (r₀ + k) (r₀ + (k + 1 : ℕ)) (p, q) (hk k) (hr k)).hom
              (∃! ε, Canon ε) ∧
              ∀ ε, Canon ε → (∀ k : ℕ, Epi (ε k)) ∧ HasColimit (Functor.ofSequence ε) ∧
                ∀ Elim : Cocone (Functor.ofSequence ε), IsColimit Elim →
                  ∀ le : Fil (p - 1) (p + q) ≤ Fil p (p + q),
                  ∃! Φ : Elim.pt ≅ cokernel (Subobject.ofLE _ _ le), ∀ k : ℕ,
                    (π (p + q)).map (map Y (show fromBot p ≤
                        finite (pair (p - (r₀ + k)) p (h₁ (hr k))) from ⟨bot_le, le_rfl⟩)) ≫
                      factorThruImage (transition (restrict ≫ Y) (r₀ + k) (hr k) p q) ≫
                        (u (r₀ + k) (hr k) p q).inv ≫ Elim.ι.app k ≫ Φ.hom =
                    factorThruImageSubobject ((π (p + q)).map (leg p)) ≫ cokernel.π _)
