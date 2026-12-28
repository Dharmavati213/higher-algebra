module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift snd)
open MonoidalClosed (uncurry)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Proposition 1.2.4.5 (pp. 68–69). Let `C` be a stable quasicategory with a
t-structure whose heart is equivalent, by `e`, to the nerve of an abelian category `A`. Let `X` be a
simplicial object of `C` with all `X n` in `C≥0`. The spectral sequence of its filtered object is
concentrated in the first quadrant and converges in the strong sense.

`P` and `Q` are the classes `C≥0` and `C≤0`. The filtered object `F`, its extension `D` by zero to
all integers, the complex `Y` with first row `D`, and the spectral sequence `S` are those of
1.2.4.4, where they are shown to exist. The statement holds for every choice of them. The map
`stage m n` is the map from `D(m)` to `D(n)` in the homotopy category. The bounds are the printed
ones. The numbers in the source correspond to the clauses as follows.

(1), (2) `E 1 p q` is zero unless `p` and `q` are both `≥ 0`, and the same holds for `E r p q`.

(4) Let `m ≤ n` be natural numbers. Every cofiber of the map from `D(m)` to `D(n)` lies in `C≥m+1`,
which is the class `shift P (m + 1)`.

(5) Let `n` be an integer. The map from `π n D(n)` to `π n D(n + 1)` is an epimorphism. The map from
`π n D(k)` to `π n D(k + 1)` is an isomorphism for `k > n`. This is stated for all integers `k`,
with `D(k)` zero for `k < 0`. The functor `tail n` is the sequence of the `π n D(n + 1 + k)` for
`k ≥ 0`. It has a colimit. The object `An` is the point of any colimit cocone, and all maps from the
sequence to `An` are isomorphisms.

(6), first part. For `n ≥ 0` the subobject `Fil p` of `An` is the image of `π n D(p)`, for `p ≤ n`.
The map goes through `π n D(n + 1)`, as in the source. `Fil (-1)` is zero, `Fil` increases with `p`,
and `Fil n` is everything.

(3) Let `p, q ≥ 0` and `r₀ > p, q + 1`. For `r ≥ r₀` all differentials into and out of `(p, q)`
vanish on the page `r`. There is exactly one family `ε` of maps from the page `r` to the page
`r + 1` at `(p, q)` which satisfies `Canon`, as in 1.2.2.14. This condition says that a cycle is
sent to its homology class, followed by the structure isomorphism of `S`. These maps are
isomorphisms. The sequence of them has a colimit `Elim`, which is the limit page `E∞`, and all maps
to it are isomorphisms.

(6), second part. There is exactly one isomorphism `Φ` from the quotient of `Fil p` by `Fil (p - 1)`
in `A(p + q)` to `E∞` with the following property. Take the projection of `π (p + q) D(p)` to
`Fil p` and to the quotient, followed by `Φ`. This is the map which goes from `π (p + q) D(p)` to
`E r p q` by the map of `Y` from `(-∞, p)` to `(p - r, p)`, and then to `E∞`. This is the
isomorphism of the printed proof. A change of `Φ` by a sign is excluded.

(7) Suppose that `C` has countable colimits or that `C` is left complete. The first condition is
stated for diagrams indexed by simplicial sets with countably many simplices in each degree. The
second one is the definition in the text before 1.2.1.18. It says that a canonical functor `θ` from
`C` to its left completion, which is described in 1.2.1.17, is an equivalence. Then `X` has a
colimit cone `V`. For every such `V` the cone point `|X|` lies in `C≥0`. There are cones `d` on the
sequence of the `D(n)` with the same cone point which are compatible with `V`, in the sense of
1.2.4.2. The maps `leg n` from `D(n)` to `|X|` are given by `d`. For every `n` there is exactly one
isomorphism `Ψ` from `π n |X|` to `An` whose composite with the maps from `π n D(n + 1 + k)` is the
cocone of `An`.

`Stable`, `IsTStructure`, `Pi₀`, `Boundary`, `connecting`, `transition`, `E`, `Differential` and
`Canonical`, and the choices `s`, `ι`, `π₀` and `e`, are those of 1.2.2.6 and 1.2.2.7. The other
notation is that of 1.2.4.4. -/
@[expose] public def HASpec.connectiveSpectralSequenceConverges : Prop :=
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
  -- the left completion, as in 1.2.1.17
  let point (n : ℤ) : (nerve Z) _⦋0⦌ := ComposableArrows.mk₀ (⟨n⟩ : Z)
  let arrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{max w v}) ⟶ nerve Z :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
  let diagram {K C : SSet.{max w v}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
    (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
  let IsTower {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) (F : nerve Z ⟶ C) :
      Prop :=
    (∀ n, shift Q (-n) (mk (F.app (op ⦋0⦌) (point n)))) ∧
    ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (shift Q (-n)) (arrow m n h ≫ F)
  let completion {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) :
      ((ihom (nerve Z)).obj C).Subcomplex :=
    fullSubcategory ((ihom (nerve Z)).obj C) fun X ↦ IsTower Q (diagram X)
  let Canonical {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory)
      (θ : C ⟶ completion Q) : Prop :=
    ∃ η : SSet.Homotopy (snd (nerve Z) C) (uncurry (θ ≫ (completion Q).ι)), ∀ (n : ℤ) (x : C _⦋0⦌),
      IsLocalizationMorphism (shift Q (-n)) (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h)
  let LeftComplete {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∃ θ : C ⟶ completion Q, Canonical Q θ ∧ SSet.categoricalEquivalences θ
  -- countable colimits
  let CountableColimits (C : SSet.{max w v}) : Prop :=
    ∀ K : SSet.{max w v}, (∀ n, Countable (K _⦋n⦌)) → ∀ p : K ⟶ C,
      ∃ q : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ q = p ∧
        IsColimitDiagram q
  ∀ (C : SSet.{max w v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → ∀ s : C ⟶ Squares C, SuspensionSection s →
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
          ∀ (X : N Δop ⟶ C) (F : N Plus.FullSubcategory ⟶ C) (D : nerve Z ⟶ C)
            (Y : nerve (Pairs (WithBot Z)) ⟶ C), (∀ n : ℕ, P (mk (val X (op ⦋n⦌)))) →
            Filtered X F → ExtendedByZero F D → Extension D Y →
          -- the maps `D m ⟶ D n` in the homotopy category
          let stage (m n : ℤ) (h : m ≤ n) : mk (ob Y (fromBot m)) ⟶ mk (ob Y (fromBot n)) :=
            map Y ⟨le_rfl, WithBot.coe_le_coe.2 h⟩
          -- the sequence `π n D (n + 1) ⟶ π n D (n + 2) ⟶ ...`
          let tail (n : ℤ) : ℕ ⥤ A := Functor.ofSequence
            (X := fun k : ℕ ↦ (π n).obj (mk (ob Y (fromBot (n + 1 + k)))))
              fun k ↦ (π n).map (stage _ _ (by omega))
          (∀ S u, Associated (restrict ≫ Y) S u →
            (∀ p q : ℤ, ¬ (0 ≤ p ∧ 0 ≤ q) →
              CategoryTheory.Limits.IsZero ((S.page 1 le_rfl).X (p, q))) ∧
            (∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), ¬ (0 ≤ p ∧ 0 ≤ q) →
              CategoryTheory.Limits.IsZero ((S.page r h).X (p, q)))) ∧
          (∀ (m n : ℕ) (h : m ≤ n), ∀ σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ →
            squareTopEdge σ = SSet.yonedaEquiv.symm (nerve.edgeMk
              (AsSmall.up.map (homOfLE h))).edge ≫ along i ≫ F →
              shift P (m + 1) (mk (vertex σ 1 1))) ∧
          (∀ n : ℤ, Epi ((π n).map (stage n (n + 1) (by omega))) ∧
            (∀ (k : ℤ) (_ : n < k), IsIso ((π n).map (stage k (k + 1) (by omega)))) ∧
            HasColimit (tail n) ∧
            ∀ An : Cocone (tail n), IsColimit An → ∀ k, IsIso (An.ι.app k)) ∧
          -- the limit page and the finite filtration
          (∀ (n : ℕ) (An : Cocone (tail n)), IsColimit An →
            let Fil (p : ℤ) (h : p ≤ n) : Subobject An.pt :=
              imageSubobject ((π n).map (stage p (n + 1 + (0 : ℕ)) (by omega)) ≫ An.ι.app 0)
            Fil (-1) (by omega) = ⊥ ∧ (∀ p p' h h', p ≤ p' → Fil p h ≤ Fil p' h') ∧
              Fil n le_rfl = ⊤) ∧
          (∀ S u, Associated (restrict ≫ Y) S u → ∀ (p q r₀ : ℤ) (_ : 0 ≤ p) (_ : 0 ≤ q)
            (_ : 1 ≤ r₀), p < r₀ → q + 1 < r₀ →
            have hr (k : ℕ) : 1 ≤ r₀ + (k : ℤ) := by omega
            have hk (k : ℕ) : r₀ + (k : ℤ) + 1 = r₀ + ((k + 1 : ℕ) : ℤ) := by omega
            let Page (k : ℕ) : A := (S.page (r₀ + k) (hr k)).X (p, q)
            let Canon (ε : ∀ k : ℕ, Page k ⟶ Page (k + 1)) : Prop :=
              ∀ k : ℕ, ((S.page (r₀ + k) (hr k)).sc (p, q)).iCycles ≫ ε k =
                ((S.page (r₀ + k) (hr k)).sc (p, q)).homologyπ ≫
                  (S.iso (r₀ + k) (r₀ + (k + 1 : ℕ)) (p, q) (hk k) (hr k)).hom
            (∀ (r : ℤ) (h : 1 ≤ r), r₀ ≤ r → ∀ a : ℤ × ℤ,
              (S.page r h).d (p, q) a = 0 ∧ (S.page r h).d a (p, q) = 0) ∧
            (∃! ε, Canon ε) ∧
            ∀ ε, Canon ε → (∀ k : ℕ, IsIso (ε k)) ∧ HasColimit (Functor.ofSequence ε) ∧
              ∀ Elim : Cocone (Functor.ofSequence ε), IsColimit Elim →
                (∀ k, IsIso (Elim.ι.app k)) ∧
                ∀ An : Cocone (tail (p + q)), IsColimit An →
                  let Fil (t : ℤ) (h : t ≤ p + q) : Subobject An.pt :=
                    imageSubobject ((π (p + q)).map
                      (stage t (p + q + 1 + (0 : ℕ)) (by omega)) ≫ An.ι.app 0)
                  ∀ le : Fil (p - 1) (by omega) ≤ Fil p (by omega),
                  ∃! Φ : cokernel (Subobject.ofLE _ _ le) ≅ Elim.pt, ∀ k : ℕ,
                    factorThruImageSubobject ((π (p + q)).map
                      (stage p (p + q + 1 + (0 : ℕ)) (by omega)) ≫ An.ι.app 0) ≫
                        cokernel.π _ ≫ Φ.hom =
                      (π (p + q)).map (map Y (show fromBot p ≤
                          finite (pair (p - (r₀ + k)) p (h₁ (hr k))) from ⟨bot_le, le_rfl⟩)) ≫
                        factorThruImage (transition (restrict ≫ Y) (r₀ + k) (hr k) p q) ≫
                          (u (r₀ + k) (hr k) p q).inv ≫ Elim.ι.app k) ∧
          -- the geometric realization
          (CountableColimits C ∨ LeftComplete Q → (∃ V, IsColimitOf V X) ∧
            ∀ V, IsColimitOf V X → P (mk (val V empty)) ∧ (∃ d, Realizes X F V d) ∧
              ∀ d, Realizes X F V d → ∀ leg : ∀ n : ℤ, mk (ob Y (fromBot n)) ⟶ mk (val V empty),
                (∀ n : ℕ, Value d (show coe.obj n ⟶ ⊤ from homOfLE le_top) (leg n)) →
                ∀ (n : ℤ) (An : Cocone (tail n)), IsColimit An →
                  ∃! Ψ : (π n).obj (mk (val V empty)) ≅ An.pt, ∀ k : ℕ,
                    (π n).map (leg (n + 1 + k)) ≫ Ψ.hom = An.ι.app k)
