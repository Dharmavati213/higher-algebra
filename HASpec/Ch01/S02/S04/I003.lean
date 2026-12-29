module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open AlgebraicTopology.DoldKan (Γ₀)
open CartesianMonoidalCategory (lift)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.2.4.3 (p. 67). Let `C` be a stable quasicategory with homotopy category
`hC` and let `X` be a simplicial object of `C`. The chain complex `K` of `X`, from the Dold–Kan
correspondence in `hC`, is compared with the chain complex `K'` of the filtered object `D` of
1.2.4.1. The objects are canonically isomorphic. The differentials agree up to the sign
`(-1)^(n + 1)`.

**The complex `K`** is given by an isomorphism `φ : Γ₀ K ≅ ho X`. The map `π n : X n ⟶ K n` is the
projection to the summand of the identity of `[n]`. `IsLatching n Λ a` says that `Λ` is a colimit
cone on the restriction of `X` to the surjections `[n] ⟶ [m]` with `m < n`, so its value at the
identity is the latching object, and that `a` is the canonical map to `X n`. The first clauses say
that latching objects exist, that `a` has a left inverse in `hC`, so that the latching object is a
direct summand, and that `π n` is a cokernel of `a` in `hC`. If `q : X n ⟶ z` is a cofiber of `a` in
`C`, then `q` is a cokernel of `a` in `hC`, and `z ≅ K n` by exactly one isomorphism under `X n`.

**The filtered object.** `Associated F` is the relation of 1.2.4.1 between `X` and a functor `F` on
the pairs `(n, [m])` with `-1 ≤ m ≤ n`. We add the stage `-1` with the value `0`, and count the
stages from `0`. So `F` in the relation `Associated'` is defined on the pairs with `-1 ≤ m < n`, and
`D n` is the printed `D (n - 1)`. A clause says that this is the same data. `G` is a complex in the
sense of 1.2.2.2 with first row `D`, as in 1.2.2.4, and `layer n = G (n, n + 1)` is the cofiber of
the printed map `D (n - 1) ⟶ D n`.

**The diagrams `X'(n)`, `X(n)` and `X''(n)`.** `Cell n B` collects them in one diagram `B` on the
product of a square with the opposite of the category of the `[m]` with `-1 ≤ m ≤ n`. The object
`[-1]` is a cone point. At the vertices 00, 10, 01 and 11 of the square `B` is `X'(n)`, `X(n)`, a
zero object and `X''(n)`, each with its colimit. The top edge is `β`. It is the left Kan extension
of its restriction to the pairs that belong to `F`, and there it is given by `F`. All squares are
pushouts, so `X''(n)` is the cofiber of `β`, and the square at `[-1]` is the one of `G`. Such a `B`
exists, and for each `B` the following holds.
* `X'(n)` is a left Kan extension of `X(n - 1)`. `β` is an isomorphism and `X''(n)` is zero at the
  `[m]` with `m < n`. At `[n]` the map `β` is the map from the latching object to `X n`.
* There is exactly one isomorphism from `X''(n)` at `[n]` to `K n` under `X n`.
* All four diagrams have the value at `[-1]` as colimit. So the colimit of `X''(n)` is `layer n`,
  and the printed map `D (n - 1) ⟶ D n` is the map of colimits given by `β`.

**The isomorphism.** `s` and `t` are functorial choices of suspension and loop squares. `powT n` and
`powL n` are the shifts by `n` and `-n`, and `η` is the unit, as in 1.2.2.3. `Comparison n κ` says
that `κ` is the isomorphism of 1.2.4.18 from the colimit `layer n` of `X''(n)` to `K n [n]`. It is
the component at the cone point of a map from the cube of all faces of `[n]` to a grid of suspension
squares of `s`. The functor `position` sends a face to its least vertex and the greatest vertex
which is not in it. It sends the whole simplex to `(0, 0)` and the empty face to `(n, n)`. The
component at the whole simplex is the identification of `X''(n)` at `[n]` with `K n`. There is
exactly one such `κ`, and it is an isomorphism.

**The differentials.** `ComplexOf K' e` says that `K'` has the objects `layer n [-n]` and the
differentials of 1.2.2.3. The boundary map `δ n` has no added sign. `θ n` is the printed isomorphism
from `K' n` to `K n`, made from `κ n` and `K n [n][-n] ≅ K n`. The source says that these
isomorphisms are compatible with the differentials. With the boundary map of 1.2.2.3 and the
isomorphism `κ n`, which is the one in the formal statement of 1.2.4.18, this holds only up to a
sign. The correct formula is `d ≫ θ n = (-1)^(n + 1) • θ (n + 1) ≫ d`. For `n = 0` this is the sign
in the rotation of a distinguished triangle. The sign depends on `n`. A change of the sign of all
boundary maps at once gives `(-1)^n`, so this does not remove it. The maps
`(-1)^(n (n + 1) / 2) • θ n` commute with the differentials and form an isomorphism of chain
complexes. This is the last clause. The source does not fix the isomorphism of 1.2.4.18, and its
claim is true if that isomorphism is changed by the sign `(-1)^(n (n + 1) / 2)`.

There is a misprint in the source. In the line on `C'_n` the shift by `-n` of the value of `X''(n)`
at `[n]` should be the value itself, or the shift by `-n` of the colimit of `X''(n)`.

`Stable` lists the three conditions of 1.1.1.9. `N`, `along`, `ob` and `ho` are the notions of
1.2.4.1. `Class`, `Value` and `Component` say that a morphism of `hC` is the class of an edge, of
the value of a diagram on a morphism, or of the component of a transformation. The additive
structure of `hC` is unique, so every choice is allowed. -/
@[expose] public def HASpec.doldKanChainComplexes : Prop :=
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
    let hC := C.HomotopyCategory
    let LeftKan {J : Type} [SmallCategory J] (P : ObjectProperty J) (F : N J ⟶ C) : Prop :=
      IsPointwiseLeftKan
        (fun x : (N J).HomotopyCategory ↦
          P (AsSmall.down.obj ((SSet.HomotopyCategory.objEquiv x).obj 0))) F
    -- the class of an edge of `C`, of the value of a diagram, and of a component
    let Class (g : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌} (f : mk x ⟶ mk y) : Prop :=
      ∃ e : SSet.Edge x y, SSet.yonedaEquiv.symm e.edge = g ∧ homMk e = f
    let Value {J : Type} [SmallCategory J] (F : N J ⟶ C) {a b : J} (r : a ⟶ b) {x y : C _⦋0⦌}
        (f : mk x ⟶ mk y) : Prop :=
      Class (SSet.yonedaEquiv.symm (nerve.edgeMk (AsSmall.up.map r)).edge ≫ F) f
    let Component {J : Type} [SmallCategory J] {F F' : N J ⟶ C} (α : SSet.Homotopy F F') (a : J)
        {x y : C _⦋0⦌} (f : mk x ⟶ mk y) : Prop :=
      Class (lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj a))) (𝟙 _) ≫ α.h) f
    let ConstantOn {J K : Type} [SmallCategory J] [SmallCategory K] {F F' : N J ⟶ C}
        (α : SSet.Homotopy F F') (G : K ⥤ J) : Prop :=
      along G ▷ Δ[1] ≫ α.h = CartesianMonoidalCategory.fst _ _ ≫ along G ≫ F
    -- squares in a diagram on the nerve of a category
    let corners : SquarePoset.{u} ⥤ Fin 2 × Fin 2 := Functor.prod'
      (Monotone.functor (f := fun p : SquarePoset.{u} ↦ p.down.1) fun _ _ h ↦ h.1)
      (Monotone.functor (f := fun p : SquarePoset.{u} ↦ p.down.2) fun _ _ h ↦ h.2)
    let squareOf {J : Type} [SmallCategory J] (F : N J ⟶ C) (G : Fin 2 × Fin 2 ⥤ J) :
        (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
      squareIsoNerve.hom ≫ nerveMap (corners ⋙ G ⋙ AsSmall.up) ≫ F
    -- augmented simplicial objects
    let Δop : Type := SimplexCategoryᵒᵖ
    let Aug : Type := AugmentedSimplexCategoryᵒᵖ
    let empty : Aug := op WithInitial.star
    let incl : Δop ⥤ Aug := AugmentedSimplexCategory.inclusion.op
    let degree (a : Aug) : ℤ := augmentedSimplexDegree a.unop
    ∀ [Preadditive hC] [HasFiniteBiproducts hC] (X : N Δop ⟶ C),
      (∃ K : ChainComplex hC ℕ, Nonempty (Γ₀.obj K ≅ ho X)) ∧
      ∀ (K : ChainComplex hC ℕ) (φ : Γ₀.obj K ≅ ho X),
        let π (n : ℕ) : mk (ob X (op ⦋n⦌)) ⟶ K.X n :=
          φ.inv.app (op ⦋n⦌) ≫ (AlgebraicTopology.DoldKan.Γ₀.splitting K).πSummand
            (SimplicialObject.Splitting.IndexSet.id (op ⦋n⦌))
        let IsCokernel {A B Q : hC} (f : A ⟶ B) (q : B ⟶ Q) : Prop :=
          f ≫ q = 0 ∧ ∀ (R : hC) (g : B ⟶ R), f ≫ g = 0 → ∃! h : Q ⟶ R, q ≫ h = g
        -- latching objects
        let Sur (n : ℕ) : ObjectProperty (Under ⦋n⦌) := fun f ↦
          Function.Surjective f.hom.toOrderHom
        let sur (n : ℕ) : (Sur n).FullSubcategoryᵒᵖ ⥤ Δop := ((Sur n).ι ⋙ Under.forget _).op
        let whole (n : ℕ) : (Sur n).FullSubcategoryᵒᵖ :=
          op ⟨Under.mk (𝟙 ⦋n⦌), Function.surjective_id⟩
        let Proper (n : ℕ) : ObjectProperty (Sur n).FullSubcategoryᵒᵖ := fun f ↦
          ((sur n).obj f).unop.len < n
        let IsLatching (n : ℕ) (Λ : N (Sur n).FullSubcategoryᵒᵖ ⟶ C) {x y : C _⦋0⦌}
            (a : mk x ⟶ mk y) : Prop :=
          LeftKan (Proper n) Λ ∧ ∃ α : SSet.Homotopy Λ (along (sur n) ≫ X),
            ConstantOn α (Proper n).ι ∧ Component α (whole n) a
        (∀ n, (∃ Λ, ∃ a : mk (ob Λ (whole n)) ⟶ mk (ob X (op ⦋n⦌)), IsLatching n Λ a) ∧
          ∀ Λ, ∀ a : mk (ob Λ (whole n)) ⟶ mk (ob X (op ⦋n⦌)), IsLatching n Λ a →
            (∃ r, a ≫ r = 𝟙 _) ∧ IsCokernel a (π n) ∧
            ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (z : C _⦋0⦌) (q : mk (ob X (op ⦋n⦌)) ⟶ mk z),
              IsZero C (vertex σ 0 1) → IsPushoutSquare σ → Class (squareTopEdge σ) a →
                Class (squareRightEdge σ) q →
                  IsCokernel a q ∧ ∃! c : mk z ≅ K.X n, q ≫ c.hom = π n) ∧
        -- the filtered object of 1.2.4.1, with one more stage
        let Pos : ObjectProperty (ℕ × Δop) := fun a ↦ a.2.unop.len ≤ a.1
        let Plus : ObjectProperty (ℕ × Aug) := fun a ↦ degree a.2 ≤ a.1
        let j : Pos.FullSubcategory ⥤ Plus.FullSubcategory :=
          Plus.lift (Pos.ι ⋙ (𝟭 ℕ).prod incl) fun a ↦ Int.ofNat_le.2 a.property
        let Associated (F : N Plus.FullSubcategory ⟶ C) : Prop :=
          along j ≫ F = along (Pos.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
            LeftKan (fun a ↦ 0 ≤ degree a.obj.2) F
        let Pos' : ObjectProperty (ℕ × Δop) := fun a ↦ a.2.unop.len < a.1
        let Plus' : ObjectProperty (ℕ × Aug) := fun a ↦ degree a.2 < a.1
        let j' : Pos'.FullSubcategory ⥤ Plus'.FullSubcategory :=
          Plus'.lift (Pos'.ι ⋙ (𝟭 ℕ).prod incl) fun a ↦ Int.ofNat_lt.2 a.property
        let Associated' (F : N Plus'.FullSubcategory ⟶ C) : Prop :=
          along j' ≫ F = along (Pos'.ι ⋙ CategoryTheory.Prod.snd _ _) ≫ X ∧
            LeftKan (fun a ↦ 0 ≤ degree a.obj.2) F
        let next : ℕ ⥤ ℕ := Monotone.functor (f := (· + 1)) fun _ _ h ↦ Nat.succ_le_succ h
        let later : Plus.FullSubcategory ⥤ Plus'.FullSubcategory :=
          Plus'.lift (Plus.ι ⋙ next.prod (𝟭 Aug)) fun a ↦ Int.lt_add_one_of_le a.property
        (∀ F, Associated F ↔ ∃ F', Associated' F' ∧ along later ≫ F' = F) ∧
        ∀ F, Associated' F →
          let column : ℕ ⥤ Plus'.FullSubcategory :=
            Plus'.lift (Functor.prod' (𝟭 ℕ) ((Functor.const ℕ).obj empty))
              fun n ↦ (by lia : (-1 : ℤ) < n)
          let D : N ℕ ⟶ C := along column ≫ F
          -- the complex of 1.2.2.2 with the first row `D`
          let Pairs : Type := {p : ℕ × ℕ // p.1 ≤ p.2}
          let pair (i j : ℕ) (h : i ≤ j) : Pairs := ⟨(i, j), h⟩
          let corner {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) : SquarePoset.{u} →o Pairs :=
            { toFun p := pair (if p.down.2 = 0 then i else j) (if p.down.1 = 0 then j else k) (by
                split_ifs <;> order)
              monotone' := by
                rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
                dsimp only at ha hb
                refine ⟨show (if b = 0 then i else j) ≤ if b' = 0 then i else j from ?_,
                  show (if a = 0 then j else k) ≤ if a' = 0 then j else k from ?_⟩ <;>
                split_ifs <;> first | order | (exfalso; omega) }
          let gapSquare (G : N Pairs ⟶ C) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
              (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
            squareIsoNerve.hom ≫ nerveMap ((corner hij hjk).monotone.functor ⋙ AsSmall.up) ≫ G
          let Complex (G : N Pairs ⟶ C) : Prop :=
            (∀ i, IsZero C (ob G (pair i i le_rfl))) ∧
              ∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (gapSquare G hij hjk)
          let firstRow : ℕ ⥤ Pairs := Monotone.functor (f := fun n ↦ pair 0 n n.zero_le)
            fun _ _ h ↦ ⟨le_rfl, h⟩
          (∃ G, Complex G ∧ along firstRow ≫ G = D) ∧
          ∀ G, Complex G → along firstRow ≫ G = D →
            let layer (n : ℕ) : C _⦋0⦌ := ob G (pair n (n + 1) n.le_succ)
            -- the diagrams `X'(n)`, `X(n)`, `X''(n)` and their colimits
            let augUpTo (n : ℕ) : ObjectProperty Aug := fun a ↦ degree a ≤ n
            let upTo (n : ℕ) : ObjectProperty Δop := fun a ↦ a.unop.len ≤ n
            let base (n : ℕ) : (upTo n).FullSubcategory ⥤ (augUpTo n).FullSubcategory :=
              (augUpTo n).lift ((upTo n).ι ⋙ incl) fun a ↦ Int.ofNat_le.2 a.property
            let top (n : ℕ) : (augUpTo n).FullSubcategory := ⟨incl.obj (op ⦋n⦌), le_rfl⟩
            let apex (n : ℕ) : (augUpTo n).FullSubcategory := ⟨empty, (by lia : (-1 : ℤ) ≤ n)⟩
            let Z (n : ℕ) : Type := (augUpTo n).FullSubcategory × (Fin 2 × Fin 2)
            let at_ (n : ℕ) (p : Fin 2 × Fin 2) : (augUpTo n).FullSubcategory ⥤ Z n :=
              Functor.prod' (𝟭 _) ((Functor.const _).obj p)
            let edge {n : ℕ} (a : (augUpTo n).FullSubcategory) {p q : Fin 2 × Fin 2} (h : p ⟶ q) :
                (at_ n p).obj a ⟶ (at_ n q).obj a := (𝟙 a, h)
            let right : ((0, 0) : Fin 2 × Fin 2) ⟶ (1, 0) := (homOfLE (by decide), 𝟙 _)
            let down : ((1, 0) : Fin 2 × Fin 2) ⟶ (1, 1) := (𝟙 _, homOfLE (by decide))
            let Low (n : ℕ) : ObjectProperty ((augUpTo n).FullSubcategory × Fin 2) := fun a ↦
              degree a.1.obj < (n + a.2.val : ℕ)
            let stage (n : ℕ) : Fin 2 ⥤ ℕ := Monotone.functor (f := fun e ↦ n + e.val)
              fun _ _ h ↦ Nat.add_le_add_left h n
            let low (n : ℕ) : (Low n).FullSubcategory ⥤ Plus'.FullSubcategory :=
              Plus'.lift ((Low n).ι ⋙ Functor.prod' (CategoryTheory.Prod.snd _ _ ⋙ stage n)
                (CategoryTheory.Prod.fst _ _ ⋙ (augUpTo n).ι)) fun a ↦ a.property
            let upper (n : ℕ) : (augUpTo n).FullSubcategory × Fin 2 ⥤ Z n :=
              (𝟭 _).prod (Functor.prod' (𝟭 _) ((Functor.const _).obj 0))
            let squareAt {n : ℕ} (B : N (Z n) ⟶ C) (a : (augUpTo n).FullSubcategory) :
                (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
              squareOf B (Functor.prod' ((Functor.const _).obj a) (𝟭 _))
            let Cell (n : ℕ) (B : N (Z n) ⟶ C) : Prop :=
              along ((Low n).ι ⋙ upper n) ≫ B = along (low n) ≫ F ∧
              LeftKan (Low n) (along (upper n) ≫ B) ∧
              (∀ a, IsZero C (ob B (a, (0, 1))) ∧ IsPushoutSquare (squareAt B a)) ∧
              squareAt B (apex n) = gapSquare G n.zero_le n.le_succ
            let Below (n : ℕ) : ObjectProperty (upTo n).FullSubcategory := fun a ↦
              a.obj.unop.len < n
            let surTo (n : ℕ) : (Sur n).FullSubcategoryᵒᵖ ⥤ (upTo n).FullSubcategory :=
              (upTo n).lift (sur n) fun f ↦ show f.unop.obj.right.len ≤ n by
                simpa using Fintype.card_le_of_surjective _ f.unop.property
            (∀ n, (∃ B, Cell n B) ∧ ∀ B, Cell n B →
              let X' : N (upTo n).FullSubcategory ⟶ C := along (base n ⋙ at_ n (0, 0)) ≫ B
              along (Below n).ι ≫ X' = along ((Below n).ι ⋙ (upTo n).ι) ≫ X ∧
              LeftKan (Below n) X' ∧
              along (base n ⋙ at_ n (1, 0)) ≫ B = along (upTo n).ι ≫ X ∧
              (∀ a, Below n a → IsIso ((ho B).map (edge ((base n).obj a) right)) ∧
                IsZero C (ob B ((at_ n (1, 1)).obj ((base n).obj a)))) ∧
              (∃ b : mk (ob B ((at_ n (0, 0)).obj (top n))) ⟶ mk (ob X (op ⦋n⦌)),
                Value B (edge (top n) right) b ∧ IsLatching n (along (surTo n) ≫ X') b) ∧
              (∃ q : mk (ob X (op ⦋n⦌)) ⟶ mk (ob B ((at_ n (1, 1)).obj (top n))),
                Value B (edge (top n) down) q ∧
                  ∃! c : mk (ob B ((at_ n (1, 1)).obj (top n))) ≅ K.X n, q ≫ c.hom = π n) ∧
              (∀ p, LeftKan (fun a ↦ 0 ≤ degree a.obj) (along (at_ n p) ≫ B)) ∧
              Value B (edge (apex n) right) ((ho D).map (homOfLE n.le_succ))) ∧
            -- suspensions and loops
            let Squares : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
            let square (S : Squares _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
              (SSet.functionSpaceVertexEquiv _ C).symm S
            let ZeroCorners (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
              IsZero C (vertex σ 1 0) ∧ IsZero C (vertex σ 0 1)
            let Induces (σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a b : Fin 2) {x y : C _⦋0⦌}
                (f : mk x ⟶ mk y) : Prop :=
              ∃ M : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ M = σ ∧ SSet.ι₁ ≫ M = τ ∧
                lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫ M = SSet.const (vertex σ a a) ∧
                Class (lift (SSet.const (squareShapeVertex b b)) (𝟙 _) ≫ M) f
            ∀ s t : C ⟶ Squares,
              s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
                (∀ x, ZeroCorners (square (s.app _ x)) ∧ IsPushoutSquare (square (s.app _ x))) →
              t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
                (∀ x, ZeroCorners (square (t.app _ x)) ∧ IsPullbackSquare (square (t.app _ x))) →
              let susp : C ⟶ C := s ≫ evalAtVertex (squareShapeVertex 1 1) C
              let loop : C ⟶ C := t ≫ evalAtVertex (squareShapeVertex 0 0) C
              let T : hC ⥤ hC := SSet.mapHomotopyCategory susp
              let L : hC ⥤ hC := SSet.mapHomotopyCategory loop
              let powT (n : ℕ) : hC ⥤ hC :=
                Nat.rec (motive := fun _ ↦ hC ⥤ hC) (𝟭 hC) (fun _ H ↦ H ⋙ T) n
              let powL (n : ℕ) : hC ⥤ hC :=
                Nat.rec (motive := fun _ ↦ hC ⥤ hC) (𝟭 hC) (fun _ H ↦ L ⋙ H) n
              ∃ η : 𝟭 hC ≅ T ⋙ L,
                (∀ (x : C _⦋0⦌) (e : mk x ⟶ L.obj (T.obj (mk x))),
                  Induces (square (s.app _ x)) (square (t.app _ (susp.app _ x))) 1 0
                    (y := loop.app _ (susp.app _ x)) e ↔ e = η.hom.app (mk x)) ∧
                let collapse (n : ℕ) (A : hC) : (powL n).obj ((powT n).obj A) ⟶ A :=
                  Nat.rec (motive := fun n ↦ (powL n).obj ((powT n).obj A) ⟶ A) (𝟙 A)
                    (fun n f ↦ (powL n).map (η.inv.app ((powT n).obj A)) ≫ f) n
                let ComplexOf (K' : ChainComplex hC ℕ)
                    (e : ∀ n, K'.X n ≅ (powL n).obj (mk (layer n))) : Prop :=
                  ∃ δ : ∀ n, mk (layer (n + 1)) ⟶ T.obj (mk (layer n)),
                    (∀ n, Induces (gapSquare G n.le_succ (n + 1).le_succ)
                      (square (s.app _ (layer n))) 0 1 (y := susp.app _ (layer n)) (δ n)) ∧
                    ∀ n, K'.d (n + 1) n ≫ (e n).hom = (e (n + 1)).hom ≫
                      (powL (n + 1)).map (δ n) ≫ (powL n).map (η.inv.app (mk (layer n)))
                -- the isomorphism of 1.2.4.18 for the diagram `X''(n)`
                let Δn (n : ℕ) : AugmentedSimplexCategory :=
                  AugmentedSimplexCategory.inclusion.obj ⦋n⦌
                let Face (n : ℕ) : ObjectProperty (Over (Δn n)) := fun f ↦
                  Mono f.hom ∧ augmentedSimplexDegree f.left ≤ n
                let face (n : ℕ) : (Face n).FullSubcategoryᵒᵖ ⥤ (augUpTo n).FullSubcategory :=
                  (augUpTo n).lift ((Face n).ι ⋙ Over.forget _).op fun f ↦ f.unop.property.2
                let full (n : ℕ) : (Face n).FullSubcategoryᵒᵖ :=
                  op ⟨Over.mk (𝟙 (Δn n)), inferInstanceAs (Mono (𝟙 _)), le_rfl⟩
                let none (n : ℕ) : (Face n).FullSubcategoryᵒᵖ :=
                  op ⟨Over.mk (WithInitial.starInitial.to (Δn n)),
                    ⟨fun {W} v w _ ↦ match W, v, w with
                      | .star, _, _ => WithInitial.starInitial.hom_ext _ _
                      | .of _, v, _ => (WithInitial.false_of_to_star v).elim⟩,
                    (by lia : (-1 : ℤ) ≤ n)⟩
                let vertices (n : ℕ) (f : (Face n).FullSubcategoryᵒᵖ) : Finset (Fin (n + 1)) :=
                  open Classical in
                  {i | ∃ v : Δn 0 ⟶ f.unop.obj.left, v ≫ f.unop.obj.hom =
                    AugmentedSimplexCategory.inclusion.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)}
                let position (n : ℕ) : (Face n).FullSubcategoryᵒᵖ ⥤ Fin (n + 1) × Fin (n + 1) :=
                  { obj f := ((vertices n f).inf id, (vertices n f)ᶜ.sup id)
                    map {f g} r :=
                      have h : vertices n g ⊆ vertices n f := fun i hi ↦ by
                        classical
                        obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hi).2
                        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, v ≫ r.unop.hom.left, by
                          rw [Category.assoc, Over.w, hv]⟩
                      (homOfLE (Finset.inf_mono h),
                        homOfLE (Finset.sup_mono (Finset.compl_subset_compl.2 h)))
                    map_id _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
                    map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
                let next (n : ℕ) (k : Fin n) : Fin 2 ⥤ Fin (n + 1) :=
                  Monotone.functor (f := fun e ↦ if e = 0 then k.castSucc else k.succ) (by
                    intro a b h
                    dsimp only
                    split_ifs
                    · exact le_rfl
                    · exact k.castSucc_lt_succ.le
                    · exfalso; omega
                    · exact le_rfl)
                let Grid (n : ℕ) (H : N (Fin (n + 1) × Fin (n + 1)) ⟶ C) : Prop :=
                  (∀ i j, i ≠ j → IsZero C (ob H (i, j))) ∧
                    ∀ k : Fin n, squareOf H ((next n k).prod (next n k)) =
                      square (s.app _ (ob H (k.castSucc, k.castSucc)))
                let Comparison (n : ℕ) (κ : mk (layer n) ⟶ (powT n).obj (K.X n)) : Prop :=
                  ∃ (B : N (Z n) ⟶ C) (H : N (Fin (n + 1) × Fin (n + 1)) ⟶ C)
                    (α : SSet.Homotopy (along (face n ⋙ at_ n (1, 1)) ≫ B) (along (position n) ≫ H))
                    (q : mk (ob X (op ⦋n⦌)) ⟶ mk (ob B ((at_ n (1, 1)).obj (top n))))
                    (g : mk (ob B ((at_ n (1, 1)).obj (top n))) ⟶ mk (ob H (0, 0)))
                    (c : mk (ob H (0, 0)) ≅ K.X n)
                    (f : mk (layer n) ⟶ mk (ob H (Fin.last n, Fin.last n)))
                    (h : mk (ob H (Fin.last n, Fin.last n)) = (powT n).obj (mk (ob H (0, 0)))),
                    Cell n B ∧ Grid n H ∧ Value B (edge (top n) down) q ∧
                      Component α (full n) g ∧ q ≫ g ≫ c.hom = π n ∧
                      Component α (none n) f ∧ κ = f ≫ eqToHom h ≫ (powT n).map c.hom
                (∀ n, ∃! κ, Comparison n κ) ∧ (∀ n κ, Comparison n κ → IsIso κ) ∧
                -- the two chain complexes
                (∃ K' e, ComplexOf K' e) ∧
                ∀ K' e, ComplexOf K' e → ∀ κ : ∀ n, mk (layer n) ⟶ (powT n).obj (K.X n),
                  (∀ n, Comparison n (κ n)) →
                  let θ (n : ℕ) : K'.X n ⟶ K.X n :=
                    (e n).hom ≫ (powL n).map (κ n) ≫ collapse n (K.X n)
                  (∀ n, IsIso (θ n)) ∧
                  (∀ n, K'.d (n + 1) n ≫ θ n = (-1 : ℤ) ^ (n + 1) • θ (n + 1) ≫ K.d (n + 1) n) ∧
                  ∃ ζ : K' ≅ K, ∀ n, ζ.hom.f n = (-1 : ℤ) ^ (n * (n + 1) / 2) • θ n
