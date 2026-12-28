module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Shift.Basic

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Remark 1.2.2.8 (p. 49). Let `X` be a `ℤ`-complex in a stable quasicategory with
a t-structure whose heart is equivalent to the nerve of an abelian category `A`. For fixed `q` the
row `E 1 _ q` of the first page with the maps `d 1` of 1.2.2.6 is obtained by applying `π q` to the
chain complex of 1.2.2.3 in the homotopy category `hC`.

The notions `Stable`, `IsTStructure`, `Complex`, `Pi₀`, `Boundary`, `connecting`, `source`,
`target`, `transition` and `E`, and the choices `s`, `ι`, `π₀` and `e`, are those of 1.2.2.6,
written out again. `Differential` is the condition which determines `d r` by 1.2.2.6. By 1.2.2.6 the
action and the maps `θ` and `d` exist, and `θ` and `d` are unique.

`K n` is the object `C_n = X(n - 1, n)[-n]` of 1.2.2.3. `dK` is its differential `K n ⟶ K (n - 1)`.
It is the boundary map `X(n - 1, n) ⟶ T X(n - 2, n - 1)`, followed by the inverse of `ι`, shifted by
`-n`, and then the identification of the shift by `1` and then by `-n` with the shift by `-(n - 1)`.
No sign is added.

1. `dK ≫ dK` is a zero map, that is, it factors through a zero object. So `K` is a chain complex.
2. The functor `π q` is homological. For every cofiber sequence `x ⟶ y ⟶ z` in `C` the sequence
   `π q x ⟶ π q y ⟶ π q z` is exact in `A`.
3. For every `q` there are isomorphisms `κ p` from `E 1 p q` to `π q (K p)` which commute with `d 1`
   and `π q dK`. They are not arbitrary. The object `E 1 p q` is the image of an isomorphism with
   source `π (p + q) X(p - 1, p)`, and `κ p` is the identification of the shift by `-(p + q)` with
   the shift by `-p` followed by the shift by `-q`. This determines `κ p`, because the map from the
   source to the image is an epimorphism.

Clause 3 has the index shift. The object of the row at `p` is `π q` of `C_p`, which is
`π (p + q) X(p - 1, p)`. The signs of `d 1` and `π q dK` agree. -/
@[expose] public def HASpec.firstPageComplex : Prop :=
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
  let Pairs : Type (max w v) := {p : ULift.{max w v} ℤ × ULift.{max w v} ℤ // p.1 ≤ p.2}
  let pair (i j : ℤ) (h : i ≤ j) : Pairs := ⟨(⟨i⟩, ⟨j⟩), h⟩
  let corners {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) : SquarePoset.{max w v} →o Pairs :=
    { toFun p := pair (if p.down.2 = 0 then i else j) (if p.down.1 = 0 then j else k) (by
        split_ifs <;> order)
      monotone' := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
        dsimp only at ha hb
        refine ⟨show (if b = 0 then i else j) ≤ if b' = 0 then i else j from ?_,
          show (if a = 0 then j else k) ≤ if a' = 0 then j else k from ?_⟩ <;>
        split_ifs <;> first | order | (exfalso; omega) }
  let gapSquare {C : SSet.{max w v}} (X : nerve Pairs ⟶ C) {i j k : ℤ} (hij : i ≤ j)
      (hjk : j ≤ k) : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C :=
    squareIsoNerve.hom ≫ nerveMap (corners hij hjk).monotone.functor ≫ X
  let ob {C : SSet.{max w v}} (X : nerve Pairs ⟶ C) (a : Pairs) : C _⦋0⦌ :=
    X.app _ (nerveEquiv.symm a)
  let Complex {C : SSet.{max w v}} (X : nerve Pairs ⟶ C) : Prop :=
    (∀ i : ℤ, IsZero C (ob X (pair i i le_rfl))) ∧
      ∀ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (gapSquare X hij hjk)
  let map {C : SSet.{max w v}} (X : nerve Pairs ⟶ C) {a b : Pairs} (h : a ≤ b) :
      mk (ob X a) ⟶ mk (ob X b) :=
    homMk ((nerve.edgeMk (homOfLE h)).map X)
  ∀ (C : SSet.{max w v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → ∀ s : C ⟶ Squares C, SuspensionSection s →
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
            ((shiftFunctorAdd' hC (1 : ℤ) (-n) (-n') (by lia)).inv.app (mk x))
        ∀ X : nerve Pairs ⟶ C, Complex X →
          let Boundary (a b : Pairs) (θ : mk (ob X b) ⟶ T.obj (mk (ob X a))) : Prop :=
            ∃ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k), a = pair i j hij ∧ b = pair j k hjk ∧
              Classifies (ob X a) (gapSquare X hij hjk) (square (s.app _ (ob X a))) θ
          ∀ θ : ∀ a b : Pairs, a.1.2 = b.1.1 → (mk (ob X b) ⟶ T.obj (mk (ob X a))),
            (∀ a b h, Boundary a b (θ a b h)) →
            let source (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
              (π (p + q)).obj (mk (ob X (pair (p - r) p (by lia))))
            let target (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A :=
              (π (p + q)).obj (mk (ob X (pair (p - 1) (p + r - 1) (by lia))))
            let transition (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : source r h p q ⟶ target r h p q :=
              (π (p + q)).map (map X (show pair _ _ _ ≤ pair _ _ _ from
                ⟨show p - r ≤ p - 1 by lia, show p ≤ p + r - 1 by lia⟩))
            let E (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : A := image (transition r h p q)
            let Differential (r : ℤ) (h : 1 ≤ r) {p q p' q' : ℤ} (hp : p' = p - r)
                (hq : q' = q + r - 1) (d : E r h p q ⟶ E r h p' q') : Prop :=
              factorThruImage (transition r h p q) ≫ d =
                  connecting (by lia) (θ (pair (p' - r) p' (by lia)) (pair (p - r) p (by lia))
                    (congrArg ULift.up (by lia))) ≫ factorThruImage (transition r h p' q') ∧
                d ≫ image.ι (transition r h p' q') = image.ι (transition r h p q) ≫
                  connecting (by lia) (θ (pair (p' - 1) (p' + r - 1) (by lia))
                    (pair (p - 1) (p + r - 1) (by lia)) (congrArg ULift.up (by lia)))
            let ZeroMap {x y : hC} (f : x ⟶ y) : Prop :=
              ∃ (z : C _⦋0⦌) (a : x ⟶ mk z) (b : mk z ⟶ y), IsZero C z ∧ f = a ≫ b
            let K (n : ℤ) : hC := (shiftFunctor hC (-n)).obj (mk (ob X (pair (n - 1) n (by lia))))
            let dK {n n' : ℤ} (hn : n' = n - 1) : K n ⟶ K n' :=
              (shiftFunctor hC (-n)).map (θ (pair (n' - 1) n' (by lia)) (pair (n - 1) n (by lia))
                  (congrArg ULift.up hn) ≫ ι.inv.app _) ≫
                (shiftFunctorAdd' hC (1 : ℤ) (-n) (-n') (by lia)).inv.app _
            (∀ (n n' n'' : ℤ) (h : n' = n - 1) (h' : n'' = n' - 1), ZeroMap (dK h ≫ dK h')) ∧
            (∀ (q : ℤ) (x y z : C _⦋0⦌) (f : mk x ⟶ mk y) (g : mk y ⟶ mk z)
              (σ : (Δ[1] : SSet.{max w v}) ⊗ Δ[1] ⟶ C), CofiberSequence σ →
                Represents (squareTopEdge σ) f → Represents (squareRightEdge σ) g →
                  (ComposableArrows.mk₂ ((π q).map f) ((π q).map g)).Exact) ∧
            ∀ q : ℤ, ∃ κ : ∀ p : ℤ, E 1 le_rfl p q ≅ (π q).obj (K p),
              (∀ p : ℤ, factorThruImage (transition 1 le_rfl p q) ≫ (κ p).hom =
                (mapHomotopyCategory (π₀ ≫ e) ⋙ c).map
                  ((shiftFunctorAdd' hC (-p) (-q) (-(p + q)) (by lia)).hom.app _)) ∧
              ∀ (p p' : ℤ) (hp : p' = p - 1) (d : E 1 le_rfl p q ⟶ E 1 le_rfl p' q),
                Differential 1 le_rfl hp (by lia) d →
                  (κ p).hom ≫ (π q).map (dK hp) = d ≫ (κ p').hom
