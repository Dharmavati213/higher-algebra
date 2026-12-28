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

/-- Higher Algebra, Construction 1.2.2.6 (p. 49). Let `C` be a stable quasicategory with a
t-structure whose heart is equivalent, by `e`, to the nerve of an abelian category `A`. Let `X` be a
`ℤ`-complex in `C` in the sense of 1.2.2.2. The construction gives long exact sequences in `A`,
objects `E r p q` for `r ≥ 1` and maps `d_r` between them.

**Notation.** `Stable` lists the conditions of 1.1.1.9, `IsTStructure P Q` those of 1.2.1.4 for
`P = C≥0` and `Q = C≤0`, and `Pi₀ π` says that `π` is the functor `τ≤0 ∘ τ≥0` of 1.2.1.11.
`Complex` is the notion of 1.2.2.2. `ob X (pair i j _)` is `X(i, j)` and `map X` is the map between
two such objects in the homotopy category `hC`.

**Shifts.** `s` is a functorial choice of suspension squares and `T` is the suspension functor on
`hC` which it defines. The shift is any action of `ℤ` on `hC` whose shift by `1` is identified with
`T` by `ι`. The first clause says that such an action exists. The second clause says that its shift
by `n` is a power of `T`, or of the loop functor for `n < 0`, as in 1.1.2.7. These two clauses are
not in the source. They show that the choice exists and has the right meaning. The statement holds
for every choice of `s`, of the action, of `ι`, of `π₀` and of `e`. `π n` is the functor `π₀` after
the shift by `-n`, followed by `e` and by the usual functor `c` from the homotopy category of the
nerve of `A` to `A`.

**Boundary map.** The square of 1.2.2.2 has `X(i, j)` at the vertex 00, `X(i, k)` at 10, `X(j, j)`
at 01 and `X(j, k)` at 11. `Boundary` says that `θ : X(j, k) ⟶ T X(i, j)` is the map at the vertex
11 of a map from this square to the suspension square of `X(i, j)` which is constant at `X(i, j)`.
This is the sign of 1.1.2.14, and no other sign is added. The third clause says that there is
exactly one such `θ`. `connecting` is `π n` of `θ` followed by the inverse of `ι`, and then the
identification of `X[1][-n]` with `X[-(n - 1)]` which belongs to the action of `ℤ`. So it depends on
`ι`. For example, `-ι` gives the opposite sign for all boundary maps and all `d_r`.

**The long exact sequence.** The fourth clause says that for all `i ≤ j ≤ k` and all `n` the
sequence `π n X(i, j) ⟶ π n X(i, k) ⟶ π n X(j, k) ⟶ π (n - 1) X(i, j) ⟶ π (n - 1) X(i, k)` is exact,
with `connecting` as third map. Together these pieces are the whole sequence.

**The pages.** `E r p q` is the image of `transition`, the map from `source`, which is
`π (p + q) X(p - r, p)`, to `target`, which is `π (p + q) X(p - 1, p + r - 1)`. The last clause says
that there is exactly one map `d` from `E r p q` to `E r (p - r) (q + r - 1)` for which the printed
diagram commutes, that is, both of its squares. The left boundary map belongs to
`p - 2r ≤ p - r ≤ p` and the right one to `p - r - 1 ≤ p - 1 ≤ p + r - 1`. The target indices are
variables with equations, so that no transport is needed. The printed indices are correct. -/
@[expose] public def HASpec.spectralSequencePages : Prop :=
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
  let LoopSection {C : SSet.{max w v}} (t : C ⟶ Squares C) : Prop :=
    t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
      ∀ x : C _⦋0⦌, IsZero C (vertex (square (t.app _ x)) 1 0) ∧
        FiberSequence (square (t.app _ x))
  let power {C : SSet.{max w v}} (F : C ⟶ C) (n : ℕ) : C ⟶ C := (fun G ↦ G ≫ F)^[n] (𝟙 C)
  let shiftBy {C : SSet.{max w v}} (s t : C ⟶ Squares C) (n : ℤ) : C ⟶ C :=
    if 0 ≤ n then power (s ≫ evalAtVertex (squareShapeVertex 1 1) C) n.toNat
    else power (t ≫ evalAtVertex (squareShapeVertex 0 0) C) (-n).toNat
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
      (∃ _ : HasShift hC ℤ, Nonempty (shiftFunctor hC (1 : ℤ) ≅ T)) ∧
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
          (∀ t : C ⟶ Squares C, LoopSection t → ∀ n : ℤ,
            Nonempty (shiftFunctor hC n ≅ mapHomotopyCategory (shiftBy s t n))) ∧
          (∀ a b : Pairs, a.1.2 = b.1.1 → ∃! θ, Boundary a b θ) ∧
          ∀ θ : ∀ a b : Pairs, a.1.2 = b.1.1 → (mk (ob X b) ⟶ T.obj (mk (ob X a))),
            (∀ a b h, Boundary a b (θ a b h)) →
            (∀ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) (n : ℤ),
              (ComposableArrows.mk₄
                ((π n).map
                  (map X (show pair i j hij ≤ pair i k (hij.trans hjk) from ⟨le_rfl, hjk⟩)))
                ((π n).map
                  (map X (show pair i k (hij.trans hjk) ≤ pair j k hjk from ⟨hij, le_rfl⟩)))
                (connecting rfl (θ (pair i j hij) (pair j k hjk) rfl))
                ((π (n - 1)).map (map X
                  (show pair i j hij ≤ pair i k (hij.trans hjk) from ⟨le_rfl, hjk⟩)))).Exact) ∧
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
            ∀ (r : ℤ) (h : 1 ≤ r) (p q p' q' : ℤ) (hp : p' = p - r) (hq : q' = q + r - 1),
              ∃! d : E r h p q ⟶ E r h p' q', Differential r h hp hq d
