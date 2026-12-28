module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Proposition 1.2.2.14 (pp. 52–53). Let `C` be a stable quasicategory with a
t-structure which admits sequential colimits and is compatible with them. Let `X` be a filtered
object of `C` with `X n` zero for all `n` below some bound. Then the spectral sequence of `X`
converges to the homotopy objects of the colimit of `X`. The proof in the source explains what this
means, and the statement follows that text.

First, `X` has a colimit. Let `κ` be any colimit diagram of `X`, with cone point `colim`, and let
`leg n` be its map from `X n` to `colim`. Let `Y` be any extension of `X` and let `S` be any
spectral sequence `Associated` to it, as in 1.2.2.9, where both are shown to exist. The filtration
is `F m n`, the image of the map which `leg m` induces on `π n`.

1. For fixed `p` and `q` there is an `r₀` such that all differentials out of `(p, q)` on the page
   `r` are zero for `r ≥ r₀`.
2. The `F m n` are subobjects of `π n colim` which increase with `m`. They are zero for all `m`
   below some bound, and `π n colim` is their colimit, by the inclusions.
3. Let `r₀` be any bound as in clause 1. For `r ≥ r₀` there is exactly one map from the page `r` to
   the page `r + 1` at `(p, q)` which satisfies `Canon`. This condition says that the map sends a
   cycle to its homology class, followed by the structure isomorphism of `S`. These maps are
   epimorphisms, and the sequence of them has a colimit in `A`. This colimit is `E∞`, written
   `Elim`.
4. For every such colimit there is exactly one isomorphism `Φ` from `Elim` to the quotient of
   `F p (p + q)` by `F (p - 1) (p + q)` with the following property. Take the map from
   `π (p + q) (X p)` to the page `r` which is induced by the map of `Y` from `(⊥, p)` to
   `(p - r, p)`. Followed by the map to the colimit and `Φ`, it is the projection of
   `π (p + q) (X p)` to `F p (p + q)` and then to the quotient. So `Φ` is the isomorphism of the
   printed proof, and its negative does not have the property unless it is equal to `Φ`.

`Admits` and `Compatible` are the conditions of 1.2.2.12. `Stable`, `IsTStructure`, `Pi₀`,
`Boundary`, `connecting`, `transition`, `E`, `Differential` and `Canonical`, and the choices `s`,
`ι`, `π₀` and `e`, are those of 1.2.2.6 and 1.2.2.7.

In the proof of (i) the target `E r (p - r) (q + r - 1)` of the differential is printed as a
quotient of `π (p + q) X(p - 2r, p - r)`. The degree should be `p + q - 1`. In the proof of (iii)
the page `E r p q` is printed as an image in `π (p + q) X(p - 1, p + r)`. By 1.2.2.6 the target
should be `X(p - 1, p + r - 1)`. Neither point affects the proposition. -/
@[expose] public def HASpec.filteredSpectralSequenceConverges : Prop :=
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
  let ω : SSet.{max w v} := nerve (ULift.{max w v} ℕ)
  let Admits (D : SSet.{max w v}) : Prop := ∀ p : ω ⟶ D, ∃ q : simplicialRightCone ω ⟶ D,
    simplicialRightConeDiagram.app ω ≫ q = p ∧ IsColimitDiagram q
  let Compatible {C : SSet.{max w v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
    ∀ q : simplicialRightCone ω ⟶ C, IsColimitDiagram q →
      (∀ k : ω _⦋0⦌, Q (mk ((simplicialRightConeDiagram.app ω ≫ q).app _ k))) →
        Q (mk (colimitConeApex q))
  ∀ (C : SSet.{max w v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
    IsTStructure P Q → Admits C → Compatible Q →
    ∀ X : nerve Z ⟶ C, (∃ N : ℤ, ∀ n ≤ N, IsZero C (X.app (op ⦋0⦌) (nerveEquiv.symm (⟨n⟩ : Z)))) →
    (∃ κ : simplicialRightCone (nerve Z) ⟶ C,
      simplicialRightConeDiagram.app _ ≫ κ = X ∧ IsColimitDiagram κ) ∧
    ∀ κ : simplicialRightCone (nerve Z) ⟶ C, simplicialRightConeDiagram.app _ ≫ κ = X →
      IsColimitDiagram κ → ∀ s : C ⟶ Squares C, SuspensionSection s →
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
          let colim : hC := mk (colimitConeApex κ)
          ∀ Y : nerve (Pairs (WithBot Z)) ⟶ C, Extension X Y →
          ∀ leg : ∀ n : ℤ, mk (ob Y (fromBot n)) ⟶ colim, (∀ n : ℤ, Represents
            (SSet.yonedaEquiv.symm (joinConeLeg κ (nerveEquiv.symm (⟨n⟩ : Z))).edge) (leg n)) →
          ∀ S u, Associated (restrict ≫ Y) S u →
          let F (m n : ℤ) : Subobject ((π n).obj colim) := imageSubobject ((π n).map (leg m))
          (∀ p q : ℤ, ∃ r₀ : ℤ, ∀ (r : ℤ) (h : 1 ≤ r), r₀ ≤ r →
            ∀ i : ℤ × ℤ, (S.page r h).d (p, q) i = 0) ∧
          (∀ n : ℤ, ∃ mono : Monotone fun m ↦ F m n, (∃ M : ℤ, ∀ m ≤ M, F m n = ⊥) ∧
            Nonempty (IsColimit (Cocone.mk ((π n).obj colim)
              { app := fun m ↦ (F m n).arrow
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
                ∀ le : F (p - 1) (p + q) ≤ F p (p + q),
                ∃! Φ : Elim.pt ≅ cokernel (Subobject.ofLE _ _ le), ∀ k : ℕ,
                  (π (p + q)).map (map Y (show fromBot p ≤
                      finite (pair (p - (r₀ + k)) p (h₁ (hr k))) from ⟨bot_le, le_rfl⟩)) ≫
                    factorThruImage (transition (restrict ≫ Y) (r₀ + k) (hr k) p q) ≫
                      (u (r₀ + k) (hr k) p q).inv ≫ Elim.ι.app k ≫ Φ.hom =
                  factorThruImageSubobject ((π (p + q)).map (leg p)) ≫ cokernel.π _
