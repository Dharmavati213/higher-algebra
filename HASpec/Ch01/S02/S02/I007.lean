module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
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

/-- Higher Algebra, Proposition 1.2.2.7 (p. 49). Let `X` be a `ℤ`-complex in a stable quasicategory
with a t-structure whose heart is equivalent to the nerve of an abelian category `A`. The pages
`E r` with the maps `d r` of 1.2.2.6 form a spectral sequence in `A`.

The notions `Stable`, `IsTStructure`, `Complex`, `Pi₀`, `Boundary`, `connecting`, `source`,
`target`, `transition` and `E`, and the choices `s`, `ι`, `π₀` and `e`, are those of 1.2.2.6,
written out again. `Differential` is the condition which determines `d r` by 1.2.2.6. By 1.2.2.6 the
action and the maps `θ` and `d` exist, and `θ` and `d` are unique.

1. The composite `d r ≫ d r` is zero, for all indices.
2. The homology of `E r` at `(p, q)` is `E (r + 1) p q`. It is formed with the map `d r` into
   `E r p q`, which starts at `E r (p + r) (q - r + 1)`, and the map `d r` out of it. These are the
   indices of the printed proposition. The clause says that there is exactly one isomorphism `φ`
   which is `Canonical`.
3. There is a spectral sequence `S`, in the sense of Mathlib, that starts at `r = 1`, has
   differentials of bidegree `(-r, r - 1)`, has pages `E r` with the maps `d r`, and has the
   isomorphisms of clause 2 as structure maps. The isomorphisms `u` identify its objects with the
   objects `E r p q`.

`Canonical` ties the isomorphism to the maps in the printed proof. `next` is the map from
`π (p + q) X(p - r - 1, p)` to `E r p q`, and `next'` is the map from `E r p q` to
`π (p + q) X(p - 1, p + r)`. Both are made of maps of `X`. The conditions say the following. The map
`next` factors through the cycles, and the induced map to the homology is the projection of the
source of `transition (r + 1)` to its image, followed by `φ`. Dually, `next'` factors through the
quotient by the boundaries, and the induced map from the homology is the inverse of `φ` followed by
the inclusion of the image. So the image factorization of the printed proof gives `φ`, and the
negative of `φ` is not `Canonical` unless it is equal to `φ`.

In the dual argument of the printed proof the source of the incoming differential is printed as
`E r (p + r) (q + r - 1)`. This is a misprint for `E r (p + r) (q - r + 1)`. The proposition and the
definition of the boundaries in the proof have the correct index. Later in the proof the map from
`E r p q` to `π (p + q) X(p - 1, p + r)` is called a monomorphism. The target should be
`π (p + q) X(p - 1, p + r - 1)`. -/
@[expose] public def HASpec.spectralSequence : Prop :=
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
            let next (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : source (r + 1) (by lia) p q ⟶ E r h p q :=
              (π (p + q)).map (map X (show pair _ _ _ ≤ pair _ _ _ from
                ⟨show p - (r + 1) ≤ p - r by lia, le_refl p⟩)) ≫
                  factorThruImage (transition r h p q)
            let next' (r : ℤ) (h : 1 ≤ r) (p q : ℤ) : E r h p q ⟶ target (r + 1) (by lia) p q :=
              image.ι (transition r h p q) ≫
                (π (p + q)).map (map X (show pair _ _ _ ≤ pair _ _ _ from
                  ⟨le_refl (p - 1), show p + r - 1 ≤ p + (r + 1) - 1 by lia⟩))
            let Canonical (r : ℤ) (h : 1 ≤ r) (p q : ℤ) (S : ShortComplex A) (u : S.X₂ ≅ E r h p q)
                (φ : E (r + 1) (by lia) p q ≅ S.homology) : Prop :=
              (∃ z : source (r + 1) (by lia) p q ⟶ S.cycles, z ≫ S.iCycles ≫ u.hom = next r h p q ∧
                z ≫ S.homologyπ = factorThruImage (transition (r + 1) (by lia) p q) ≫ φ.hom) ∧
              ∃ y : S.opcycles ⟶ target (r + 1) (by lia) p q,
                S.pOpcycles ≫ y = u.hom ≫ next' r h p q ∧
                S.homologyι ≫ y = φ.inv ≫ image.ι (transition (r + 1) (by lia) p q)
            ∀ d : ∀ (r : ℤ) (h : 1 ≤ r) (p q p' q' : ℤ), p' = p - r → q' = q + r - 1 →
                (E r h p q ⟶ E r h p' q'),
              (∀ r h p q p' q' hp hq, Differential r h hp hq (d r h p q p' q' hp hq)) →
              (∀ r h p q p' q' p'' q'' hp hq hp' hq',
                d r h p q p' q' hp hq ≫ d r h p' q' p'' q'' hp' hq' = 0) ∧
              (∀ r h p₀ q₀ p q p₁ q₁ hp hq hp' hq'
                (w : d r h p₀ q₀ p q hp hq ≫ d r h p q p₁ q₁ hp' hq' = 0),
                ∃! φ, Canonical r h p q (ShortComplex.mk _ _ w) (Iso.refl _) φ) ∧
              ∃ (S : SpectralSequence A (fun r ↦ ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)) 1)
                (u : ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ), (S.page r h).X (p, q) ≅ E r h p q),
                (∀ r h p q p' q' hp hq, (S.page r h).d (p, q) (p', q') ≫ (u r h p' q').hom =
                  (u r h p q).hom ≫ d r h p q p' q' hp hq) ∧
                ∀ r h p q, Canonical r h p q ((S.page r h).sc (p, q)) (u r h p q)
                  ((u (r + 1) (by lia) p q).symm ≪≫ (S.iso r (r + 1) (p, q) rfl h).symm)
