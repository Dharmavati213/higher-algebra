module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Shift.Basic

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet (mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v w

/-- Higher Algebra, Remark 1.2.2.10 (p. 52). The complex which extends a filtered object `X` is
unique up to a contractible choice, and the spectral sequence of `X` does not depend on it, up to a
canonical isomorphism.

`Extension X Y` says, as in 1.2.2.9, that `Y` is a complex on the integers with a least element `⊥`
added, and that its restriction to the pairs `(⊥, n)` is `X`. `Gap I C` is the quasicategory of
`I`-complexes in `C`, a full subcategory of the functors on `Pairs I`, as in 1.2.2.2.

1. The fiber over `X` of the restriction from `Gap (WithBot Z) C` to the filtered objects is a
   contractible Kan complex. The clause says that every sphere in this fiber can be filled in the
   fiber. For `n = 0` this gives an extension.
2. Restriction to the pairs of integers sends complexes on `WithBot Z` to `ℤ`-complexes. So the
   `ℤ`-complexes obtained from `X` form the image of this contractible space.
3. `Over θ` says that the morphism `θ` from `Y` to `Y'`, in the homotopy category of functors,
   restricts to the identity of `X`. For two extensions there is exactly one such morphism. It is an
   isomorphism. The identity has this property and composites keep it.
4. Let `H` be a natural transformation which represents this morphism. Let `S` and `S'` be spectral
   sequences `Associated` to the two `ℤ`-complexes in the sense of 1.2.2.9, by isomorphisms `u` and
   `u'`. There is exactly one isomorphism `Φ` from `S` to `S'` which is compatible with `H`. This
   means that on every page `Φ` commutes with the two maps of the image factorization of
   `transition` and the maps which `H` induces on `π (p + q)`.

An isomorphism of spectral sequences commutes with the differentials and with the isomorphisms from
the homology of a page to the next page. This is part of Mathlib's notion. The condition in clause 4
excludes other isomorphisms, for example the negative of `Φ`, unless it is equal to `Φ`. Clause 3
and the uniqueness in clause 4 show that the isomorphisms for three extensions are compatible.

`Stable`, `IsTStructure`, `Pi₀`, `Boundary`, `connecting`, `transition`, `E`, `Differential` and
`Canonical`, and the choices `s`, `ι`, `π₀` and `e`, are those of 1.2.2.6 and 1.2.2.7. -/
@[expose] public def HASpec.filteredSpectralSequenceUnique : Prop :=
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
  let Gap (I : Type (max w v)) [LinearOrder I] (C : SSet.{max w v}) :
      ((ihom (nerve (Pairs I))).obj C).Subcomplex :=
    fullSubcategory _ fun X ↦
      Complex ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv X))
  let along {K L : SSet.{max w v}} (f : K ⟶ L) (C : SSet.{max w v}) :
      (ihom L).obj C ⟶ (ihom K).obj C :=
    (MonoidalClosed.pre f).app C
  ∀ (C : SSet.{max w v}) [C.Quasicategory], Stable C → ∀ X : nerve Z ⟶ C,
    (∀ (n : ℕ) (f : (∂Δ[n] : SSet.{max w v}) ⟶ Gap (WithBot Z) C),
      f ≫ (Gap (WithBot Z) C).ι ≫ along column C =
          SSet.const (SSet.functionSpaceVertexEquiv _ C X) →
        ∃ g : (Δ[n] : SSet.{max w v}) ⟶ Gap (WithBot Z) C, ∂Δ[n].ι ≫ g = f ∧
          g ≫ (Gap (WithBot Z) C).ι ≫ along column C =
            SSet.const (SSet.functionSpaceVertexEquiv _ C X)) ∧
    (∃ res : (Gap (WithBot Z) C : SSet.{max w v}) ⟶ Gap Z C,
      res ≫ (Gap Z C).ι = (Gap (WithBot Z) C).ι ≫ along restrict C) ∧
    let Over {Y Y' : nerve (Pairs (WithBot Z)) ⟶ C} (hY : Extension X Y) (hY' : Extension X Y')
        (θ : functorHomotopyObj Y ⟶ functorHomotopyObj Y') : Prop :=
      natTransWhiskerLeft column hY.2 hY'.2 θ = 𝟙 (functorHomotopyObj X)
    (∀ Y Y' (hY : Extension X Y) (hY' : Extension X Y'), ∃! θ, Over hY hY' θ) ∧
    (∀ Y Y' (hY : Extension X Y) (hY' : Extension X Y') θ, Over hY hY' θ → IsIso θ) ∧
    (∀ Y (hY : Extension X Y), Over hY hY (𝟙 _)) ∧
    (∀ Y Y' Y'' (hY : Extension X Y) (hY' : Extension X Y') (hY'' : Extension X Y'') θ θ',
      Over hY hY' θ → Over hY' hY'' θ' → Over hY hY'' (θ ≫ θ')) ∧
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
          let component {Y Y' : nerve (Pairs (WithBot Z)) ⟶ C} (H : SSet.Homotopy Y Y')
              (a : Pairs Z) : mk (ob (restrict ≫ Y) a) ⟶ mk (ob (restrict ≫ Y') a) :=
            homMk (SliceClassification.homEdge H (restrict.app _ (nerveEquiv.symm a)))
          ∀ Y Y' (hY : Extension X Y) (hY' : Extension X Y') (H : SSet.Homotopy Y Y'),
            Over hY hY' (natTransHom H) →
            ∀ S u S' u', Associated (restrict ≫ Y) S u → Associated (restrict ≫ Y') S' u' →
              ∃! Φ : S ≅ S', ∀ (r : ℤ) (h : 1 ≤ r) (p q : ℤ),
                let φ : E (restrict ≫ Y) r h p q ⟶ E (restrict ≫ Y') r h p q :=
                  (u r h p q).inv ≫ (Φ.hom.hom r h).f (p, q) ≫ (u' r h p q).hom
                factorThruImage (transition (restrict ≫ Y) r h p q) ≫ φ =
                    (π (p + q)).map (component H (pair (p - r) p (h₁ h))) ≫
                      factorThruImage (transition (restrict ≫ Y') r h p q) ∧
                  φ ≫ image.ι (transition (restrict ≫ Y') r h p q) =
                    image.ι (transition (restrict ≫ Y) r h p q) ≫
                      (π (p + q)).map (component H (pair (p - 1) (p + r - 1) (h₂ h)))
