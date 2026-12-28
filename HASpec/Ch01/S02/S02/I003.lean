module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Basic

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open HigherToposTheory.StronglySaturatedClasses
  (squareTopEdge squareBottomEdge squareRightEdge)
open CartesianMonoidalCategory (lift)
open SSet.HomotopyCategory (mk homMk)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe u

/-- Higher Algebra, Remark 1.2.2.3 (pp. 47–48). Let `C` be a stable quasicategory and let `F` be a
`ℤ`-complex in `C`, in the sense of 1.2.2.2. `Pairs`, `square` and `Complex` are written out again.
`Stable` lists the conditions of 1.1.1.9. Write `F(i, j)` for `val i j`.

**Shifts.** `s` is a choice of suspension squares and `t` a choice of loop squares, both functorial
in the object. The text before 1.1.2.6 constructs them. The statement holds for every choice.
Another choice can change `η`, `δ` and some `d n` by a sign, but the resulting complexes are
isomorphic. `T` and `L` are the functors on the homotopy category `hC` which they define. `shift n`
is the shift `[n]`. It is `T` applied `n` times for `n ≥ 0`, and `L` applied `-n` times for `n < 0`,
as in 1.1.2.7. The isomorphism `η : X ≅ X[1][-1]` is not an arbitrary one. Clause (a) says that `η`
is the map given by a map from the suspension square of `X` to the loop square of `X[1]` which is
constant at the common last vertex `X[1]`.

**Boundary map.** For `i ≤ j ≤ k` the square of 1.2.2.2 has `F(i, j)` at 00, `F(i, k)` at 10,
`F(j, j)` at 01 and `F(j, k)` at 11. `δ i j k` is the map `F(j, k) ⟶ F(i, j)[1]` of this square.
Clause (b) says that it is the third map of the distinguished triangle of this square, as in
1.1.2.11 and 1.1.2.14. That is, one adds a second pushout square on the right, and compares the
outer rectangle with the suspension square of `F(i, j)` by a map which is constant at `F(i, j)`. No
sign is added. This fixes `δ`, and `-δ` satisfies the clause only if `δ = -δ`.

**The complex.** `X n` is `F(n - 1, n)[-n]`, the object `C_n` of the source. `d n : X n ⟶ X (n - 1)`
is `δ (n - 2) (n - 1) n` shifted by `[-n]`, followed by the identification `carry` of
`F(n - 2, n - 1)[1][-n]` with `F(n - 2, n - 1)[-(n - 1)]`. For `n > 0` it is made from the inverse
of `η`, and for `n ≤ 0` it is an identity. Again no sign is added.

The first clause is the first printed square. For every `n` its lower left corner is a zero object
and it is a pushout. After (a) and (b) the clauses are as follows.
(c) The printed diagram commutes for every `n`. The first equation is the triangle and the second is
the square. The upper right corner `F(n - 2, n - 2)[2]` is a zero object.
(d) The composite `d n ≫ d (n - 1)` is zero.
(e) There is a chain complex in `hC` with objects `X n` and differentials `d n`. The additive
structure on `hC` only serves to speak of the zero map. Zero maps in a category are unique, so its
choice does not matter. -/
@[expose] public def HASpec.gapChainComplex : Prop :=
  let Pairs (I : Type u) [LinearOrder I] : Type u := {p : I × I // p.1 ≤ p.2}
  let corners {I : Type u} [LinearOrder I] {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
      SquarePoset.{u} →o Pairs I :=
    { toFun p := ⟨(if p.down.2 = 0 then i else j, if p.down.1 = 0 then j else k), by
        dsimp only; split_ifs <;> order⟩
      monotone' := by
        rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
        dsimp only at ha hb
        refine ⟨?_, ?_⟩ <;> dsimp only <;> split_ifs <;> first | order | (exfalso; omega) }
  let square {I : Type u} [LinearOrder I] {C : SSet.{u}} (F : nerve (Pairs I) ⟶ C) {i j k : I}
      (hij : i ≤ j) (hjk : j ≤ k) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    squareIsoNerve.hom ≫ nerveMap (corners hij hjk).monotone.functor ≫ F
  let Complex {I : Type u} [LinearOrder I] {C : SSet.{u}} (F : nerve (Pairs I) ⟶ C) : Prop :=
    (∀ i : I, IsZero C (F.app _ (nerveEquiv.symm ⟨(i, i), le_rfl⟩))) ∧
      ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (square F hij hjk)
  ∀ (C : SSet.{u}) [C.Quasicategory],
    let Square := (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C
    let vertex (τ : Square) (i j : Fin 2) : C _⦋0⦌ := τ.app (op ⦋0⦌) (squareShapeVertex i j)
    let ZeroCorners (σ : Square) : Prop := IsZero C (vertex σ 1 0) ∧ IsZero C (vertex σ 0 1)
    let Stable : Prop :=
      IsPointed C ∧
      (∀ f : Δ[1] ⟶ C,
        (∃ σ : Square, IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ ∧ squareRightEdge σ = f) ∧
        ∃ σ : Square, IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ ∧ squareTopEdge σ = f) ∧
      ∀ σ : Square, IsZero C (vertex σ 0 1) → (IsPullbackSquare σ ↔ IsPushoutSquare σ)
    let Squares : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
    let at_ (s : C ⟶ Squares) (X : C _⦋0⦌) : Square :=
      (SSet.functionSpaceVertexEquiv _ C).symm (s.app _ X)
    let SuspensionSection (s : C ⟶ Squares) : Prop :=
      s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
        ∀ X, ZeroCorners (at_ s X) ∧ IsPushoutSquare (at_ s X)
    let LoopSection (t : C ⟶ Squares) : Prop :=
      t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
        ∀ X, ZeroCorners (at_ t X) ∧ IsPullbackSquare (at_ t X)
    let hC := C.HomotopyCategory
    let Represents (a : (Δ[1] : SSet.{u}) ⟶ C) {A B : C _⦋0⦌} (f : mk A ⟶ mk B) : Prop :=
      ∃ e : SSet.Edge A B, SSet.yonedaEquiv.symm e.edge = a ∧ homMk e = f
    let Induces (σ τ : Square) (a b : Fin 2) {A B : C _⦋0⦌} (f : mk A ⟶ mk B) : Prop :=
      ∃ N : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ N = σ ∧ SSet.ι₁ ≫ N = τ ∧
        lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫ N = SSet.const (vertex σ a a) ∧
          Represents (lift (SSet.const (squareShapeVertex b b)) (𝟙 _) ≫ N) f
    let Boundary (τ σ : Square) {Z S : C _⦋0⦌} (d : mk Z ⟶ mk S) : Prop :=
      ∃ (P : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (W : C _⦋0⦌) (k : mk Z ⟶ mk W) (θ : mk S ⟶ mk W),
        leftSquareInclusion ≫ P = τ ∧ IsZero C (vertex (rightSquareInclusion ≫ P) 1 0) ∧
          IsPushoutSquare (rightSquareInclusion ≫ P) ∧
            Represents (squareBottomEdge (rightSquareInclusion ≫ P)) k ∧
              Induces σ (outerSquareInclusion ≫ P) 0 1 θ ∧ d ≫ θ = k
    Stable → ∀ s t, SuspensionSection s → LoopSection t →
      let susp : C ⟶ C := s ≫ evalAtVertex (squareShapeVertex 1 1) C
      let loop : C ⟶ C := t ≫ evalAtVertex (squareShapeVertex 0 0) C
      let T : hC ⥤ hC := SSet.mapHomotopyCategory susp
      let L : hC ⥤ hC := SSet.mapHomotopyCategory loop
      let power (G : hC ⥤ hC) (n : ℕ) : hC ⥤ hC :=
        Nat.rec (motive := fun _ ↦ hC ⥤ hC) (𝟭 hC) (fun _ H ↦ G ⋙ H) n
      let shift (n : ℤ) : hC ⥤ hC :=
        match n with
        | .ofNat k => power T k
        | .negSucc k => power L (k + 1)
      ∀ F : nerve (Pairs (ULift.{u} ℤ)) ⟶ C, Complex F →
        let pair (i j : ℤ) (h : i ≤ j) : Pairs (ULift.{u} ℤ) := ⟨(⟨i⟩, ⟨j⟩), h⟩
        let val (i j : ℤ) (h : i ≤ j) : C _⦋0⦌ := F.app _ (nerveEquiv.symm (pair i j h))
        let map {i j i' j' : ℤ} (h : i ≤ j) (h' : i' ≤ j') (hi : i ≤ i') (hj : j ≤ j') :
            mk (val i j h) ⟶ mk (val i' j' h') :=
          homMk ((nerve.edgeMk (homOfLE (show pair i j h ≤ pair i' j' h' from ⟨hi, hj⟩))).map F)
        let sq {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) : Square :=
          square F (i := ⟨i⟩) (j := ⟨j⟩) (k := ⟨k⟩) hij hjk
        (∀ n : ℤ, IsZero C (vertex (sq (sub_one_lt n).le (lt_add_one n).le) 0 1) ∧
          IsPushoutSquare (sq (sub_one_lt n).le (lt_add_one n).le)) ∧
        ∃ (_ : Preadditive hC) (η : 𝟭 hC ≅ T ⋙ L)
          (δ : ∀ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k),
            mk (val j k hjk) ⟶ T.obj (mk (val i j hij))),
          let carry (m : ℤ) : T ⋙ shift m ⟶ shift (m + 1) :=
            match m with
            | .ofNat _ => 𝟙 _
            | .negSucc 0 => η.inv
            | .negSucc (k + 1) => Functor.whiskerRight η.inv (power L (k + 1))
          let X (n : ℤ) : hC := (shift (-n)).obj (mk (val (n - 1) n (sub_one_lt n).le))
          let d (n : ℤ) : X n ⟶ X (n - 1) :=
            (shift (-n)).map (δ (n - 1 - 1) (n - 1) n (sub_one_lt _).le (sub_one_lt n).le) ≫
              (carry (-n)).app _ ≫
                eqToHom (show (shift (-n + 1)).obj _ = (shift (-(n - 1))).obj _ by
                  rw [neg_sub, neg_add_eq_sub])
          (∀ (Y : C _⦋0⦌) (e : mk Y ⟶ L.obj (T.obj (mk Y))),
            Induces (at_ s Y) (at_ t (susp.app _ Y)) 1 0 (B := loop.app _ (susp.app _ Y)) e ↔
              e = η.hom.app (mk Y)) ∧
          (∀ (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k)
              (e : mk (val j k hjk) ⟶ T.obj (mk (val i j hij))),
            Boundary (sq hij hjk) (at_ s (val i j hij)) (S := susp.app _ (val i j hij)) e ↔
              e = δ i j k hij hjk) ∧
          (∀ n : ℤ,
            have h₁ : n - 2 ≤ n - 1 := by lia
            have h₂ : n - 1 ≤ n := by lia
            have h₃ : n ≤ n + 1 := by lia
            δ (n - 1) n (n + 1) h₂ h₃ =
                δ (n - 2) n (n + 1) (h₁.trans h₂) h₃ ≫ T.map (map (h₁.trans h₂) h₂ h₁ le_rfl) ∧
              T.map (map (h₁.trans h₂) h₂ h₁ le_rfl) ≫ T.map (δ (n - 2) (n - 1) n h₁ h₂) =
                T.map (δ (n - 2) (n - 2) n le_rfl (h₁.trans h₂)) ≫
                  T.map (T.map (map le_rfl h₁ le_rfl h₁)) ∧
              Limits.IsZero (T.obj (T.obj (mk (val (n - 2) (n - 2) le_rfl))))) ∧
          (∀ n : ℤ, d n ≫ d (n - 1) = 0) ∧
          ∃ (K : ChainComplex hC ℤ) (e : ∀ n, K.X n ≅ X n),
            ∀ n, K.d n (n - 1) ≫ (e (n - 1)).hom = (e n).hom ≫ d n
