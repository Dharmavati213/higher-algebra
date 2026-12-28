module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset HigherToposTheory MonoidalCategory Opposite
  SimplicialThickening
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.2.22, with the text before it. Let `A` be an abelian category
with enough projective objects and let `Aproj` be the full subcategory of projective objects. The
part `D⁻≥0(A)` of the derived ∞-category is equivalent to the underlying ∞-category of the
simplicial category of simplicial objects of `Aproj`.

The first clause is the text before the proposition. For an additive category `B`, the simplicial
objects of `B` are tensored over finite simplicial sets. `IsTensor X ι` says that `X` is the printed
`[n] ↦ ℤ K_n ⊗ P_n`. The object `X_n` is the direct sum of copies of `P_n`, one for each `x` in
`K_n`, with inclusions `ι n x`, and the operators act on `K` and on `P`. Such an `X` exists. The
simplicial category of simplicial objects is Mathlib's instance. Its mapping spaces have the printed
property: maps from `K` to `Map(P, P')` correspond to maps from `ℤ K ⊗ P` to `P'`. The bijection `Λ`
is given by a formula. On the summand of `x` the map `Λ φ` is the component of the simplex `φ x` at
the identity of `[n]`. The simplicial set `K` only needs finitely many simplices in each dimension.

The derived ∞-category is Definition 1.3.2.7, with the same text for `Map`, `d`, `comp`, `IsSub`,
`Fam`, `Eqn`, `op`, `NerveData` and `ChMinus`. So `N` with `NerveData ChMinus N` is the differential
graded nerve of the right bounded complexes in `Aproj`. By Definition 1.3.2.7 it exists and is
unique. `geZero` consists of the complexes whose homology in `A` vanishes in negative degrees, and
`fullSubcategory N geZero` is `D⁻≥0(A)`, as in Proposition 1.3.2.19.

The simplicial category of complexes in degrees `≥ 0` and the simplicial functor `F` with the
underlying functor `DK` are given for `Aproj` as in Proposition 1.3.2.23, with the same text.
`IsSimplicial S θ` is Construction 1.3.1.13. `IsDK S θ φ` is the formula for the map on mapping
spaces, which comes from the Alexander–Whitney map. By Proposition 1.3.2.23 there is exactly one
such `φ`. The statement claims that every such `φ` respects the identities, `h₁`, and the
composition, `h₂`. These two facts make `F` a simplicial functor.

`IsComparison Φ` says that `Φ` is the comparison map of Construction 1.3.1.16, from the homotopy
coherent nerve to the differential graded nerve. It keeps the complexes, and its elements `f_I` are
the sums of `sign(σ) [G(τ_{I,σ})]` over all permutations `σ`. Here `chain s` is the printed `[s]`,
and `τ c σ` is the printed `τ_{I,σ}`, written as in Proposition 1.3.1.17. A complex in degrees `≥ 0`
is right bounded and its homology vanishes in negative degrees, so `Φ` lands in `D⁻≥0(A)`.

The underlying ∞-category of a simplicial category is its homotopy coherent nerve if all mapping
spaces are Kan complexes. In general one first replaces the mapping spaces by Kan complexes. Here no
replacement is needed, because the mapping spaces are simplicial abelian groups. The second claim
below states that they are Kan complexes. So the underlying ∞-category is
`SimplicialNerve (SimplicialObject Aproj)`.

The claims of the main clause are as follows.
* The simplicial category of complexes and the maps `φ` exist. All such maps `φ` respect identities
  and composition, so the simplicial functor `F` exists. The other claims are about this `F`.
* The mapping spaces of the simplicial objects of `Aproj` are Kan complexes, and the homotopy
  coherent nerve and `D⁻≥0(A)` are ∞-categories.
* There is exactly one comparison map `Φ` to `D⁻≥0(A)`, and it is an equivalence of ∞-categories.
  Hence every object of `D⁻≥0(A)` is equivalent to a complex in degrees `≥ 0`.
* The map of homotopy coherent nerves induced by `F` is an equivalence of ∞-categories.
* There is an equivalence `E` from `D⁻≥0(A)` to the underlying ∞-category of the simplicial objects
  of `Aproj` whose restriction along `Φ` is homotopic to the map induced by `F`. So on complexes in
  degrees `≥ 0` it is the Dold–Kan functor, and on mapping spaces it is given by the
  Alexander–Whitney map. This `E` is unique up to homotopy.

The source only says that the two ∞-categories are equivalent. Its proof uses these maps, and the
last claim names the equivalence. Equivalences of ∞-categories are the library's
`SSet.categoricalEquivalences`. `AreHomotopic` says that two functors are equivalent as objects of
the ∞-category of functors. -/
def connectiveDerivedSimplicial : Prop :=
  (∀ (B : Type u) [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B] (K : SSet.{v})
    [∀ n, Finite (K _⦋n⦌)] (P : SimplicialObject B),
    let IsTensor (X : SimplicialObject B) (ι : ∀ n : ℕ, K _⦋n⦌ → (P _⦋n⦌ ⟶ X _⦋n⦌)) : Prop :=
      (∀ n : ℕ, Nonempty (IsColimit (Cofan.mk (X _⦋n⦌) (ι n)))) ∧
      ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (x : K _⦋n⦌),
        P.map α.op ≫ ι m (K.map α.op x) = ι n x ≫ X.map α.op
    (∃ X ι, IsTensor X ι) ∧
    ∀ X ι, IsTensor X ι → ∀ P' : SimplicialObject B,
      ∃ Λ : (K ⟶ (P ⟶[SSet.{v}] P')) ≃ (X ⟶ P'), ∀ (φ : K ⟶ (P ⟶[SSet.{v}] P')) (n : ℕ)
        (x : K _⦋n⦌), ι n x ≫ (Λ φ).app (op ⦋n⦌) = (φ.app (op ⦋n⦌) x).app (op ⦋n⦌) (𝟙 _)) ∧
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [EnoughProjectives A],
    have : (isProjective A).IsClosedUnderFiniteCoproducts := ⟨fun J _ => ⟨by
      rintro Y ⟨p⟩
      have h (j : J) : Projective (p.diag.obj ⟨j⟩) := p.prop_diag_obj _
      exact ⟨fun q i _ => ⟨p.isColimit.desc (.mk _ (Discrete.natTrans fun ⟨j⟩ =>
        (Projective.factorThru (p.ι.app ⟨j⟩ ≫ q) i :))), p.isColimit.hom_ext fun ⟨j⟩ => by
          rw [← Category.assoc, p.isColimit.fac]
          exact Projective.factorThru_comp _ _⟩⟩⟩⟩
    let Map {B : Type u} [Category.{v} B] [Preadditive B] (M N : ChainComplex B ℤ) (p : ℤ) :
        Type v := ∀ k : ℤ, M.X k ⟶ N.X (k + p)
    let d {B : Type u} [Category.{v} B] [Preadditive B] {M N : ChainComplex B ℤ} {p q : ℤ}
        (h : p = q + 1) (f : Map M N p) : Map M N q := fun k => f k ≫ N.d (k + p) (k + q) -
      p.negOnePow • M.d k (k - 1) ≫ f (k - 1) ≫ (N.XIsoOfEq (by lia)).hom
    let comp {B : Type u} [Category.{v} B] [Preadditive B] {M N P : ChainComplex B ℤ} {p q r : ℤ}
        (h : p + q = r) (g : Map N P p) (f : Map M N q) : Map M P r :=
      fun k => f k ≫ g (k + q) ≫ (P.XIsoOfEq (by lia)).hom
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam {B : Type u} [Category.{v} B] [Preadditive B] (Q : ObjectProperty (ChainComplex B ℤ))
        (n : ℕ) : Type (max u v) :=
      Σ M : Fin (n + 1) → Q.FullSubcategory, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)}
        {m : ℤ}, IsSub I a b m → ∀ k : ℤ, (M a).obj.X k ⟶ (M b).obj.X (k + m)
    let Eqn {B : Type u} [Category.{v} B] [Preadditive B] {Q : ObjectProperty (ChainComplex B ℤ)}
        {n : ℕ} (x : Fam Q n) : Prop :=
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m) (k : ℤ),
        d (by lia : m = m - 1 + 1) (x.2 I h) k =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #(I.filter (i.1 < ·)) •
            (x.2 (I.erase i) (by grind : IsSub _ a b (m - 1)) k -
              comp (by
                  grind [card_union_add_card_inter,
                    show I.filter (i.1 ≤ ·) ∪ I.filter (· ≤ i.1) = I by grind,
                    show I.filter (i.1 ≤ ·) ∩ I.filter (· ≤ i.1) = {i.1} by grind] :
                  (#(I.filter (i.1 ≤ ·)) - 2 : ℤ) + (#(I.filter (· ≤ i.1)) - 2) = m - 1)
                (x.2 (I.filter (i.1 ≤ ·)) (by grind : IsSub _ i b _))
                (x.2 (I.filter (· ≤ i.1)) (by grind : IsSub _ a i _)) k)
    let op {B : Type u} [Category.{v} B] [Preadditive B] {Q : ObjectProperty (ChainComplex B ℤ)}
        {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (x : Fam Q n) : Fam Q m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then fun k =>
          eqToHom (by simp only [hJ.2, show q = 0 by grind, add_zero])
        else 0⟩
    let NerveData {B : Type u} [Category.{v} B] [Preadditive B]
        (Q : ObjectProperty (ChainComplex B ℤ)) (N : SSet.{max u v}) : Type (max u v) :=
      {e : ∀ n : ℕ, N _⦋n⦌ ≃ {x : Fam Q n // Eqn x} //
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : N _⦋n⦌),
          (e m (N.map α.op s)).1 = op α.toOrderHom (e n s).1}
    let ChMinus : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ) := fun M =>
      ∀ᶠ n : ℤ in Filter.atBot, IsZero (M.X n)
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    let ChGeZero : ObjectProperty (ChainComplex (isProjective A).FullSubcategory ℤ) := fun M =>
      ∀ n < 0, IsZero (M.X n)
    let res : ChGeZero.FullSubcategory ⥤
        ChainComplex (isProjective A).FullSubcategory ℕ :=
      { obj := fun M =>
          { X := fun n => M.obj.X n
            d := fun i j => M.obj.d i j
            shape := fun i j h => M.obj.shape _ _ fun h' => h (by simp at h' ⊢; lia)
            d_comp_d' := fun i j k _ _ => M.obj.d_comp_d _ _ _ }
        map := fun f => { f := fun n => f.hom.f n, comm' := fun i j _ => f.hom.comm _ _ } }
    let DK : ChGeZero.FullSubcategory ⥤ SimplicialObject (isProjective A).FullSubcategory :=
      res ⋙ AlgebraicTopology.DoldKan.Γ₀
    let proj (M : ChGeZero.FullSubcategory) (n : ℕ) : (DK.obj M) _⦋n⦌ ⟶ M.obj.X n :=
      (AlgebraicTopology.DoldKan.Γ₀.splitting (res.obj M)).πSummand
        (SimplicialObject.Splitting.IndexSet.id (.op ⦋n⦌))
    let front {n : ℕ} (p : Fin (n + 1)) : ⦋p⦌ ⟶ ⦋n⦌ := SimplexCategory.subinterval 0 p (by lia)
    let back {n : ℕ} (p : Fin (n + 1)) : ⦋n - p⦌ ⟶ ⦋n⦌ :=
      SimplexCategory.subinterval p (n - p) (by lia)
    let U : ChainComplex AddCommGrpCat.{v} ℕ ⥤ SSet.{v} := AlgebraicTopology.DoldKan.Γ₀ ⋙
      (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})
    let top {T : ChainComplex AddCommGrpCat.{v} ℕ} {n : ℕ} (s : (U.obj T) _⦋n⦌) : T.X n :=
      (AlgebraicTopology.DoldKan.Γ₀.splitting T).πSummand
        (SimplicialObject.Splitting.IndexSet.id (.op ⦋n⦌)) s
    let IsTrunc {M N : ChainComplex (isProjective A).FullSubcategory ℤ}
        (T : ChainComplex AddCommGrpCat.{v} ℕ)
        (i : ∀ n : ℕ, T.X n →+ Map M N n) : Prop :=
      (∀ (n : ℕ) (x : T.X (n + 1)),
        i n (T.d (n + 1) n x) = d (by lia : ((n + 1 : ℕ) : ℤ) = n + 1) (i (n + 1) x)) ∧
      (∀ n : ℕ, 0 < n → Function.Bijective (i n)) ∧
      Function.Injective (i 0) ∧
      ∀ y : Map M N (0 : ℕ), (∃ x, i 0 x = y) ↔ d (by lia : ((0 : ℕ) : ℤ) = -1 + 1) y = 0
    ∀ (T : ChGeZero.FullSubcategory → ChGeZero.FullSubcategory → ChainComplex AddCommGrpCat.{v} ℕ)
      (i : ∀ (M N : ChGeZero.FullSubcategory) (n : ℕ), (T M N).X n →+ Map M.obj N.obj n),
      (∀ M N, IsTrunc (T M N) (i M N)) →
      let IsSimplicial (_ : SimplicialCategory ChGeZero.FullSubcategory)
          (θ : ∀ M N : ChGeZero.FullSubcategory, (M ⟶[SSet.{v}] N) ≅ U.obj (T M N)) : Prop :=
        let chain {M N : ChGeZero.FullSubcategory} {n : ℕ} (s : (M ⟶[SSet.{v}] N) _⦋n⦌) :
          Map M.obj N.obj n := i M N n (top ((θ M N).hom.app (.op ⦋n⦌) s))
        (∀ (M N : ChGeZero.FullSubcategory) (f : M ⟶ N) (z : (𝟙_ SSet.{v}) _⦋0⦌) (k : ℤ),
          chain ((eHomEquiv SSet.{v} f).app (.op ⦋0⦌) z) k =
            f.hom.f k ≫ (N.obj.XIsoOfEq (by simp)).hom) ∧
        ∀ (M N P : ChGeZero.FullSubcategory) (n : ℕ) (f : (M ⟶[SSet.{v}] N) _⦋n⦌)
          (g : (N ⟶[SSet.{v}] P) _⦋n⦌),
          chain ((eComp SSet.{v} M N P).app (.op ⦋n⦌) (f, g)) =
            ∑ p : Fin (n + 1), comp (by lia : ((p : ℕ) : ℤ) + (n - p : ℕ) = n)
              (chain ((N ⟶[SSet.{v}] P).map (front p).op g))
              (chain ((M ⟶[SSet.{v}] N).map (back p).op f))
      let IsDK (_ : SimplicialCategory ChGeZero.FullSubcategory)
          (θ : ∀ M N : ChGeZero.FullSubcategory, (M ⟶[SSet.{v}] N) ≅ U.obj (T M N))
          (φ : ∀ M N : ChGeZero.FullSubcategory,
          (M ⟶[SSet.{v}] N) ⟶ (DK.obj M ⟶[SSet.{v}] DK.obj N)) : Prop :=
        ∀ (M N : ChGeZero.FullSubcategory) (n : ℕ) (s : (M ⟶[SSet.{v}] N) _⦋n⦌) (m : ℕ)
          (x : ⦋m⦌ ⟶ ⦋n⦌),
          ((φ M N).app (.op ⦋n⦌) s).app (.op ⦋m⦌) x.op ≫ proj N m =
            ∑ p : Fin (m + 1), (DK.obj M).map (back p).op ≫ proj M (m - p) ≫
              i M N p (top ((θ M N).hom.app (.op ⦋p⦌)
                ((M ⟶[SSet.{v}] N).map (front p ≫ x).op s))) (m - p : ℕ) ≫
              (N.obj.XIsoOfEq (by lia)).hom
      (∃ S θ φ, IsSimplicial S θ ∧ IsDK S θ φ) ∧
      ∀ (S : SimplicialCategory ChGeZero.FullSubcategory)
        (θ : ∀ M N : ChGeZero.FullSubcategory, (M ⟶[SSet.{v}] N) ≅ U.obj (T M N))
        (φ : ∀ M N : ChGeZero.FullSubcategory,
          (M ⟶[SSet.{v}] N) ⟶ (DK.obj M ⟶[SSet.{v}] DK.obj N)),
        IsSimplicial S θ → IsDK S θ φ →
        ∃ (h₁ : ∀ M, eId SSet.{v} M ≫ φ M M = eId SSet.{v} (DK.obj M))
          (h₂ : ∀ M N P, eComp SSet.{v} M N P ≫ φ M P =
            (φ M N ⊗ₘ φ N P) ≫ eComp SSet.{v} (DK.obj M) (DK.obj N) (DK.obj P)),
        let F : EnrichedFunctor SSet.{v} ChGeZero.FullSubcategory
            (SimplicialObject (isProjective A).FullSubcategory) :=
          { obj := DK.obj, map := φ, map_id := h₁, map_comp := h₂ }
        let chain {M N : ChGeZero.FullSubcategory} {n : ℕ} (s : (M ⟶[SSet.{v}] N) _⦋n⦌) :
          Map M.obj N.obj n := i M N n (top ((θ M N).hom.app (.op ⦋n⦌) s))
        let J (n : ℕ) : Type v := ULift.{v} (Fin (n + 1))
        let τ {n m : ℕ} {a b : Fin (n + 1)} (c : Fin m → Fin (n + 1))
            (h : ∀ j, a < c j ∧ c j < b) (hab : a < b) (σ : Equiv.Perm (Fin m)) :
            (mk (⟨a⟩ : J n) ⟶[SSet.{v}] mk (⟨b⟩ : J n)) _⦋m⦌ :=
          ({ obj := fun r =>
                { I := {x | x.down = a ∨ x.down = b ∨ ∃ j, j.castSucc < r ∧ x.down = c (σ j)}
                  left := Or.inl rfl
                  right := Or.inr (Or.inl rfl)
                  left_le := fun x hx => show a ≤ x.down by
                    rcases hx with hx | hx | ⟨j, -, hx⟩ <;> grind
                  le_right := fun x hx => show x.down ≤ b by
                    rcases hx with hx | hx | ⟨j, -, hx⟩ <;> grind }
             map := fun f => ⟨⟨⟨by
                rintro x (h | h | ⟨j, h, h'⟩)
                exacts [Or.inl h, Or.inr (Or.inl h),
                  Or.inr (Or.inr ⟨j, h.trans_le (leOfHom f), h'⟩)]⟩⟩⟩ } :
            ComposableArrows (SimplicialThickening.Path (⟨a⟩ : J n) ⟨b⟩) m)
        ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
          let geZero : ObjectProperty N.HomotopyCategory := fun X => ∃ x : N _⦋0⦌,
            SSet.HomotopyCategory.mk x = X ∧
              ∀ n < 0, IsZero ((incl.obj ((e.1 0 x).1.1 0).obj).homology n)
          let IsComparison (Φ : SimplicialNerve ChGeZero.FullSubcategory ⟶
              (fullSubcategory N geZero : SSet.{max u v})) : Prop :=
            ∀ (n : ℕ) (G : (SimplicialNerve ChGeZero.FullSubcategory) _⦋n⦌),
              let X (j : Fin (n + 1)) : ChGeZero.FullSubcategory := EnrichedFunctor.obj G (mk ⟨j⟩)
              ∃ f : ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ},
                  IsSub I a b m → Map (X a).obj (X b).obj m,
                (e.1 n (Φ.app (.op ⦋n⦌) G).1).1 =
                  ⟨fun j => ⟨(X j).obj, Filter.eventually_atBot.2 ⟨-1, fun k hk =>
                    (X j).property k (by lia)⟩⟩, f⟩ ∧
                ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℕ) (h : IsSub I a b m)
                  (c : Fin m → Fin (n + 1)) (hc : ∀ j, a < c j ∧ c j < b),
                  StrictAnti c → I = {a, b} ∪ univ.image c →
                    f I h = ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) •
                      chain ((EnrichedFunctor.map G (mk ⟨a⟩) (mk ⟨b⟩)).app (.op ⦋m⦌)
                        (τ c hc h.2.2.1 σ))
          (∀ P P' : SimplicialObject (isProjective A).FullSubcategory,
            (P ⟶[SSet.{v}] P').KanComplex) ∧
          (SimplicialNerve (SimplicialObject (isProjective A).FullSubcategory)).Quasicategory ∧
          (fullSubcategory N geZero : SSet.{max u v}).Quasicategory ∧
          (∃! Φ, IsComparison Φ) ∧
          ∀ Φ, IsComparison Φ →
            SSet.categoricalEquivalences Φ ∧
            SSet.categoricalEquivalences (SimplicialNerve.map F) ∧
            ∃ E : (fullSubcategory N geZero : SSet.{max u v}) ⟶
                SimplicialNerve (SimplicialObject (isProjective A).FullSubcategory),
              SSet.categoricalEquivalences E ∧
              AreHomotopic (Φ ≫ E) (SimplicialNerve.map F) ∧
              ∀ E' : (fullSubcategory N geZero : SSet.{max u v}) ⟶
                  SimplicialNerve (SimplicialObject (isProjective A).FullSubcategory),
                AreHomotopic (Φ ≫ E') (SimplicialNerve.map F) → AreHomotopic E' E

end HASpec
