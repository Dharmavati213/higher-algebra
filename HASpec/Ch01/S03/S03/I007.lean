module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.NerveReconstruction
public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory MonoidalClosed HigherToposTheory
open CartesianMonoidalCategory (snd lift)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.3.7 (p. 99). Let `C` be a stable ∞-category with a left
complete t-structure. Suppose that the homotopy category of its heart has enough projective objects,
and call this abelian category `A`. There is an essentially unique t-exact functor `F` from `D⁻(A)`
to `C` that extends the inclusion of the heart. The following are equivalent.
(i) `F` is fully faithful.
(ii) If `X` and `Y` are in `A` and `X` is projective, then `Extⁿ(X, Y)` in `C` vanishes for `n > 0`.
(iii) If `X` and `Y` are in `A` and `X` is projective, then there is a monomorphism from `Y` to an
object `Z` of `A` such that `Extⁿ(X, Z)` in `C` vanishes for `n > 0`.
If they hold, the essential image of `F` is the union of the classes `C≥-n`.

**The category `A`.** The statement allows any abelian category `A` with enough projective objects
and an equivalence `i` from `A` to the homotopy category of the heart. The printed case is that `A`
is this homotopy category and `i` is the identity. It is abelian by Remark 1.2.1.12. `C` has the
universe level of `D⁻(A)`, the larger of the two levels of `A`. Other `A` are allowed because an
equivalent category can have a smaller level for its objects or for its morphisms. The composite of
`i` with the inclusion of the heart is the printed `f`. In (ii) and (iii), `inC X` is the object
`f(X)`.

**The derived ∞-category.** The derived ∞-category is Definition 1.3.2.7, with the same text for
`Map`, `d`, `comp`, `IsSub`, `Fam`, `Eqn`, `op`, `NerveData` and `ChMinus`. So `N` with
`NerveData ChMinus N` is the differential graded nerve of the right bounded complexes in `Aproj`,
the full subcategory of projective objects. By Definition 1.3.2.7 there is such an `N`, and it is
unique up to isomorphism. `geZero` and `leZero` are the two halves of its t-structure from
Proposition 1.3.2.19, the complexes with no homology in negative degrees and those with no homology
in positive degrees. The functor `H` with `IsH0 H` is the zeroth homology, as a functor from the
homotopy category of `N` to `A`. It sends the class of an edge with chain map `f` to `H₀(f)`. The
equality of `mk₁` also fixes the values on objects. There is exactly one such `H`, by the first
clause of 1.3.3.2, and on the heart it is the equivalence of Proposition 1.3.2.19. This is how `A`
is viewed as the heart of `D⁻(A)`.

**The extension.** `functors` is the full subcategory of `Fun(N, C)` on the t-exact functors. A
functor is t-exact if it is left and right t-exact in the sense of Definition 1.3.3.1. So it is
exact, and it maps `≥0` to `≥0` and `≤0` to `≤0`. `Extends F` is the type of isomorphisms
`F(Y) ≅ f(H₀(Y))`, natural in `Y` in the heart of `D⁻(A)`. They are isomorphisms of functors with
values in the homotopy category of `C`. Both functors have values in the heart, and the heart is
equivalent to the nerve of its homotopy category by Remark 1.2.1.12, so this loses nothing. The
first part has three clauses.
* `functors` is equivalent to the nerve of its homotopy category. So it is enough to state
  uniqueness in the homotopy category.
* An extension exists.
* Between two extensions there is exactly one isomorphism that is compatible with the given
  isomorphisms to `f(H₀(Y))`.
The source does not say what essentially unique means. This is the statement that the extensions,
with their isomorphisms, form a contractible space.

**The conditions.** They are stated for every extension `F`. Fully faithful is the HTT library's
notion, HTT Definition 1.2.10.1. As in 1.1.2.17, `Extⁿ(X, Y)` is the set of maps from `X[-n]` to `Y`
in the homotopy category of `C`. The object `X[-n]` is the term `s (-n)` of a family of successive
suspensions with `s 0 = X`. The group vanishes when it has only one element. `ExtVanishes` asks this
for every such family. Any two are isomorphic. The number `n` is a positive integer. As printed, the
monomorphism in (iii) may depend on `X`. In the last clause `shift P (-n)` is `C≥-n`.

`IsTStructure P Q` says that `P` and `Q` are the classes `C≥0` and `C≤0` of a t-structure on `C`.
This is Definition 1.2.1.4, written directly on `C`. `Stable` lists the conditions of Definition
1.1.1.9, and `Exact` is the condition in the text before 1.1.4.1. `heart P Q` is the full
subcategory on the objects in both classes. `LeftComplete Q` is the definition in the text before
Remark 1.2.1.18. A canonical functor from `C` to its left completion is an equivalence. The left
completion `completion Q` and `Canonical` are those of Proposition 1.2.1.17.

In the printed proof the third term of the truncation sequence of `X` is said to lie in `C≥2`. It
lies in `D⁻(A)≥2`. Nothing in the statement depends on this. -/
def derivedCategoryRecognition : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] [EnoughProjectives A],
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
      ∀ᶠ n : ℤ in Filter.atBot, Limits.IsZero (M.X n)
    let incl := (isProjective A).ι.mapHomologicalComplex (ComplexShape.down ℤ)
    let vertex {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
        C _⦋0⦌ := σ.app (.op ⦋0⦌) (squareShapeVertex i j)
    let FiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
    let CofiberSequence {C : SSet.{max u v}} (σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C) : Prop :=
      IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
    let Stable (C : SSet.{max u v}) : Prop :=
      IsPointed C ∧
      (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
        ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
        (FiberSequence σ ↔ CofiberSequence σ)
    let Suspension {C : SSet.{max u v}} (x y : C _⦋0⦌) : Prop :=
      ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
        vertex σ 0 0 = x ∧ vertex σ 1 1 = y
    let shift {C : SSet.{max u v}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
        ObjectProperty C.HomotopyCategory := fun X =>
      ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
        P (SSet.HomotopyCategory.mk (s 0)) ∧ SSet.HomotopyCategory.mk (s n) = X
    let IsTStructure {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
      P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
      (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
      (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
      ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧
        vertex σ 1 0 = x ∧ P (SSet.HomotopyCategory.mk (vertex σ 0 0)) ∧
        shift Q (-1) (SSet.HomotopyCategory.mk (vertex σ 1 1))
    let Exact {C D : SSet.{max u v}} (F : C ⟶ D) : Prop :=
      (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (.op ⦋0⦌) x)) ∧
      ∀ σ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
    let Z : SSet.{max u v} := nerve (ULift.{max u v} ℤ)
    let point (n : ℤ) : Z _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)
    let arrow (m n : ℤ) (h : m ≤ n) : (Δ[1] : SSet.{max u v}) ⟶ Z :=
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2 h)))
    let diagram {K C : SSet.{max u v}} (X : ((ihom K).obj C).HomotopyCategory) : K ⟶ C :=
      (SSet.functionSpaceVertexEquiv K C).symm (SSet.HomotopyCategory.objEquiv X)
    let IsTower {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory) (F : Z ⟶ C) : Prop :=
      (∀ n, shift Q (-n) (SSet.HomotopyCategory.mk (F.app (.op ⦋0⦌) (point n)))) ∧
      ∀ (m n : ℤ) (h : m ≤ n), IsLocalizationMorphism (shift Q (-n)) (arrow m n h ≫ F)
    let completion {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory) :
        ((ihom Z).obj C).Subcomplex :=
      fullSubcategory ((ihom Z).obj C) fun X => IsTower Q (diagram X)
    let Canonical {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory)
        (θ : C ⟶ completion Q) : Prop :=
      ∃ η : SSet.Homotopy (snd Z C) (uncurry (θ ≫ (completion Q).ι)), ∀ (n : ℤ) (x : C _⦋0⦌),
        IsLocalizationMorphism (shift Q (-n)) (lift (SSet.const (point n, x)) (𝟙 Δ[1]) ≫ η.h)
    let LeftComplete {C : SSet.{max u v}} (Q : ObjectProperty C.HomotopyCategory) : Prop :=
      ∃ θ : C ⟶ completion Q, Canonical Q θ ∧ SSet.categoricalEquivalences θ
    let heart {C : SSet.{max u v}} (P Q : ObjectProperty C.HomotopyCategory) : C.Subcomplex :=
      fullSubcategory C (P ⊓ Q)
    let ho {C D : SSet.{max u v}} (F : C ⟶ D) : C.HomotopyCategory ⥤ D.HomotopyCategory :=
      SSet.mapHomotopyCategory F
    let ExtVanishes {C : SSet.{max u v}} (n : ℤ) (X Y : C.HomotopyCategory) : Prop :=
      ∀ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) → SSet.HomotopyCategory.mk (s 0) = X →
        Subsingleton (SSet.HomotopyCategory.mk (s (-n)) ⟶ Y)
    ∀ (N : SSet.{max u v}) (e : NerveData ChMinus N),
      let cx {n : ℕ} (s : N _⦋n⦌) (i : Fin (n + 1)) : ChainComplex A ℤ :=
        incl.obj ((e.1 n s).1.1 i).obj
      let geZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n < 0, Limits.IsZero ((cx x 0).homology n)
      let leZero : ObjectProperty N.HomotopyCategory := fun X =>
        ∃ x : N _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧ ∀ n > 0, Limits.IsZero ((cx x 0).homology n)
      let IsMapOf (t : N _⦋1⦌) (f : cx t 0 ⟶ cx t 1) : Prop :=
        ∀ k : ℤ, f.f k ≫ ((cx t 1).XIsoOfEq (add_zero k).symm).hom =
          ((e.1 1 t).1.2 univ (by simp [IsSub, Fin.forall_fin_two] : IsSub univ 0 1 0) k).hom
      let IsH0 (H : N.HomotopyCategory ⥤ A) : Prop :=
        ∀ (x y : N _⦋0⦌) (t : SSet.Edge x y), ∃ f : cx t.edge 0 ⟶ cx t.edge 1, IsMapOf t.edge f ∧
          ComposableArrows.mk₁ (H.map (SSet.HomotopyCategory.homMk t)) =
            ComposableArrows.mk₁ (HomologicalComplex.homologyMap f 0)
      ∀ H, IsH0 H →
      ∀ (C : SSet.{max u v}) [C.Quasicategory] (P Q : ObjectProperty C.HomotopyCategory), Stable C →
        IsTStructure P Q → LeftComplete Q →
        ∀ i : A ≌ (heart P Q : SSet.{max u v}).HomotopyCategory,
        let TExact (F : N ⟶ C) : Prop :=
          Exact F ∧ ∀ X, (geZero X → P ((ho F).obj X)) ∧ (leZero X → Q ((ho F).obj X))
        let functors : ((ihom N).obj C).Subcomplex :=
          fullSubcategory ((ihom N).obj C) fun X => TExact (diagram X)
        let restrict : (functors : SSet.{max u v}).HomotopyCategory ⥤
            (heart geZero leZero : SSet.{max u v}).HomotopyCategory ⥤ C.HomotopyCategory :=
          ho functors.ι ⋙ SSet.homotopyCategoryFunctionSpaceComparison N C ⋙
            (Functor.whiskeringLeft _ _ _).obj (ho (heart geZero leZero).ι)
        let Extends (F : (functors : SSet.{max u v}).HomotopyCategory) : Type (max u v) :=
          restrict.obj F ≅ ho (heart geZero leZero).ι ⋙ H ⋙ i.functor ⋙ ho (heart P Q).ι
        let inC (X : A) : C.HomotopyCategory := (ho (heart P Q).ι).obj (i.functor.obj X)
        SSet.categoricalEquivalences
          (homotopyCategoryNerveComparison (functors : SSet.{max u v})) ∧
        (∃ F, Nonempty (Extends F)) ∧
        (∀ F F' (α : Extends F) (α' : Extends F'),
          ∃! β : F ≅ F', restrict.map β.hom ≫ α'.hom = α.hom) ∧
        ∀ F, Nonempty (Extends F) →
          let F₀ : N ⟶ C := diagram ((ho functors.ι).obj F)
          [SimplicialMap.IsFullyFaithful F₀,
            ∀ X Y : A, Projective X → ∀ n > 0, ExtVanishes n (inC X) (inC Y),
            ∀ X Y : A, Projective X → ∃ (Z : A) (m : Y ⟶ Z), Mono m ∧
              ∀ n > 0, ExtVanishes n (inC X) (inC Z)].TFAE ∧
          (SimplicialMap.IsFullyFaithful F₀ →
            ∀ Y, (ho F₀).essImage Y ↔ ∃ n : ℤ, shift P (-n) Y)

end HASpec
