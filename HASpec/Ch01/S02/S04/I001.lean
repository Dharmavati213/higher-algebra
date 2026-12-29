module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.InitialObjects
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.CategoryTheory.Abelian.Basic

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open AlgebraicTopology.DoldKan (Γ₀)
open CartesianMonoidalCategory (lift)
open HigherToposTheory.FullInclusionKanExtension (IsPointwiseLeftKan)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (IsPointed IsZero)
open SSet.HomotopyCategory (mk homMk)
open scoped Simplicial

universe v u

/-- Higher Algebra, Theorem 1.2.4.1 (the ∞-categorical Dold–Kan correspondence, p. 66), with the
text before it. Let `C` be a stable quasicategory. The quasicategory of simplicial objects of `C` is
equivalent to the quasicategory of functors from `ℕ` to `C`, the filtered objects of `C`.

**Notation.** `Stable` lists the three conditions of 1.1.1.9. `N J` is the nerve of a small category
`J`, and `AsSmall` only moves it to the universe `u`. `along G` is the map of nerves given by a
functor `G`. `ob F a` is the value of a diagram `F : N J ⟶ C` at `a`, and `ho F` is the functor from
`J` to the homotopy category `hC` which `F` defines.

**The introduction.**
1. The classical correspondence. For an abelian category `A` the functor `Γ₀` of 1.2.3.5, from chain
   complexes in degrees `≥ 0` to simplicial objects, is an equivalence.
2. The homotopy category of a stable quasicategory is not always abelian. The source says that it is
   not abelian. This is wrong for some `C`, for instance for `C = 0`, so the clause says that there
   is a `C` in every universe for which `hC` is not abelian.
3. The category `hC` is additive. If `i : X ⟶ Y` in `hC` has a left inverse, then `Y` is a direct
   sum of `X` and another object, and `i` is the inclusion of `X`.
4. The functor `Γ₀` for `hC` is an equivalence. The source says that additivity and the property in
   3 suffice for this. The clause states the result for `hC` only. So a simplicial object `X` of `C`
   determines a chain complex `K` in `hC` with `Γ₀ K ≅ ho X`, uniquely up to isomorphism.
5. A filtered object `Y` of `C` determines a chain complex in `hC`, by 1.2.2.4 and 1.2.2.3, and so a
   simplicial object of `hC`. Take a complex `G` in the sense of 1.2.2.2 for the ordered set
   `{-∞} ∪ ℕ`, which is written as `ℕ` with `0` for `-∞` and `n + 1` for `n`. Its restriction to the
   pairs `(-∞, n)` is `Y`, by `column`. The object `layer G n` is `G(n - 1, n)`. It is the cofiber
   of `Y (n - 1) ⟶ Y n` for `n > 0`, because the squares of `G` are pushouts. For `n = 0` it is
   `Y 0`, by `column`. `ComplexOf G K` says that `K` has the objects `layer G n [-n]` and the
   differentials of 1.2.2.3, with the same choices. Here `s` and `t` are functorial choices of
   suspension and loop squares, which exist by the text before 1.1.2.6, `T` and `L` are the shifts
   by `1` and `-1`, and `powL n` is the shift by `-n`. `η` is the map given by a map of squares, and
   `δ n` is the boundary map of the square of `G`, with no other sign. `Induces σ τ a b f` says that
   `f` is the component at the vertex `(b, b)` of a map from the square `σ` to the square `τ` which
   is constant at the vertex `(a, a)`. The clause says that there is a `G` which has a `K`, and that
   `K` and the simplicial object `Γ₀ K` do not depend on the choice of `G` and `K`, up to
   isomorphism.

**The theorem.** The word canonical is made precise as in the printed proof. `Iplus` is the category
of the pairs `(n, [m])` with `-1 ≤ m ≤ n`, a full subcategory of the product of `ℕ` and the opposite
of the augmented simplex category. `I` is the part with `0 ≤ m`. The functor `p` sends `(n, [m])` to
`[m]`, the functor `j` is the inclusion of `I`, and `i` sends `n` to `(n, [-1])`. `FunI` is the full
subcategory of the functors `F` on `I` for which all maps from `F (m, [k])` to `F (n, [k])` are
equivalences. `FunIplus` is the full subcategory of the functors on `Iplus` with restriction in
`FunI` which are left Kan extensions of this restriction. The restrictions along `p`, `j` and `i`
define functors `G`, `G'` and `G''`. All three are equivalences. The relation `DoldKan Φ` says that
`Φ` is the composite of `G`, an inverse of `G'`, and `G''`. The last clauses say that such a `Φ`
exists, that it is an equivalence, and that the `Φ` with this property form exactly one class of
homotopic functors. Another equivalence, for instance the composite of `Φ` with a self-equivalence
of one side which is not homotopic to the identity, does not have this property. The last clause
computes `Φ` on objects. If `F` on `Iplus` is a left Kan extension of the composite of `p` and `X`,
then `Φ X` is the restriction of `F` along `i`. -/
@[expose] public def HASpec.infinityDoldKan : Prop :=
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
  (∀ (A : Type u) [Category.{v} A] [Abelian A],
    (Γ₀ : ChainComplex A ℕ ⥤ SimplicialObject A).IsEquivalence) ∧
  (∃ (C : SSet.{u}) (_ : C.Quasicategory), Stable C ∧ IsEmpty (Abelian C.HomotopyCategory)) ∧
  ∀ (C : SSet.{u}) [C.Quasicategory], Stable C →
    let hC := C.HomotopyCategory
    (∃ (_ : Preadditive hC) (_ : HasFiniteBiproducts hC),
      (∀ {X Y : hC} (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X →
        ∃ (X' : hC) (b : BinaryBicone X X') (e : Y ≅ b.pt), Nonempty b.IsBilimit ∧
          i ≫ e.hom = b.inl) ∧
      (Γ₀ : ChainComplex hC ℕ ⥤ SimplicialObject hC).IsEquivalence ∧
      (∀ X : N SimplexCategoryᵒᵖ ⟶ C, ∃ K : ChainComplex hC ℕ, Nonempty (Γ₀.obj K ≅ ho X) ∧
        ∀ K' : ChainComplex hC ℕ, Nonempty (Γ₀.obj K' ≅ ho X) → Nonempty (K ≅ K')) ∧
      -- complexes indexed by the pairs `i ≤ j` of natural numbers
      let Pairs : Type := {p : ℕ × ℕ // p.1 ≤ p.2}
      let pair (i j : ℕ) (h : i ≤ j) : Pairs := ⟨(i, j), h⟩
      let corners {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) : SquarePoset.{u} →o Pairs :=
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
        squareIsoNerve.hom ≫ nerveMap ((corners hij hjk).monotone.functor ⋙ AsSmall.up) ≫ G
      let Complex (G : N Pairs ⟶ C) : Prop :=
        (∀ i, IsZero C (ob G (pair i i le_rfl))) ∧
          ∀ (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k), IsPushoutSquare (gapSquare G hij hjk)
      let column : ℕ ⥤ Pairs := Monotone.functor (f := fun n ↦ pair 0 (n + 1) (Nat.zero_le _))
        fun _ _ h ↦ ⟨le_rfl, Nat.succ_le_succ h⟩
      -- suspensions and loops
      let Squares : SSet.{u} := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
      let square (S : Squares _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
        (SSet.functionSpaceVertexEquiv _ C).symm S
      let ZeroCorners (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
        IsZero C (vertex σ 1 0) ∧ IsZero C (vertex σ 0 1)
      let Induces (σ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (a b : Fin 2) {x y : C _⦋0⦌}
          (f : mk x ⟶ mk y) : Prop :=
        ∃ (M : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (e : SSet.Edge x y),
          SSet.ι₀ ≫ M = σ ∧ SSet.ι₁ ≫ M = τ ∧
          lift (SSet.const (squareShapeVertex a a)) (𝟙 _) ≫ M = SSet.const (vertex σ a a) ∧
          lift (SSet.const (squareShapeVertex b b)) (𝟙 _) ≫ M = SSet.yonedaEquiv.symm e.edge ∧
          homMk e = f
      ∀ s t : C ⟶ Squares,
        s ≫ evalAtVertex (squareShapeVertex 0 0) C = 𝟙 C ∧
          (∀ x, ZeroCorners (square (s.app _ x)) ∧ IsPushoutSquare (square (s.app _ x))) →
        t ≫ evalAtVertex (squareShapeVertex 1 1) C = 𝟙 C ∧
          (∀ x, ZeroCorners (square (t.app _ x)) ∧ IsPullbackSquare (square (t.app _ x))) →
        let susp : C ⟶ C := s ≫ evalAtVertex (squareShapeVertex 1 1) C
        let loop : C ⟶ C := t ≫ evalAtVertex (squareShapeVertex 0 0) C
        let T : hC ⥤ hC := SSet.mapHomotopyCategory susp
        let L : hC ⥤ hC := SSet.mapHomotopyCategory loop
        let powL (n : ℕ) : hC ⥤ hC :=
          Nat.rec (motive := fun _ ↦ hC ⥤ hC) (𝟭 hC) (fun _ H ↦ L ⋙ H) n
        ∃ η : 𝟭 hC ≅ T ⋙ L,
          (∀ (x : C _⦋0⦌) (e : mk x ⟶ L.obj (T.obj (mk x))),
            Induces (square (s.app _ x)) (square (t.app _ (susp.app _ x))) 1 0
              (y := loop.app _ (susp.app _ x)) e ↔ e = η.hom.app (mk x)) ∧
          let layer (G : N Pairs ⟶ C) (n : ℕ) : C _⦋0⦌ := ob G (pair n (n + 1) n.le_succ)
          let ComplexOf (G : N Pairs ⟶ C) (K : ChainComplex hC ℕ) : Prop :=
            ∃ (δ : ∀ n, mk (layer G (n + 1)) ⟶ T.obj (mk (layer G n)))
              (e : ∀ n, K.X n ≅ (powL n).obj (mk (layer G n))),
              (∀ n, Induces (gapSquare G n.le_succ (n + 1).le_succ)
                (square (s.app _ (layer G n))) 0 1 (y := susp.app _ (layer G n)) (δ n)) ∧
              ∀ n, K.d (n + 1) n ≫ (e n).hom = (e (n + 1)).hom ≫
                (powL (n + 1)).map (δ n) ≫ (powL n).map (η.inv.app (mk (layer G n)))
          ∀ Y : N ℕ ⟶ C,
            (∃ G, Complex G ∧ along column ≫ G = Y ∧ ∃ K, ComplexOf G K) ∧
            ∀ G, Complex G → along column ≫ G = Y → ∀ K, ComplexOf G K →
              ∀ G', Complex G' → along column ≫ G' = Y → ∀ K', ComplexOf G' K' →
                Nonempty (K ≅ K') ∧ Nonempty (Γ₀.obj K ≅ Γ₀.obj K')) ∧
    -- the theorem
    let Pos : ObjectProperty (ℕ × SimplexCategoryᵒᵖ) := fun a ↦ a.2.unop.len ≤ a.1
    let Plus : ObjectProperty (ℕ × AugmentedSimplexCategoryᵒᵖ) := fun a ↦
      augmentedSimplexDegree a.2.unop ≤ a.1
    let I : Type := Pos.FullSubcategory
    let Iplus : Type := Plus.FullSubcategory
    let p : I ⥤ SimplexCategoryᵒᵖ := Pos.ι ⋙ CategoryTheory.Prod.snd _ _
    let j : I ⥤ Iplus := Plus.lift (Pos.ι ⋙ (𝟭 ℕ).prod AugmentedSimplexCategory.inclusion.op)
      fun a ↦ Int.ofNat_le.2 a.property
    let i : ℕ ⥤ Iplus := Plus.lift
      (Functor.prod' (𝟭 ℕ)
        ((Functor.const ℕ).obj (op (WithInitial.star : AugmentedSimplexCategory))))
      fun n ↦ (by lia : (-1 : ℤ) ≤ n)
    let LeftKan {J : Type} [SmallCategory J] (P : ObjectProperty J) (F : N J ⟶ C) : Prop :=
      IsPointwiseLeftKan
        (fun x : (N J).HomotopyCategory ↦
          P (AsSmall.down.obj ((SSet.HomotopyCategory.objEquiv x).obj 0))) F
    let Constant (F : N I ⟶ C) : Prop :=
      ∀ (k m n : ℕ) (hkm : k ≤ m) (hmn : m ≤ n),
        IsIso ((ho F).map (ObjectProperty.homMk (homOfLE hmn, 𝟙 (op ⦋k⦌)) :
          (⟨(m, op ⦋k⦌), hkm⟩ : I) ⟶ ⟨(n, op ⦋k⦌), hkm.trans hmn⟩))
    let Fun (J : Type) [SmallCategory J] : SSet.{u} := (ihom (N J)).obj C
    let restrict {J K : Type} [SmallCategory J] [SmallCategory K] (G : J ⥤ K) : Fun K ⟶ Fun J :=
      (MonoidalClosed.pre (along G)).app C
    let FunI : (Fun I).Subcomplex := fullSubcategory (Fun I) fun F ↦
      Constant ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv F))
    let FunIplus : (Fun Iplus).Subcomplex := fullSubcategory (Fun Iplus) fun F ↦
      let Fplus := (SSet.functionSpaceVertexEquiv _ C).symm (SSet.HomotopyCategory.objEquiv F)
      Constant (along j ≫ Fplus) ∧ LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.obj.2.unop) Fplus
    let G'' : (FunIplus : SSet.{u}) ⟶ Fun ℕ := FunIplus.ι ≫ restrict i
    ∃ (G : Fun SimplexCategoryᵒᵖ ⟶ (FunI : SSet.{u}))
      (G' : (FunIplus : SSet.{u}) ⟶ (FunI : SSet.{u})),
      G ≫ FunI.ι = restrict p ∧ G' ≫ FunI.ι = FunIplus.ι ≫ restrict j ∧
      SSet.categoricalEquivalences G ∧ SSet.categoricalEquivalences G' ∧
      SSet.categoricalEquivalences G'' ∧
      let DoldKan (Φ : Fun SimplexCategoryᵒᵖ ⟶ Fun ℕ) : Prop :=
        ∃ E : Fun SimplexCategoryᵒᵖ ⟶ (FunIplus : SSet.{u}),
          AreHomotopic (E ≫ G') G ∧ AreHomotopic (E ≫ G'') Φ
      (∃ Φ, DoldKan Φ) ∧
      (∀ Φ, DoldKan Φ → SSet.categoricalEquivalences Φ) ∧
      (∀ Φ Φ', DoldKan Φ → (DoldKan Φ' ↔ AreHomotopic Φ Φ')) ∧
      ∀ Φ, DoldKan Φ → ∀ (X : N SimplexCategoryᵒᵖ ⟶ C) (F : N Iplus ⟶ C),
        along j ≫ F = along p ≫ X → LeftKan (fun a ↦ 0 ≤ augmentedSimplexDegree a.obj.2.unop) F →
          AreHomotopic (along i ≫ F) ((SSet.functionSpaceVertexEquiv _ C).symm
            (Φ.app _ (SSet.functionSpaceVertexEquiv _ C X)))
