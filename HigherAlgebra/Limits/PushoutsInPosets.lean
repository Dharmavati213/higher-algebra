module

public import HigherToposTheory.Chapter6.SquareShapeCharts
public import HigherToposTheory.Chapter7.PosetConeCofinality

/-!
# Colimits over partially ordered sets that are pushouts

Let `P` be a partially ordered set, let `u` and `v` be elements with least upper bound `w`, and let
`t` be a lower bound of `u` and `v`. Let `Q` be a condition that holds for an element `x ≥ t`
exactly when `u ≤ x` or `v ≤ x`. Then the value at `t` of a diagram on the opposite of `P` is the
colimit over the elements `x ≥ t` with `Q x` if and only if the square on `w`, `u`, `v` and `t` is a
pushout (`isColimitDiagram_posetCocone_iff_isPushoutSquare`). The reason is that the inclusion of
the three elements `w`, `u` and `v` is cofinal.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite HigherToposTheory SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherAlgebra.Limits

/-- A functor `G` between thin categories has a cofinal nerve if for every `d` there is a least
object `a` with a map from `d` to `G a`. -/
theorem isCofinal_nerveMap_of_exists_least {A B : Type u} [SmallCategory A] [SmallCategory B]
    [Quiver.IsThin A] [Quiver.IsThin B] (G : A ⥤ B)
    (h : ∀ d, ∃ a, Nonempty (d ⟶ G.obj a) ∧
      ∀ b, Nonempty (d ⟶ G.obj b) → Nonempty (a ⟶ b)) : IsCofinal (nerveMap G) := by
  refine (isCofinal_nerveMap_iff G).2 fun d ↦ ?_
  obtain ⟨a, ⟨f⟩, ha⟩ := h d
  exact isWeaklyContractible_nerve_of_isInitial (c := StructuredArrow.mk f)
    (IsInitial.ofUniqueHom (fun s ↦ StructuredArrow.homMk (ha s.right ⟨s.hom⟩).some
      (Subsingleton.elim _ _)) fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))

variable {P : Type u} [PartialOrder P] {Q : P → Prop} {w u v t : P}

private def span (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v) (hQu : Q u) (hQv : Q v)
    (hQw : Q w) : SpanPoset.{u} ⥤ (posetSubAbove Q t)ᵒᵖ where
  obj p :=
    match hp : p.down.1 with
    | (0, 0) => op ⟨w, htu.trans hu, hQw⟩
    | (1, 0) => op ⟨u, htu, hQu⟩
    | (0, 1) => op ⟨v, htv, hQv⟩
    | (1, 1) => (p.down.2 hp).elim
  map {p q} f := (homOfLE (by
    obtain ⟨⟨⟨a, b⟩, hp⟩⟩ := p
    obtain ⟨⟨⟨c, d⟩, hq⟩⟩ := q
    have hle : (a, b) ≤ (c, d) := ULift.up_le.1 (leOfHom f)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact (hp rfl).elim
      | exact (hq rfl).elim
      | exact le_rfl
      | exact hu
      | exact hv
      | exact absurd hle (by decide))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem span_cases (a : SpanPoset.{u}) : a = ⟨⟨(0, 0), by decide⟩⟩ ∨
    a = ⟨⟨(1, 0), by decide⟩⟩ ∨ a = ⟨⟨(0, 1), by decide⟩⟩ := by
  obtain ⟨⟨⟨a, b⟩, h⟩⟩ := a
  fin_cases a <;> fin_cases b
  exacts [.inl rfl, .inr (.inr rfl), .inr (.inl rfl), (h rfl).elim]

private theorem isCofinal_span (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v) (hQu : Q u)
    (hQv : Q v) (hQw : Q w) (hw : ∀ x, u ≤ x → v ≤ x → w ≤ x)
    (hQ : ∀ x, t ≤ x → Q x → u ≤ x ∨ v ≤ x) :
    IsCofinal (nerveMap (span hu hv htu htv hQu hQv hQw)) := by
  refine isCofinal_nerveMap_of_exists_least _ fun d ↦ ?_
  have mk (a) (h : ((span hu hv htu htv hQu hQv hQw).obj a).unop.1 ≤ d.unop.1) :
      Nonempty (d ⟶ (span hu hv htu htv hQu hQv hQw).obj a) := ⟨Quiver.Hom.op (homOfLE h)⟩
  by_cases hwd : w ≤ d.unop.1
  · refine ⟨⟨⟨(0, 0), by decide⟩⟩, mk _ hwd, fun b _ ↦ ⟨homOfLE ?_⟩⟩
    rcases span_cases b with rfl | rfl | rfl <;> exact (show (_ : Fin 2 × Fin 2) ≤ _ by decide)
  · have not_both (h₁ : u ≤ d.unop.1) (h₂ : v ≤ d.unop.1) : False := hwd (hw _ h₁ h₂)
    rcases hQ _ d.unop.2.1 d.unop.2.2 with h | h
    · refine ⟨⟨⟨(1, 0), by decide⟩⟩, mk _ h, fun b ⟨g⟩ ↦ ?_⟩
      have hb := leOfHom g.unop
      rcases span_cases b with rfl | rfl | rfl
      exacts [absurd hb hwd, ⟨𝟙 _⟩, (not_both h hb).elim]
    · refine ⟨⟨⟨(0, 1), by decide⟩⟩, mk _ h, fun b ⟨g⟩ ↦ ?_⟩
      have hb := leOfHom g.unop
      rcases span_cases b with rfl | rfl | rfl
      exacts [absurd hb hwd, (not_both hb h).elim, ⟨𝟙 _⟩]

private theorem hom_ext_of_isThin {A : Type u} [SmallCategory A] [Quiver.IsThin A] {X : SSet.{u}}
    {f g : X ⟶ nerve A} (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  let i' : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ i
  exact congrArg (fun q : ComposableArrows A 0 ↦ q.obj 0)
    ((ConcreteCategory.congr_hom (f.naturality i'.op) x).symm.trans
      ((h _).trans (ConcreteCategory.congr_hom (g.naturality i'.op) x)))

private theorem comp_squareIsoNerve_inv_app {X : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (i j : Fin 2) : (squareIsoNerve.inv ≫ σ).app (op ⦋0⦌) (nerveVertex ⟨(i, j)⟩) =
      σ.app _ (squareShapeVertex i j) := by
  have h : squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex.{u} i j) = nerveVertex ⟨(i, j)⟩ :=
    ComposableArrows.ext₀ rfl
  rw [← h]
  exact congrArg (σ.app (op ⦋0⦌)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app squareIsoNerve.hom_inv_id (op ⦋0⦌)) _)

/-- Let `w` be the least upper bound of `u` and `v`, and let `t` be a lower bound of `u` and `v`.
Let `Q` be a condition that holds for `x ≥ t` exactly when `u ≤ x` or `v ≤ x`. Then the value at `t`
of a diagram is the colimit over the elements `x ≥ t` with `Q x` if and only if the square `σ` on
`w`, `u`, `v` and `t` is a pushout. -/
theorem isColimitDiagram_posetCocone_iff_isPushoutSquare {C : SSet.{u}} [C.Quasicategory]
    (F : nerve Pᵒᵖ ⟶ C) {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ nerve Pᵒᵖ}
    (h₀₀ : σ.app _ (squareShapeVertex 0 0) = posetOpVertex w)
    (h₁₀ : σ.app _ (squareShapeVertex 1 0) = posetOpVertex u)
    (h₀₁ : σ.app _ (squareShapeVertex 0 1) = posetOpVertex v)
    (h₁₁ : σ.app _ (squareShapeVertex 1 1) = posetOpVertex t)
    (hu : u ≤ w) (hv : v ≤ w) (htu : t ≤ u) (htv : t ≤ v)
    (hw : ∀ x, u ≤ x → v ≤ x → w ≤ x) (hQ : ∀ x, t ≤ x → (Q x ↔ u ≤ x ∨ v ≤ x)) :
    IsColimitDiagram (posetCocone Q t ≫ F) ↔ IsPushoutSquare (σ ≫ F) := by
  let G := span hu hv htu htv ((hQ u htu).2 (.inl le_rfl)) ((hQ v htv).2 (.inr le_rfl))
    ((hQ w (htu.trans hu)).2 (.inl hu))
  have hG : IsCofinal (horn20IsoNerveSpan.hom ≫ nerveMap G) := (isCofinal_of_isIso _).comp
    (isCofinal_span _ _ _ _ _ _ _ hw fun x hx ↦ (hQ x hx).1)
  have h₁ : simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom ≫ σ =
        horn20IsoNerveSpan.hom ≫ nerveMap (G ⋙ posetSubAboveIncl Q t) := by
    rw [← squareIsoNerve.hom_inv_id_assoc σ, ← Category.assoc horn20RightConeIsoSquare.hom,
      ← Category.assoc, horn20RightConeIsoSquare_hom_inl, Category.assoc]
    congr 1
    refine hom_ext_of_isThin fun x ↦ ?_
    obtain ⟨x, rfl⟩ := nerveVertex_surjective x
    rcases span_cases x with rfl | rfl | rfl
    · exact (comp_squareIsoNerve_inv_app σ 0 0).trans (h₀₀.trans (ComposableArrows.ext₀ rfl))
    · exact (comp_squareIsoNerve_inv_app σ 1 0).trans (h₁₀.trans (ComposableArrows.ext₀ rfl))
    · exact (comp_squareIsoNerve_inv_app σ 0 1).trans (h₀₁.trans (ComposableArrows.ext₀ rfl))
  have h₂ : simplicialJoinInr (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      horn20RightConeIsoSquare.hom ≫ σ = SSet.const (posetOpVertex t) := by
    rw [← squareIsoNerve.hom_inv_id_assoc σ, ← Category.assoc horn20RightConeIsoSquare.hom,
      ← Category.assoc, horn20RightConeIsoSquare_hom_inr]
    refine hom_ext_of_isThin fun x ↦ ?_
    exact (comp_squareIsoNerve_inv_app σ 1 1).trans (h₁₁.trans (ComposableArrows.ext₀ rfl))
  let φ : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ _ := simplicialJoinBifunctor.map
    ((horn20IsoNerveSpan.hom ≫ nerveMap G) ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have h₁' : simplicialJoinInl _ _ ≫ φ ≫ posetCocone Q t =
      simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ σ := by
    rw [h₁, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, posetCocone_inl,
      Category.assoc]
    rfl
  have h₂' : simplicialJoinInr _ _ ≫ φ ≫ posetCocone Q t =
      simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom ≫ σ := by
    rw [h₂, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, posetCocone_inr]
  have h : φ ≫ posetCocone Q t = horn20RightConeIsoSquare.hom ≫ σ := by
    refine hom_ext_of_isThin fun z ↦ ?_
    rcases simplicialJoin_vertex_mem_range _ _ z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁' (op ⦋0⦌)) x
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂' (op ⦋0⦌)) x
  rw [IsPushoutSquare, ← Category.assoc, ← h, Category.assoc]
  exact isColimitDiagram_restrict_iff hG _

end HigherAlgebra.Limits
