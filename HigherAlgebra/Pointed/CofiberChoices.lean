module

public import HigherAlgebra.Pointed.CofiberSequences
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Choices of cofibers

The cofiber sequences on a given arrow of a quasicategory form an empty or contractible space. If
the quasicategory is pointed, the map to the top edge is a Kan fibration exactly when every arrow
has a cofiber. In that case it is a trivial Kan fibration, and its sections form a contractible
space.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open LeanFormalizations.Quasicategories (IsPointed IsZero IsInitial)
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe u

namespace HigherAlgebra.Pointed

/-- An edge in the arrow category from the identity of an initial vertex to any arrow. -/
private theorem exists_square {C : SSet.{u}} [C.Quasicategory] {z : C _⦋0⦌} (hz : IsInitial C z)
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    ∃ τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      SSet.ι₀ ≫ τ = SSet.const z ∧ SSet.ι₁ ≫ τ = f := by
  let f' := SSet.Edge.mk' (SSet.yonedaEquiv f)
  obtain ⟨e, h1, h2⟩ := hz.exists_hom (C.δ 1 (SSet.yonedaEquiv f))
  let a := SSet.Edge.mk e h1 h2
  let c := SSet.Edge.ofTruncated (a.toTruncated.comp f'.toTruncated)
  let t : SSet.Edge.CompStruct a f' c :=
    SSet.Edge.CompStruct.ofTruncated (a.toTruncated.compStruct f'.toTruncated)
  let s := SSet.Edge.CompStruct.idComp c
  have e1 : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s.simplex
      = SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm t.simplex := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      s.d₁, t.d₁]
  refine ⟨glue _ _ e1, ?_, ?_⟩
  · rw [horizontal0_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
    exact yonedaEquiv_symm_σ_zero z
  · rw [horizontal1_glue, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
    exact Equiv.symm_apply_apply _ _

private theorem whisker_δ_one {C : SSet.{u}} (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ curry τ)
      = SSet.functionSpaceVertexEquiv _ C (SSet.ι₀ ≫ τ) := by
  change _ = SSet.yonedaEquiv
    (curry (CartesianMonoidalCategory.fst _ (Δ[0] : SSet.{u}) ≫ SSet.ι₀ ≫ τ))
  rw [← curry_natural_left, ← Category.assoc (CartesianMonoidalCategory.fst _ _)]
  congr 3
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.stdSimplex.δ_one_eq_const]

private theorem whisker_δ_zero {C : SSet.{u}} (τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ curry τ)
      = SSet.functionSpaceVertexEquiv _ C (SSet.ι₁ ≫ τ) := by
  change _ = SSet.yonedaEquiv
    (curry (CartesianMonoidalCategory.fst _ (Δ[0] : SSet.{u}) ≫ SSet.ι₁ ≫ τ))
  rw [← curry_natural_left, ← Category.assoc (CartesianMonoidalCategory.fst _ _)]
  congr 3
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.stdSimplex.δ_zero_eq_const]

private theorem fib_vertex {X A : SSet.{u}} (θ : X ⟶ A) (v : A _⦋0⦌) :
    Nonempty ((pullback θ (SSet.yonedaEquiv.symm v)) _⦋0⦌) ↔ ∃ y : X _⦋0⦌, θ.app _ y = v := by
  constructor
  · rintro ⟨w⟩
    let g := SSet.yonedaEquiv.symm w
    refine ⟨SSet.yonedaEquiv (g ≫ pullback.fst _ _), ?_⟩
    have h : (g ≫ pullback.fst _ _) ≫ θ = SSet.yonedaEquiv.symm v := by
      rw [Category.assoc, pullback.condition, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (g ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
    rw [← SSet.yonedaEquiv_comp, h, Equiv.apply_symm_apply]
  · rintro ⟨y, hy⟩
    exact ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y) (𝟙 _) (by
      apply SSet.yonedaEquiv.injective
      rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hy]))⟩

private theorem triv_terminal {K : SSet.{u}} (p : K ⟶ Δ[0]) (h : trivialKanFibrations p) :
    trivialKanFibrations (terminal.from K) := by
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have : terminal.from K = p ≫ e.hom := terminal.hom_ext _ _
  rw [this]
  exact trivialKanFibrations.comp_mem _ _ h (trivialKanFibrations.of_isIso _)

private theorem triv_fiber {X A : SSet.{u}} (θ : X ⟶ A) (h : trivialKanFibrations θ)
    (v : Δ[0] ⟶ A) :
    trivialKanFibrations (terminal.from (pullback θ v)) :=
  triv_terminal (pullback.snd θ v) (trivialKanFibrations.pullback_snd _ _ h)

private theorem triv_fiber_sub {X A : SSet.{u}} (D : A.Subcomplex) (θ' : X ⟶ (D : SSet.{u}))
    (h : trivialKanFibrations θ') (v : A _⦋0⦌) (hv : v ∈ D.obj (op ⦋0⦌)) :
    trivialKanFibrations (terminal.from (pullback (θ' ≫ D.ι) (SSet.yonedaEquiv.symm v))) := by
  let v' : (Δ[0] : SSet.{u}) ⟶ (D : SSet.{u}) := SSet.yonedaEquiv.symm ⟨v, hv⟩
  have hv' : SSet.yonedaEquiv.symm v = v' ≫ D.ι := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [hv']
  have sq : IsPullback (pullback.fst (θ' ≫ D.ι) (v' ≫ D.ι))
      (pullback.snd (θ' ≫ D.ι) (v' ≫ D.ι)) θ' v' := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => pullback.lift s.fst s.snd (by
      rw [← Category.assoc, s.condition, Category.assoc])) (by simp) (by simp) ?_⟩⟩
    · rw [← cancel_mono D.ι]; simpa using pullback.condition (f := θ' ≫ D.ι) (g := v' ≫ D.ι)
    · intro s m h1 h2
      apply pullback.hom_ext <;> simp [h1, h2]
  exact triv_terminal _ (trivialKanFibrations.of_isPullback sq h)

private theorem triv_top {X A : SSet.{u}} (D : A.Subcomplex) (θ' : X ⟶ (D : SSet.{u}))
    (h : trivialKanFibrations θ') (hD : D = ⊤) : trivialKanFibrations (θ' ≫ D.ι) := by
  subst hD
  exact trivialKanFibrations.comp_mem _ _ h (trivialKanFibrations.of_isIso _)

private theorem triv_ihom {K X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : trivialKanFibrations p) : trivialKanFibrations ((ihom K).map p) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp ⊢
  intro U V i hi
  let : Mono i := hi
  exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction K) i p).1
    (hp ((tensorLeft K).map i) (inferInstance : Mono ((tensorLeft K).map i)))

variable {C : SSet.{u}} [C.Quasicategory]

/-- Let `C` be pointed. If the top edge map has the right lifting property against horn inclusions,
every arrow has a cofiber. An arrow receives an edge from the constant arrow at a zero vertex, whose
cofiber sequence is constant, and this edge lifts. -/
theorem hasCofiber_of_rlp_topEdge (hC : IsPointed C)
    (h : SSet.modelCategoryQuillen.J.rlp (topEdge C)) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    HasCofiber f := by
  obtain ⟨z, hz⟩ := hC
  obtain ⟨τ, h0, h1⟩ := exists_square hz.1 f
  let σ₀ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := SSet.const z
  have hσ₀ : IsCofiberSequence σ₀ :=
    ⟨by rw [show σ₀.app (op ⦋0⦌) (squareShapeVertex 0 1) = z by simp [σ₀]; rfl]; exact hz,
      isPushoutSquare_of_isEquivalenceEdge_ι _ (isEquivalenceEdge_const z)
        (isEquivalenceEdge_const z)⟩
  let E := cofiberSequences C
  have hm : SSet.functionSpaceVertexEquiv _ C σ₀ ∈ E.obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ _).2 (by
      change IsCofiberSequence
        ((SSet.functionSpaceVertexEquiv _ C).symm (SSet.functionSpaceVertexEquiv _ C σ₀))
      rwa [Equiv.symm_apply_apply])
  let v₀ : (E : SSet.{u}) _⦋0⦌ := ⟨_, hm⟩
  let e₀ : (Δ[0] : SSet.{u}) ⟶ (E : SSet.{u}) := SSet.const v₀
  have ha : SSet.anodyneExtensions (SSet.stdSimplex.δ.{u} (1 : Fin 2)) :=
    LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne
  rw [SSet.anodyneExtensions_eq_llp_rlp] at ha
  have : HasLiftingProperty (SSet.stdSimplex.δ.{u} (1 : Fin 2)) (E.ι ≫ (pre SSet.ι₀).app C) :=
    ha _ h
  have sq : CommSq e₀ (SSet.stdSimplex.δ (1 : Fin 2)) (E.ι ≫ (pre SSet.ι₀).app C) (curry τ) := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [whisker_δ_one, h0, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact SSet.functionSpaceVertexEquiv_pre SSet.ι₀ σ₀⟩
  let y := SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ sq.lift)
  refine ⟨(SSet.functionSpaceVertexEquiv _ C).symm y.1,
    (mem_fullSubcategory_obj_zero _ _).1 y.2, ?_⟩
  apply (SSet.functionSpaceVertexEquiv _ C).injective
  rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, ← h1, ← whisker_δ_zero,
    ← sq.fac_right, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

omit [C.Quasicategory] in
private theorem topEdge_app (y : (cofiberSequences C : SSet.{u}) _⦋0⦌) :
    (topEdge C).app _ y = SSet.functionSpaceVertexEquiv _ C
      (SSet.ι₀ ≫ (SSet.functionSpaceVertexEquiv _ C).symm y.1) := by
  rw [← SSet.functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]; rfl

omit [C.Quasicategory] in
/-- The fiber of the top edge map over an arrow has a vertex exactly when the arrow has a cofiber.
-/
theorem nonempty_fiber_topEdge_iff (f : (Δ[1] : SSet.{u}) ⟶ C) :
    Nonempty ((pullback (topEdge C)
      (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ C f))) _⦋0⦌) ↔ HasCofiber f := by
  rw [fib_vertex]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(SSet.functionSpaceVertexEquiv _ C).symm y.1,
      (mem_fullSubcategory_obj_zero _ _).1 y.2, ?_⟩
    rw [topEdge_app] at hy
    exact (SSet.functionSpaceVertexEquiv _ C).injective hy
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨⟨SSet.functionSpaceVertexEquiv _ C σ, (mem_fullSubcategory_obj_zero _ _).2 (by
      change IsCofiberSequence ((SSet.functionSpaceVertexEquiv _ C).symm
        (SSet.functionSpaceVertexEquiv _ C σ))
      rwa [Equiv.symm_apply_apply])⟩, ?_⟩
    rw [topEdge_app, Equiv.symm_apply_apply]

/-- The cofiber sequences with a given top edge form a contractible Kan complex, if there are any.
The quasicategory is then pointed, because a cofiber sequence contains a zero vertex. -/
theorem trivialKanFibrations_fiber_topEdge {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : HasCofiber f) :
    trivialKanFibrations (terminal.from (pullback (topEdge C)
      (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ C f)))) := by
  have hC : IsPointed C := let ⟨_, hσ, _⟩ := hf; ⟨_, hσ.1⟩
  obtain ⟨θ, hθ, ht⟩ := exists_trivialKanFibrations_topEdge hC
  have hv : SSet.functionSpaceVertexEquiv _ C f ∈ (arrowsWithCofiber C).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ _).2 (by
      change HasCofiber ((SSet.functionSpaceVertexEquiv _ C).symm
        (SSet.functionSpaceVertexEquiv _ C f))
      rwa [Equiv.symm_apply_apply])
  rw [← hθ]
  exact triv_fiber_sub _ θ ht _ hv

/-- In a pointed quasicategory where every arrow has a cofiber, the top edge map is a trivial Kan
fibration. -/
theorem trivialKanFibrations_topEdge (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) : trivialKanFibrations (topEdge C) := by
  obtain ⟨θ, hθ, ht⟩ := exists_trivialKanFibrations_topEdge hC
  rw [← hθ]
  refine triv_top _ θ ht ?_
  ext d x
  exact ⟨fun _ => trivial, fun _ v => h _⟩

/-- In a pointed quasicategory, the top edge map has the right lifting property against horn
inclusions exactly when every arrow has a cofiber. This can fail without a zero vertex, since there
are then no cofiber sequences and the lifting property holds vacuously. -/
theorem rlp_topEdge_iff (hC : IsPointed C) :
    SSet.modelCategoryQuillen.J.rlp (topEdge C) ↔
      ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f :=
  ⟨hasCofiber_of_rlp_topEdge hC, fun h => (SSet.modelCategoryQuillen.fibration_iff _).1
    (fibration_of_trivialKanFibrations (trivialKanFibrations_topEdge hC h))⟩

/-- In a pointed quasicategory where every arrow has a cofiber, the sections of the top edge map
form a contractible Kan complex. -/
theorem trivialKanFibrations_sections_topEdge (hC : IsPointed C)
    (h : ∀ f : (Δ[1] : SSet.{u}) ⟶ C, HasCofiber f) :
    trivialKanFibrations (terminal.from (pullback
      ((ihom ((ihom (Δ[1] : SSet.{u})).obj C)).map (topEdge C))
      (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ (𝟙 _))))) :=
  triv_fiber _ (triv_ihom (trivialKanFibrations_topEdge hC h)) _

end HigherAlgebra.Pointed
