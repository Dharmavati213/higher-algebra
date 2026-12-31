module

public import HigherAlgebra.AdjointableDiagrams.CatInfinityStrictSquares
public import HigherToposTheory.Chapter3.CatInfinityOpposite
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
-- The equivalence between `Cat∞` and its singular form, and the strict opposite functor on the
-- singular form, are not exposed.
import all HigherToposTheory.Chapter3.CatInfinityOpposite
-- The description of the target of the edge `filler` is private.
import all HigherAlgebra.SimplicialCategory.NerveLowSimplices

/-!
# Strictly commutative squares and the opposite functor of `Cat∞`

The opposite functor of `Cat∞` is only determined up to homotopy. It corresponds to a strict functor
on the simplicial category of the singular complexes of the realized mapping spaces. On the edges of
`Cat∞` this strict functor is the opposite of functors.

A square of `Cat∞` for which the edge `filler` of both triangles is degenerate is determined by its
four edges. The strict functor preserves such squares. So the opposite functor sends the square of a
strictly commutative square of functors to the square of the opposite functors, up to homotopy.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherAlgebra.CoherentNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

section Triangles

variable {C D : SmallSimplicialCategory.{u}}

/-- The coherent nerve. -/
private abbrev N (C : SmallSimplicialCategory.{u}) : SSet.{u} := simplicialNerveFunctor.obj C

private theorem arrow_map {l l' : ℕ} (s : (N C) _⦋l⦌) (θ : ⦋l'⦌ ⟶ ⦋l⦌)
    (i j : Fin (l' + 1)) (h : i ≤ j) : arrow ((N C).map θ.op s) i j h =
      arrow s (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) := by
  refine congrArg ((s.map _ _).app (op ⦋0⦌)) ?_
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun a ↦ ?_)
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine SimplicialThickening.Path.ext ?_
  change (fun a : ULift.{u} (Fin (l' + 1)) ↦
    (⟨θ.toOrderHom a.down⟩ : ULift.{u} (Fin (l + 1)))) '' {⟨i⟩, ⟨j⟩} =
      {⟨θ.toOrderHom i⟩, ⟨θ.toOrderHom j⟩}
  simp only [Set.image_insert_eq, Set.image_singleton]

private theorem filler_eq {s : (N C) _⦋2⦌}
    (hs : ∃ v, filler s = (obj s 0 ⟶[SSet.{u}] obj s 2).σ 0 v) :
    filler s = (obj s 0 ⟶[SSet.{u}] obj s 2).σ 0 ((eComp SSet.{u} _ _ _).app (op ⦋0⦌)
      (arrow s 0 1 (by decide), arrow s 1 2 (by decide))) := by
  obtain ⟨v, hv⟩ := hs
  rw [← δ_zero_filler, hv]
  exact congrArg _ (SSet.δ_comp_σ_self_apply (0 : Fin 1) v).symm

private theorem comp_heq {A B D A' B' D' : C} (hA : A = A') (hB : B = B') (hD : D = D')
    {f : (A ⟶[SSet.{u}] B) _⦋0⦌} {f' : (A' ⟶[SSet.{u}] B') _⦋0⦌} (hf : f ≍ f')
    {g : (B ⟶[SSet.{u}] D) _⦋0⦌} {g' : (B' ⟶[SSet.{u}] D') _⦋0⦌} (hg : g ≍ g') :
    (A ⟶[SSet.{u}] D).σ 0 ((eComp SSet.{u} A B D).app (op ⦋0⦌) (f, g)) ≍
      (A' ⟶[SSet.{u}] D').σ 0 ((eComp SSet.{u} A' B' D').app (op ⦋0⦌) (f', g')) := by
  subst hA hB hD
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem heq_arrow_of_eq {s t : (N C) _⦋1⦌} (h : s = t) :
    obj s 0 = obj t 0 ∧ obj s 1 = obj t 1 ∧
      arrow s 0 1 (by decide) ≍ arrow t 0 1 (by decide) := by
  subst h
  exact ⟨rfl, rfl, .rfl⟩

/-- Two triangles of a coherent nerve with degenerate edges `filler` are equal if their short edges
are equal. -/
private theorem eq_of_short_edges {s t : (N C) _⦋2⦌}
    (hs : ∃ v, filler s = (obj s 0 ⟶[SSet.{u}] obj s 2).σ 0 v)
    (ht : ∃ v, filler t = (obj t 0 ⟶[SSet.{u}] obj t 2).σ 0 v)
    (h₂ : (N C).δ 2 s = (N C).δ 2 t) (h₀ : (N C).δ 0 s = (N C).δ 0 t) : s = t := by
  obtain ⟨h₁, h₃, h₄⟩ := heq_arrow_of_eq h₂
  obtain ⟨-, h₅, h₆⟩ := heq_arrow_of_eq h₀
  have a₁ (s : (N C) _⦋2⦌) : arrow ((N C).δ 2 s) 0 1 (by decide) = arrow s 0 1 (by decide) :=
    arrow_map s (SimplexCategory.δ 2) 0 1 _
  have a₂ (s : (N C) _⦋2⦌) : arrow ((N C).δ 0 s) 0 1 (by decide) = arrow s 1 2 (by decide) :=
    arrow_map s (SimplexCategory.δ 0) 0 1 _
  rw [a₁, a₁] at h₄
  rw [a₂, a₂] at h₆
  have ho : obj s = obj t := funext fun i ↦ by
    fin_cases i
    exacts [h₁, h₃, h₅]
  refine ext_two ho h₄ h₆ ?_
  rw [filler_eq hs, filler_eq ht]
  exact comp_heq h₁ h₃ h₅ h₄ h₆

private theorem exists_filler_map (F : C ⟶ D) (s : (N C) _⦋2⦌)
    (hs : ∃ v, filler s = (obj s 0 ⟶[SSet.{u}] obj s 2).σ 0 v) :
    ∃ v, filler ((simplicialNerveFunctor.map F).app _ s) =
      (obj ((simplicialNerveFunctor.map F).app _ s) 0 ⟶[SSet.{u}]
        obj ((simplicialNerveFunctor.map F).app _ s) 2).σ 0 v := by
  obtain ⟨v, hv⟩ := hs
  exact ⟨(F.map _ _).app _ v, (congrArg ((F.map _ _).app (op ⦋1⦌)) hv).trans
    (SSet.σ_naturality_apply (F.map (obj s 0) (obj s 2)) 0 v)⟩

end Triangles

section Squares

/-- The equivalence between `Cat∞` and its singular form. -/
private noncomputable abbrev N₁ : catInfinity.{u} ⟶ simplicialNerveFunctor.obj
    singularCatInfinitySimplicial.{u} :=
  simplicialNerveFunctor.map catInfinityUnit

/-- The strict opposite functor on the singular form of `Cat∞`. -/
private noncomputable abbrev N₂ : simplicialNerveFunctor.obj singularCatInfinitySimplicial.{u} ⟶
    simplicialNerveFunctor.obj singularCatInfinitySimplicial.{u} :=
  simplicialNerveFunctor.map singularOpposite

/-- The edge `filler` of the triangle is degenerate. -/
private def IsStrict (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
  ∃ v, filler (SSet.yonedaEquiv τ) =
    (obj (SSet.yonedaEquiv τ) 0 ⟶[SSet.{u + 1}] obj (SSet.yonedaEquiv τ) 2).σ 0 v

private theorem triangle_unit_opposite {C₀ C₁ C₂ : SmallQuasicategory.{u}}
    {τ τ' : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}} {f : C₀.1 ⟶ C₁.1} {g : C₁.1 ⟶ C₂.1}
    (hτ : IsStrict τ) (hτ' : IsStrict τ')
    (h₂ : stdSimplex.δ 2 ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (h₀ : stdSimplex.δ 0 ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (h₂' : stdSimplex.δ 2 ≫ τ' = ((catInfinity.edgeEquiv (oppositeQuasicategory C₀)
      (oppositeQuasicategory C₁)).symm (opFunctor.map f)).val)
    (h₀' : stdSimplex.δ 0 ≫ τ' = ((catInfinity.edgeEquiv (oppositeQuasicategory C₁)
      (oppositeQuasicategory C₂)).symm (opFunctor.map g)).val) :
    τ ≫ N₁ ≫ N₂ = τ' ≫ N₁ := by
  apply SSet.yonedaEquiv.injective
  have hδ {X : SSet.{u + 1}} (i : Fin 3) (ρ : (Δ[2] : SSet.{u + 1}) ⟶ X) :
      X.δ i (SSet.yonedaEquiv ρ) = SSet.yonedaEquiv (stdSimplex.δ i ≫ ρ) :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  refine eq_of_short_edges ?_ ?_ ?_ ?_
  · rw [SSet.yonedaEquiv_comp]
    exact exists_filler_map _ _ (exists_filler_map _ _ hτ)
  · rw [SSet.yonedaEquiv_comp]
    exact exists_filler_map _ _ hτ'
  · refine (hδ 2 _).trans (Eq.trans (congrArg SSet.yonedaEquiv ?_) (hδ 2 _).symm)
    exact (congrArg (· ≫ N₁ ≫ N₂) h₂).trans
      ((edge_unit_opposite f).trans (congrArg (· ≫ N₁) h₂').symm)
  · refine (hδ 0 _).trans (Eq.trans (congrArg SSet.yonedaEquiv ?_) (hδ 0 _).symm)
    exact (congrArg (· ≫ N₁ ≫ N₂) h₀).trans
      ((edge_unit_opposite g).trans (congrArg (· ≫ N₁) h₀').symm)

private theorem exists_σ_of_heq' {A B A' B' : catInfinitySimplicial.{u}} (hA : A = A')
    (hB : B = B') {t : (A' ⟶[SSet.{u + 1}] B') _⦋1⦌} {c : (A ⟶[SSet.{u + 1}] B) _⦋0⦌}
    (h : t ≍ (A ⟶[SSet.{u + 1}] B).σ 0 c) : ∃ v, t = (A' ⟶[SSet.{u + 1}] B').σ 0 v := by
  subst hA hB
  exact ⟨c, eq_of_heq h⟩

private theorem exists_strict_triangle {C₀ C₁ C₂ : SmallQuasicategory.{u}} (f : C₀.1 ⟶ C₁.1)
    (g : C₁.1 ⟶ C₂.1) : ∃ τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u}, IsStrict τ ∧
      stdSimplex.δ 2 ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val ∧
      stdSimplex.δ 0 ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val ∧
      stdSimplex.δ 1 ≫ τ = ((catInfinity.edgeEquiv C₀ C₂).symm (f ≫ g)).val := by
  let a := (catInfinity.homVertexEquiv C₀ C₁).symm f
  let b := (catInfinity.homVertexEquiv C₁ C₂).symm g
  let c := (eComp SSet.{u + 1} (C := catInfinitySimplicial.{u}) C₀ C₁ C₂).app (op ⦋0⦌) (a, b)
  obtain ⟨s, hs⟩ := exists_triangle (C := catInfinitySimplicial.{u}) (A := C₀) (B := C₁) (D := C₂)
    a b (((C₀ : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] C₂).σ 0 c)
    (SSet.δ_comp_σ_self_apply (0 : Fin 1) c)
  obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅⟩ := sigma_heq₃
    (P := fun A B : catInfinitySimplicial.{u} ↦ (A ⟶[SSet.{u + 1}] B) _⦋0⦌)
    (Q := fun A B : catInfinitySimplicial.{u} ↦ (A ⟶[SSet.{u + 1}] B) _⦋0⦌)
    (R := fun A B : catInfinitySimplicial.{u} ↦ (A ⟶[SSet.{u + 1}] B) _⦋1⦌) hs
  have hs' : ∃ v, filler s = (obj s 0 ⟶[SSet.{u + 1}] obj s 2).σ 0 v :=
    exists_σ_of_heq' e₀.symm e₂.symm e₅
  have hτ : IsStrict (SSet.yonedaEquiv.symm s) := by
    unfold IsStrict
    rwa [Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv.symm s, hτ, ?_⟩
  obtain ⟨B₀, B₁, B₂, f', g', h, K, -⟩ := exists_isTriangle_of_filler _ hτ
  have hK := K.edges
  have hι (i : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s) =
      catInfinity.{u}.map (SimplexCategory.δ i).op s := by
    refine (stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨a₀, a₁, a₂⟩ := heq_arrow_of_edgeEquiv_symm s _ hK.1 (hι 2)
  obtain ⟨-, b₁, b₂⟩ := heq_arrow_of_edgeEquiv_symm s _ hK.2.1 (hι 0)
  obtain rfl : B₀ = C₀ := a₀.trans e₀
  obtain rfl : B₁ = C₁ := a₁.trans e₁
  obtain rfl : B₂ = C₂ := b₁.trans e₂
  obtain rfl : f' = f := (catInfinity.homVertexEquiv _ _).symm.injective
    (eq_of_heq (a₂.trans e₃))
  obtain rfl : g' = g := (catInfinity.homVertexEquiv _ _).symm.injective
    (eq_of_heq (b₂.trans e₄))
  exact hK

/-- A strictly commutative square of `Cat∞` and the opposite square correspond to each other under
the opposite functor, up to homotopy. -/
theorem exists_opposite_square (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u})
    (h₁ : ∃ v, filler (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ)) =
      (obj (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ)) 0 ⟶[SSet.{u + 1}]
        obj (SSet.yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ)) 2).σ 0 v)
    (h₂ : ∃ v, filler (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ)) =
      (obj (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ)) 0 ⟶[SSet.{u + 1}]
        obj (SSet.yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ)) 2).σ 0 v) :
    ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
      (G' : C'.1 ⟶ D'.1) (w : G ≫ V = U ≫ G')
      (w' : opFunctor.map G ≫ opFunctor.map V = opFunctor.map U ≫ opFunctor.map G')
      (σ' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}),
      Represents σ (eqToIso (congrArg functorHomotopyObj w)) ∧
        Represents (C := oppositeQuasicategory C) (D := oppositeQuasicategory D)
          (C' := oppositeQuasicategory C') (D' := oppositeQuasicategory D') σ'
          (eqToIso (congrArg functorHomotopyObj w')) ∧
        AreHomotopic (σ ≫ catInfinityOpposite) σ' := by
  obtain ⟨C, D, C', D', G, U, V, G', w, H⟩ := exists_represents_eqToIso σ h₁ h₂
  have w' : opFunctor.map G ≫ opFunctor.map V = opFunctor.map U ≫ opFunctor.map G' := by
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  have H₀ := H
  obtain ⟨k, i₁, i₂, H₁, H₂, -⟩ := H₀
  obtain ⟨a₁, a₂, -⟩ := H₁.edges
  obtain ⟨b₁, b₂, -⟩ := H₂.edges
  obtain ⟨τ₁, t₁, c₁, c₂, c₃⟩ := exists_strict_triangle (C₀ := oppositeQuasicategory C)
    (C₁ := oppositeQuasicategory D) (C₂ := oppositeQuasicategory D')
    (opFunctor.map G) (opFunctor.map V)
  obtain ⟨τ₂, t₂, d₁, d₂, d₃⟩ := exists_strict_triangle (C₀ := oppositeQuasicategory C)
    (C₁ := oppositeQuasicategory C') (C₂ := oppositeQuasicategory D')
    (opFunctor.map U) (opFunctor.map G')
  have hδ : stdSimplex.δ 1 ≫ τ₁ = stdSimplex.δ 1 ≫ τ₂ := by
    rw [c₃, d₃]
    exact congrArg (fun k ↦ ((catInfinity.edgeEquiv (oppositeQuasicategory C)
      (oppositeQuasicategory D')).symm k).val) w'
  let σ' := SimplicialSquareGluing.glue τ₁ τ₂ hδ
  have g₁ : lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ' = τ₁ :=
    SimplicialSquareGluing.triangle10_glue _ _ _
  have g₂ : lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ' = τ₂ :=
    SimplicialSquareGluing.triangle01_glue _ _ _
  refine ⟨C, D, C', D', G, U, V, G', w, w', σ', H, ?_, ?_⟩
  · obtain ⟨_, _, _, _, G₁, U₁, V₁, G₁', w₁, K⟩ := exists_represents_eqToIso σ'
      (g₁.symm ▸ t₁) (g₂.symm ▸ t₂)
    have K₀ := K
    obtain ⟨_, _, _, K₁, K₂, -⟩ := K₀
    obtain ⟨e₁, e₂, -⟩ := K₁.edges
    obtain ⟨f₁, f₂, -⟩ := K₂.edges
    rw [g₁] at e₁ e₂
    rw [g₂] at f₁ f₂
    obtain ⟨hC, hD, hG⟩ := eq_of_edge e₁ c₁
    obtain ⟨-, hD', hV⟩ := eq_of_edge e₂ c₂
    obtain ⟨-, hC', hU⟩ := eq_of_edge f₁ d₁
    obtain ⟨-, -, hG'⟩ := eq_of_edge f₂ d₂
    subst hC hD hC' hD'
    obtain rfl := eq_of_heq hG
    obtain rfl := eq_of_heq hG'
    obtain rfl := eq_of_heq hU
    obtain rfl := eq_of_heq hV
    exact K
  · have key : σ ≫ N₁ ≫ N₂ = σ' ≫ N₁ := by
      refine SimplicialSquareGluing.isPushout.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
        exact (triangle_unit_opposite h₁ t₁ a₁ a₂ c₁ c₂).trans (congrArg (· ≫ N₁) g₁).symm
      · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
        exact (triangle_unit_opposite h₂ t₂ b₁ b₂ d₁ d₂).trans (congrArg (· ≫ N₁) g₂).symm
    obtain ⟨g, hg₁, -⟩ := (categoricalEquivalences_iff_exists_inverse _).1
      catInfinityUnit_equivalence.{u}
    have h₁ : AreHomotopic (N₁.{u} ≫ g) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg₁
    have hk := (catInfinityOpposite_unit.{u}.comp_left σ).comp_right g
    have hr (e : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) :
        AreHomotopic ((e ≫ N₁) ≫ g) e := by
      simpa only [Category.assoc, Category.comp_id] using h₁.comp_left e
    refine (hr _).symm.trans (AreHomotopic.trans ?_ (hr _))
    rw [← key]
    simpa only [Category.assoc] using hk

end Squares

end HigherAlgebra.AdjointableDiagrams
