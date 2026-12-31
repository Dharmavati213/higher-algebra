module

public import HigherAlgebra.AdjointableDiagrams.DiagramSubcategories
public import HigherAlgebra.Quasicategories.AdjointableSquarePasting
public import HigherAlgebra.Quasicategories.TransformationComponents
import HigherAlgebra.AdjointableDiagrams.AdjointableSquareInvariance
import HigherAlgebra.AdjointableDiagrams.CatInfinityPrisms
import HigherAlgebra.AdjointableDiagrams.EdgeDeterminedSubcomplexes
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.ArrowSquares

/-!
# The ∞-category of adjointable arrows

We consider the subcomplex of `Fun(Δ¹, Cat∞)` that is given by a condition on functors and a
condition on squares. If the condition on squares is stable under composition and holds for squares
with vertical equivalences, then this subcomplex is a quasicategory and its inclusion is a
categorical fibration (`quasicategory_and_categoricalFibrations_admissibleArrows`). This applies to
left adjointable squares and to right adjointable squares.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategories
open SSet.HomotopyCategory (homMk mk)
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

attribute [local instance] quasicategory_coe

section

variable {E : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} {Q : SquareCondition.{u}}

/-- The square that belongs to an edge of `Fun(Δ¹, Cat∞)`. -/
private noncomputable abbrev square (σ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋1⦌) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u} :=
  uncurry (SSet.yonedaEquiv.symm σ)

/-- The condition on a square in the definition of `admissibleArrows` can be checked on one square
of functors that represents it. -/
theorem Represents.condition_iff {C D C' D' : SmallQuasicategory.{u}}
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}} {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
    {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')} (H : Represents σ α) :
    (catInfinity.EdgeSatisfies E (SSet.ι₀ ≫ σ) ∧ catInfinity.EdgeSatisfies E (SSet.ι₁ ≫ σ) ∧
      ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
        (G' : C'.1 ⟶ D'.1) (β : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
        Represents σ β ∧ Q G U V G' β) ↔ E _ _ G ∧ E _ _ G' ∧ Q G U V G' α := by
  rw [H.edges.1, H.edges.2.1, catInfinity.edgeSatisfies_iff, catInfinity.edgeSatisfies_iff,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨_, _, _, _, _, _, _, _, _,
    H, h⟩⟩
  rintro ⟨_, _, _, _, _, _, _, _, _, H', h⟩
  cases H.sigma_eq H'
  exact h

private theorem categoricalEquivalences_of_isIso
    {x y : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsIso (homMk e)) {C D C' D' : SmallQuasicategory.{u}} {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
    {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
    (H : Represents (square e.edge) α) :
    categoricalEquivalences U ∧ categoricalEquivalences V := by
  have key (i : Fin 2) {A B : SmallQuasicategory.{u}} (F : A.1 ⟶ B.1)
      (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ square e.edge =
        ((catInfinity.edgeEquiv A B).symm F).val) : categoricalEquivalences F := by
    rw [← isIso_homMk_catInfinity_iff_categoricalEquivalences]
    let r := evalAtVertex (stdSimplex.obj₀Equiv.symm i) catInfinity.{u}
    refine isIso_homMk_of_edge_eq (e.map r) _ ?_ ?_
    · refine Eq.trans ?_ (congrArg SSet.yonedaEquiv h)
      rw [← comp_evalAtVertex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    · exact inferInstanceAs (IsIso ((mapHomotopyCategory r).map (homMk e)))
  exact ⟨key 0 U H.edges.2.2.1, key 1 V H.edges.2.2.2⟩

private theorem yonedaEquiv_symm_map {X : SSet.{u}} {k l : ℕ} (θ : ⦋k⦌ ⟶ ⦋l⦌) (x : X _⦋l⦌) :
    SSet.yonedaEquiv.symm (X.map θ.op x) = stdSimplex.map θ ≫ SSet.yonedaEquiv.symm x := by
  rw [Equiv.symm_apply_eq, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]

private theorem square_map {k : ℕ} (θ : ⦋1⦌ ⟶ ⦋k⦌)
    (τ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋k⦌) :
    square (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op τ) =
      Δ[1] ◁ stdSimplex.map θ ≫ uncurry (SSet.yonedaEquiv.symm τ) := by
  rw [square, yonedaEquiv_symm_map, uncurry_natural_left]

private theorem ι_square_map_const (i j : Fin 2)
    (σ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋1⦌) :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
        square (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map
          ((⦋1⦌ : SimplexCategory).const ⦋1⦌ i).op σ) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ square σ := by
  rw [square_map, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
  rfl

/-- A map from `[1]` to itself is the identity or constant. -/
private theorem hom_eq_or_const (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    θ = 𝟙 _ ∨ ∃ i, θ = (⦋1⦌ : SimplexCategory).const ⦋1⦌ i := by
  have h := θ.toOrderHom.monotone (Fin.zero_le 1)
  rcases h.eq_or_lt with h | h
  · refine .inr ⟨θ.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))⟩
    fin_cases x
    exacts [rfl, h.symm]
  · have h₀ : θ.toOrderHom 0 = 0 := by lia
    have h₁ : θ.toOrderHom 1 = 1 := by lia
    refine .inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_)))
    fin_cases x
    exacts [h₀, h₁]

/-- Let `Q` be a condition on squares that holds for squares with vertical equivalences. Then an
edge of `Fun(Δ¹, Cat∞)` belongs to `admissibleArrows E Q` if and only if `Q` holds for one square of
functors that represents it. -/
theorem Represents.mem_admissibleArrows_iff
    (hE : ∀ ⦃C D C' D' : SmallQuasicategory.{u}⦄ (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
      (G' : C'.1 ⟶ D'.1) (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      Q G U V G' α → E _ _ G ∧ E _ _ G')
    (hequiv : ∀ ⦃C D C' D' : SmallQuasicategory.{u}⦄ (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1)
      (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      categoricalEquivalences U → categoricalEquivalences V → E _ _ G → Q G U V G' α)
    {C D C' D' : SmallQuasicategory.{u}}
    {σ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋1⦌} {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
    {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
    (H : Represents (uncurry (SSet.yonedaEquiv.symm σ)) α) :
    σ ∈ (admissibleArrows E Q).obj (op ⦋1⦌) ↔ Q G U V G' α := by
  refine ⟨fun h ↦ ?_, fun h θ ↦ ?_⟩
  · have := h (𝟙 _)
    rw [op_id, Functor.map_id_apply] at this
    exact ((Represents.condition_iff H).1 this).2.2
  · obtain ⟨hG, hG'⟩ := hE _ _ _ _ _ h
    obtain rfl | ⟨i, rfl⟩ := hom_eq_or_const θ
    · rw [op_id, Functor.map_id_apply]
      exact (Represents.condition_iff H).2 ⟨hG, hG', h⟩
    · obtain ⟨_, _, _, _, G₀, U₀, V₀, G₁, β, K⟩ := exists_represents
        (square (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map
          ((⦋1⦌ : SimplexCategory).const ⦋1⦌ i).op σ))
      have hi : catInfinity.EdgeSatisfies E
          (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ square σ) := by
        fin_cases i
        · refine Eq.mpr (congrArg _ H.edges.1) ((catInfinity.edgeSatisfies_iff _).2 ?_)
          rwa [Equiv.apply_symm_apply]
        · refine Eq.mpr (congrArg _ H.edges.2.1) ((catInfinity.edgeSatisfies_iff _).2 ?_)
          rwa [Equiv.apply_symm_apply]
      have h₀ : E _ _ G₀ := by
        have := (ι_square_map_const i 0 σ).symm.trans K.edges.1
        rw [this, catInfinity.edgeSatisfies_iff, Equiv.apply_symm_apply] at hi
        exact hi
      have h₁ : E _ _ G₁ := by
        have := (ι_square_map_const i 1 σ).symm.trans K.edges.2.1
        rw [this, catInfinity.edgeSatisfies_iff, Equiv.apply_symm_apply] at hi
        exact hi
      let x := ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map
          ((⦋0⦌ : SimplexCategory).const ⦋1⦌ i).op σ
      have hx : (Edge.id x).edge = ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map
          ((⦋1⦌ : SimplexCategory).const ⦋1⦌ i).op σ := by
        exact (Functor.map_comp_apply ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u})
          ((⦋0⦌ : SimplexCategory).const ⦋1⦌ i).op (SimplexCategory.σ 0).op σ).symm
      have hid : IsIso (homMk (Edge.id x)) := by
        rw [HomotopyCategory.homMk_id]
        infer_instance
      rw [← hx] at K
      obtain ⟨hU, hV⟩ := categoricalEquivalences_of_isIso _ hid K
      rw [hx] at K
      exact (Represents.condition_iff K).2 ⟨h₀, h₁, hequiv _ _ _ _ _ hU hV h₀⟩

/-- Let `Q` be a condition on squares that is stable under composition and under changing the
vertical functors by isomorphisms, and that holds for squares with vertical equivalences. Then the
arrows and squares with this condition form a quasicategory, and its inclusion into `Fun(Δ¹, Cat∞)`
is a categorical fibration. -/
theorem quasicategory_and_categoricalFibrations_admissibleArrows
    (hE : ∀ ⦃C D C' D' : SmallQuasicategory.{u}⦄ (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
      (G' : C'.1 ⟶ D'.1) (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      Q G U V G' α → E _ _ G ∧ E _ _ G')
    (hequiv : ∀ ⦃C D C' D' : SmallQuasicategory.{u}⦄ (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1)
      (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
      (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
      categoricalEquivalences U → categoricalEquivalences V → E _ _ G → Q G U V G' α)
    (hcomp : ∀ ⦃C₀ D₀ C₁ D₁ C₂ D₂ : SmallQuasicategory.{u}⦄ (G₀ : C₀.1 ⟶ D₀.1) (G₁ : C₁.1 ⟶ D₁.1)
      (G₂ : C₂.1 ⟶ D₂.1) (U₀₁ : C₀.1 ⟶ C₁.1) (U₁₂ : C₁.1 ⟶ C₂.1) (U₀₂ : C₀.1 ⟶ C₂.1)
      (V₀₁ : D₀.1 ⟶ D₁.1) (V₁₂ : D₁.1 ⟶ D₂.1) (V₀₂ : D₀.1 ⟶ D₂.1)
      (α : functorHomotopyObj (G₀ ≫ V₀₁) ≅ functorHomotopyObj (U₀₁ ≫ G₁))
      (β : functorHomotopyObj (G₁ ≫ V₁₂) ≅ functorHomotopyObj (U₁₂ ≫ G₂))
      (γ : functorHomotopyObj (G₀ ≫ V₀₂) ≅ functorHomotopyObj (U₀₂ ≫ G₂))
      (φ : functorHomotopyObj U₀₂ ≅ functorHomotopyObj (U₀₁ ≫ U₁₂))
      (ψ : functorHomotopyObj V₀₂ ≅ functorHomotopyObj (V₀₁ ≫ V₁₂)),
      (∀ x : C₀.1 _⦋0⦌,
        natTransComponent γ.hom x ≫ (mapHomotopyCategory G₂).map (natTransComponent φ.hom x) =
          natTransComponent ψ.hom (G₀.app _ x) ≫ natTransComponent (pasteSquare α β).hom x) →
      Q G₀ U₀₁ V₀₁ G₁ α → Q G₁ U₁₂ V₁₂ G₂ β → Q G₀ U₀₂ V₀₂ G₂ γ) :
    (admissibleArrows E Q : SSet.{u + 1}).Quasicategory ∧
      categoricalFibrations (admissibleArrows E Q).ι := by
  have hcond {C D C' D' : SmallQuasicategory.{u}}
      {σ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋1⦌} {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
      {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
      {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}
      (H : Represents (square σ) α) : σ ∈ (admissibleArrows E Q).obj (op ⦋1⦌) ↔ Q G U V G' α :=
    H.mem_admissibleArrows_iff hE hequiv
  refine quasicategory_and_categoricalFibrations_ι_of_edges
    (isEdgeDeterminedSubcomplex_iff.2 fun n σ h θ ↦ ?_) (fun τ h₂ h₀ ↦ ?_)
    (fun x y e he hx ↦ ?_)
  · have := h θ (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · obtain ⟨_, _, _, _, _, _, G₀, G₁, G₂, U₀₁, U₁₂, U₀₂, V₀₁, V₁₂, V₀₂, α, β, γ, φ, ψ, hα, hβ, hγ,
      h⟩ := exists_prism (uncurry (SSet.yonedaEquiv.symm τ))
    exact (hcond ((square_map (SimplexCategory.δ 1) τ).symm ▸ hγ)).2
      (hcomp _ _ _ _ _ _ _ _ _ α β γ φ ψ h
        ((hcond ((square_map (SimplexCategory.δ 2) τ).symm ▸ hα)).1 h₂)
        ((hcond ((square_map (SimplexCategory.δ 0) τ).symm ▸ hβ)).1 h₀))
  · obtain ⟨_, _, _, _, G, U, V, G', α, H⟩ := exists_represents (square e.edge)
    obtain ⟨hU, hV⟩ := categoricalEquivalences_of_isIso e he H
    refine (hcond H).2 (hequiv _ _ _ _ _ hU hV ?_)
    have h₀ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map (SimplexCategory.σ 0).op x =
        ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map
          ((⦋1⦌ : SimplexCategory).const ⦋1⦌ 0).op e.edge := by
      refine (congrArg _ e.src_eq.symm).trans ?_
      refine (Functor.map_comp_apply ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u})
        (SimplexCategory.δ 1).op (SimplexCategory.σ 0).op e.edge).symm.trans ?_
      exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦
        ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op e.edge) (by decide)
    have h₁ := (hx (SimplexCategory.σ 0)).1
    rw [h₀] at h₁
    have h₂ := (ι_square_map_const 0 0 e.edge).trans H.edges.1
    exact (Equiv.apply_symm_apply (catInfinity.edgeEquiv _ _) G) ▸
      (catInfinity.edgeSatisfies_iff _).1 (Eq.mp (congrArg _ h₂) h₁)

end

private theorem adjoints_of_leftAdjointable ⦃C D C' D' : SmallQuasicategory.{u}⦄ (G : C.1 ⟶ D.1)
    (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) (h : LeftAdjointable α) :
    (∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G) ∧
      ∃ F : D'.1 ⟶ C'.1, IsQuasicategoryLeftAdjoint F G' := by
  obtain ⟨F, F', η, η', hη, hη', -⟩ := h
  exact ⟨⟨F, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩⟩,
    ⟨F', (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η', hη'⟩⟩⟩

private theorem adjoints_of_rightAdjointable ⦃C D C' D' : SmallQuasicategory.{u}⦄ (G : C.1 ⟶ D.1)
    (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) (h : RightAdjointable α) :
    (∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F) ∧
      ∃ F : D'.1 ⟶ C'.1, IsQuasicategoryLeftAdjoint G' F := by
  obtain ⟨F, F', η, η', hη, hη', -⟩ := h
  exact ⟨⟨F, (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩⟩,
    ⟨F', (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η', hη'⟩⟩⟩

section

variable {C D C' D' : SmallQuasicategory.{u}}
  {σ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋1⦌} {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
  {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1} {α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')}

/-- An edge of `Fun(Δ¹, Cat∞)` is a morphism of left adjointable arrows if and only if a square of
functors that represents it is left adjointable. -/
theorem Represents.mem_leftAdjointableArrows_iff
    (H : Represents (uncurry (SSet.yonedaEquiv.symm σ)) α) :
    σ ∈ (admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
      (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)).obj (op ⦋1⦌) ↔ LeftAdjointable α :=
  H.mem_admissibleArrows_iff adjoints_of_leftAdjointable
    (fun _ _ _ _ _ _ _ _ α hU hV hG ↦ leftAdjointable_of_categoricalEquivalences α hU hV hG)

/-- An edge of `Fun(Δ¹, Cat∞)` is a morphism of right adjointable arrows if and only if a square of
functors that represents it is right adjointable. -/
theorem Represents.mem_rightAdjointableArrows_iff
    (H : Represents (uncurry (SSet.yonedaEquiv.symm σ)) α) :
    σ ∈ (admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F)
      (fun _ _ _ _ _ _ _ _ β ↦ RightAdjointable β)).obj (op ⦋1⦌) ↔ RightAdjointable α :=
  H.mem_admissibleArrows_iff adjoints_of_rightAdjointable
    (fun _ _ _ _ _ _ _ _ α hU hV hG ↦ rightAdjointable_of_categoricalEquivalences α hU hV hG)

end

/-- The arrows of `Cat∞` that have a left adjoint and the left adjointable squares form a
quasicategory, and its inclusion into `Fun(Δ¹, Cat∞)` is a categorical fibration. -/
theorem quasicategory_and_categoricalFibrations_leftAdjointableArrows :
    (admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
        (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β) : SSet.{u + 1}).Quasicategory ∧
      categoricalFibrations (admissibleArrows.{u}
        (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
        (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)).ι := by
  refine quasicategory_and_categoricalFibrations_admissibleArrows adjoints_of_leftAdjointable
    (fun _ _ _ _ _ _ _ _ α hU hV hG ↦ leftAdjointable_of_categoricalEquivalences α hU hV hG)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β γ φ ψ h hα hβ ↦ ?_)
  exact LeftAdjointable.of_vertical_iso (hα.pasteSquare hβ) φ ψ h

/-- The arrows of `Cat∞` that have a right adjoint and the right adjointable squares form a
quasicategory, and its inclusion into `Fun(Δ¹, Cat∞)` is a categorical fibration. -/
theorem quasicategory_and_categoricalFibrations_rightAdjointableArrows :
    (admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F)
        (fun _ _ _ _ _ _ _ _ β ↦ RightAdjointable β) : SSet.{u + 1}).Quasicategory ∧
      categoricalFibrations (admissibleArrows.{u}
        (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F)
        (fun _ _ _ _ _ _ _ _ β ↦ RightAdjointable β)).ι := by
  refine quasicategory_and_categoricalFibrations_admissibleArrows adjoints_of_rightAdjointable
    (fun _ _ _ _ _ _ _ _ α hU hV hG ↦ rightAdjointable_of_categoricalEquivalences α hU hV hG)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ α β γ φ ψ h hα hβ ↦ ?_)
  exact RightAdjointable.of_vertical_iso (hα.pasteSquare hβ) φ ψ h

end HigherAlgebra.AdjointableDiagrams
