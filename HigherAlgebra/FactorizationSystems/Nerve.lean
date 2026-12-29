module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import HigherToposTheory.Chapter1.ReedyCategory
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.FactorizationSystems.CocartesianLift
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.OrthogonalityFillerSpaces
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem

/-!
# Factorization systems on nerves

Let `L` and `R` be two classes of morphisms of an ordinary category `C`, both closed under
composition with isomorphisms. Suppose that every morphism of `C` is a morphism of `L` followed by a
morphism of `R`, and that every square with left side in `L` and right side in `R` has exactly one
diagonal. Then the edges of the nerve of `C` given by `L` and by `R` form a factorization system
(`isFactorizationSystem_nerve`).

The main step is `isOrthogonal_nerveEdge`. If the squares from `f` to `g` have exactly one diagonal,
then the edge of `f` is left orthogonal to the edge of `g`. The proof computes the space of fillers
of a square in the nerve. A filler is a 3-simplex, and it amounts to a diagonal of the square. A map
to a nerve is determined by its values on edges. So the space of fillers has exactly one simplex in
each degree.

Now let `p : X ⟶ N(C)` be a map from a quasicategory, and suppose that the morphisms of `L` have
coCartesian lifts with given source. Then the coCartesian edges over `L` and all edges over `R` form
a factorization system on `X` (`isFactorizationSystem_over_nerve`).
-/

public section

open CategoryTheory CartesianMonoidalCategory HigherToposTheory MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory (IsCocartesianLift)
open HigherToposTheory.NerveSimplices
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse SimplicialSquareGluing.triangle01 SimplicialSquareGluing.triangle10)
open scoped Simplicial

universe u

namespace HigherAlgebra.FactorizationSystems

variable {C : Type u} [SmallCategory C]

/-! ### Orthogonal edges -/

/-- Two maps to a nerve are equal if they agree on edges. -/
private theorem nerve_hom_ext {X : SSet.{u}} {f g : X ⟶ nerve C}
    (h : ∀ s : X _⦋1⦌, f.app (op ⦋1⦌) s = g.app (op ⦋1⦌) s) : f = g := by
  have h₀ (x : X _⦋0⦌) : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x := by
    have := congrArg ((nerve C).δ 0) (h (X.σ 0 x))
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at this
    have hx : X.δ 0 (X.σ 0 x) = x := SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) x
    rwa [hx] at this
  ext ⟨⟨n⟩⟩ x
  apply (StrictSegal.ofIsStrictSegal (nerve C)).spineInjective (n := n)
  apply SSet.Path.ext <;> funext i
  · let c := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
    exact (NatTrans.naturality_apply f c x).symm.trans
      ((h₀ _).trans (NatTrans.naturality_apply g c x))
  · let c := (SimplexCategory.mkOfSucc i).op
    exact (NatTrans.naturality_apply f c x).symm.trans
      ((h _).trans (NatTrans.naturality_apply g c x))

private theorem ι₀_eq : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ _) =
    stdSimplex.δ (2 : Fin 3) ≫ SimplicialSquareGluing.triangle10 := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [SimplicialSquareGluing.triangle10, Category.assoc, lift_fst, lift_snd, ι₀_fst,
      ι₀_snd] <;> decide

private theorem ι₁_eq : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ _) =
    stdSimplex.δ (0 : Fin 3) ≫ SimplicialSquareGluing.triangle01 := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [SimplicialSquareGluing.triangle01, Category.assoc, lift_fst, lift_snd, ι₁_fst,
      ι₁_snd] <;> decide

/-- A square in a nerve from `f` to `g` has exactly one filler. -/
private theorem existsUnique_filler {X Y Z T : C} {f : X ⟶ Y} {g : Z ⟶ T}
    (hfg : HasUniqueLiftingProperty f g) (σ : (squareExtensionBoundary : SSet.{u}) ⟶ nerve C)
    (hf : SSet.ι₀ ≫ squareExtensionBoundaryIso.hom ≫ σ = edge f)
    (hg : SSet.ι₁ ≫ squareExtensionBoundaryIso.hom ≫ σ = edge g) :
    ∃! τ : (Δ[3] : SSet.{u}) ⟶ nerve C, squareExtensionBoundary.ι ≫ τ = σ := by
  obtain ⟨X₁, Y₁, T₁, f₁, v, h₁₀⟩ := triangle_exists
    (SimplicialSquareGluing.triangle10 ≫ squareExtensionBoundaryIso.hom ≫ σ)
  obtain ⟨X₂, Z₂, T₂, w, g₂, h₀₁⟩ := triangle_exists
    (SimplicialSquareGluing.triangle01 ≫ squareExtensionBoundaryIso.hom ≫ σ)
  rw [ι₀_eq, Category.assoc, ← h₁₀, triangle_face01] at hf
  rw [ι₁_eq, Category.assoc, ← h₀₁, triangle_face12] at hg
  cases arrow_eq_of_edge_eq hf
  cases arrow_eq_of_edge_eq hg
  have hd : edge (f ≫ v) = edge (w ≫ g) := by
    rw [← triangle_face02, ← triangle_face02, h₁₀, h₀₁,
      LeanFormalizations.Quasicategories.SimplicialSquareGluing.δ₁_triangle10_assoc,
      LeanFormalizations.Quasicategories.SimplicialSquareGluing.δ₁_triangle01_assoc]
  obtain rfl : X = X₂ := congrArg Arrow.left (arrow_eq_of_edge_eq hd)
  obtain rfl : T₁ = T := congrArg Arrow.right (arrow_eq_of_edge_eq hd)
  obtain ⟨d, ⟨hd₁, hd₂⟩, hu⟩ := hasUniqueLiftingProperty_iff.1 hfg ⟨(eq_of_edge_eq hd).symm⟩
  refine ⟨tetrahedron f d g, ?_, fun τ hτ ↦ ?_⟩
  · apply (cancel_epi squareExtensionBoundaryIso.hom).1
    apply LeanFormalizations.Quasicategories.SimplicialSquareGluing.isPushout.hom_ext
    · rw [triangle10_squareExtensionBoundaryIso_assoc, tetrahedron_face013, ← h₁₀, hd₂]
    · rw [triangle01_squareExtensionBoundaryIso_assoc, tetrahedron_face023, ← h₀₁, hd₁]
  · obtain ⟨X', Y', Z', T', f', d', g', rfl⟩ := tetrahedron_exists τ
    rw [← hτ, triangle10_squareExtensionBoundaryIso_assoc, tetrahedron_face013] at h₁₀
    rw [← hτ, triangle01_squareExtensionBoundaryIso_assoc, tetrahedron_face023] at h₀₁
    have e₁ := congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) h₁₀
    have e₂ := congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) h₀₁
    simp only [triangle_face01, triangle_face12] at e₁ e₂
    cases arrow_eq_of_edge_eq e₁
    cases arrow_eq_of_edge_eq e₂
    have e₃ := congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) h₁₀
    have e₄ := congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) h₀₁
    simp only [triangle_face01, triangle_face12] at e₃ e₄
    rw [hu d' ⟨(eq_of_edge_eq e₄).symm, (eq_of_edge_eq e₃).symm⟩]

/-- If every square from `f` to `g` has exactly one diagonal, then `f` is left orthogonal to `g` as
an edge of the nerve. -/
theorem isOrthogonal_nerveEdge {X Y Z T : C} {f : X ⟶ Y} {g : Z ⟶ T}
    (hfg : HasUniqueLiftingProperty f g) : IsOrthogonal (nerveEdge f) (nerveEdge g) := by
  refine isOrthogonal_iff_contractible_squareExtensionFiber.2 fun σ hf hg ↦ ?_
  obtain ⟨τ, hτ, hu⟩ := existsUnique_filler hfg σ hf hg
  -- The space of fillers has at most one simplex in each degree.
  have sub (n : ℕ) (x y : (squareExtensionFiber σ) _⦋n⦌) : x = y := by
    apply SSet.yonedaEquiv.symm.injective
    apply (squareExtensionFiberHomEquiv σ).injective
    apply Subtype.ext
    obtain ⟨F, hF⟩ := squareExtensionFiberHomEquiv σ (SSet.yonedaEquiv.symm x)
    obtain ⟨G, hG⟩ := squareExtensionFiberHomEquiv σ (SSet.yonedaEquiv.symm y)
    change F = G
    have key (k : (Δ[3] : SSet.{u}) ⟶ Δ[n]) : lift (𝟙 _) k ≫ F = lift (𝟙 _) k ≫ G := by
      have h (H : (Δ[3] : SSet.{u}) ⊗ Δ[n] ⟶ nerve C)
          (hH : squareExtensionBoundary.ι ▷ Δ[n] ≫ H = fst _ _ ≫ σ) :
          squareExtensionBoundary.ι ≫ lift (𝟙 _) k ≫ H = σ := by
        have : squareExtensionBoundary.ι ≫ lift (𝟙 (Δ[3] : SSet.{u})) k =
            lift (𝟙 _) (squareExtensionBoundary.ι ≫ k) ≫ squareExtensionBoundary.ι ▷ Δ[n] := by
          rw [comp_lift, lift_whiskerRight, Category.comp_id, Category.id_comp]
        rw [← Category.assoc, this, Category.assoc, hH, lift_fst_assoc, Category.id_comp]
      exact (hu _ (h F hF)).trans (hu _ (h G hG)).symm
    apply nerve_hom_ext
    rintro ⟨a, b⟩
    by_cases ha : a ∈ squareExtensionBoundary.obj (op ⦋1⦌)
    · exact congrArg (fun q ↦ q.app (op ⦋1⦌) (⟨a, ha⟩, b)) (hF.trans hG.symm)
    -- The only edge of `Δ[3]` outside the square is the edge from `1` to `2`.
    rw [mem_squareExtensionBoundary, not_or, not_forall, not_forall] at ha
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := ha
    rw [not_not] at hi hj
    have ha : a 0 = 1 ∧ a 1 = 2 := by
      have hm : a 0 ≤ a 1 := (stdSimplex.objEquiv a).toOrderHom.monotone (Fin.zero_le 1)
      fin_cases i <;> fin_cases j <;> simp_all
    -- So `(a, b)` lies on the graph of a map `k : Δ[3] ⟶ Δ[n]`.
    let m : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk ⟨![0, 0, 1, 1], by decide⟩
    let k : (Δ[3] : SSet.{u}) ⟶ Δ[n] := SSet.yonedaEquiv.symm ((Δ[n] : SSet.{u}).map m.op b)
    have hk : k.app (op ⦋1⦌) a = b := by
      apply SSet.stdSimplex.ext
      intro l
      change b (m.toOrderHom (a l)) = b l
      congr 1
      fin_cases l
      · change m.toOrderHom (a 0) = 0
        rw [ha.1]; rfl
      · change m.toOrderHom (a 1) = 1
        rw [ha.2]; rfl
    have h := congrArg (fun q ↦ q.app (op ⦋1⦌) a) (key k)
    change F.app (op ⦋1⦌) (a, k.app (op ⦋1⦌) a) = G.app (op ⦋1⦌) (a, k.app (op ⦋1⦌) a) at h
    rwa [hk] at h
  let x : (squareExtensionFiber σ) _⦋0⦌ := SSet.yonedaEquiv
    ((squareExtensionFiberHomEquiv σ).symm ⟨fst _ _ ≫ τ, by rw [whiskerRight_fst_assoc, hτ]⟩)
  have : IsIso (stdSimplex.isTerminalObj₀.from (squareExtensionFiber σ)) :=
    ⟨SSet.const x, SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ sub n _ _,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact hasSimplicialHomotopyInverse_of_isIso _

/-! ### Factorization systems -/

private theorem isIso_of_isEquivalenceEdge {X Y : C} {f : X ⟶ Y}
    (h : IsEquivalenceEdge (nerveEdge f)) : IsIso f := by
  have h' := (isIso_homMk_nerve_iff (nerve.edgeMk f)).1
    (isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) h)
  rwa [nerve.homEquiv_edgeMk] at h'

private theorem exists_nerveEdge_iff {W : MorphismProperty C} {X Y : C} {f : X ⟶ Y} :
    (∃ (M N : C) (g : M ⟶ N), nerveEdge f = nerveEdge g ∧ W g) ↔ W f := by
  refine ⟨fun ⟨M, N, g, h, hg⟩ ↦ ?_, fun h ↦ ⟨X, Y, f, rfl, h⟩⟩
  cases arrow_eq_of_edge_eq (f := f) (f' := g) h
  exact hg

variable {L R : MorphismProperty C} [L.RespectsIso] [R.RespectsIso] [L.HasFactorization R]

/-- Let `L` and `R` be classes of morphisms that are closed under composition with isomorphisms. If
every morphism is a morphism of `L` followed by a morphism of `R`, and if squares from `L` to `R`
have unique diagonals, then `L` and `R` give a factorization system on the nerve. -/
theorem isFactorizationSystem_nerve
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (q : X ⟶ Y), L i → R q → HasUniqueLiftingProperty i q) :
    IsFactorizationSystem
      {e | ∃ (M N : C) (f : M ⟶ N), e = nerveEdge f ∧ L f}
      {e | ∃ (M N : C) (f : M ⟶ N), e = nerveEdge f ∧ R f} := by
  refine isFactorizationSystem_of_isOrthogonal_of_exists ?_ (fun e ↦ ?_) (fun σ hσ he ↦ ?_)
    fun σ hσ he ↦ ?_
  · rintro _ _ ⟨X, Y, f, rfl, hf⟩ ⟨Z, T, g, rfl, hg⟩
    exact isOrthogonal_nerveEdge (h f g hf hg)
  · obtain ⟨X, Y, f, rfl⟩ := edge_exists e
    have F := L.factorizationData R f
    exact ⟨triangle F.i F.p, by rw [triangle_face02, F.fac],
      ⟨_, _, _, triangle_face01 _ _, F.hi⟩, ⟨_, _, _, triangle_face12 _ _, F.hp⟩⟩
  · obtain ⟨X, Y, Z, f, g, rfl⟩ := triangle_exists σ
    rw [triangle_face01] at hσ
    rw [triangle_face12] at he
    have : IsIso g := isIso_of_isEquivalenceEdge he
    exact ⟨_, _, _, triangle_face02 _ _,
      (L.cancel_right_of_respectsIso f g).2 (exists_nerveEdge_iff.1 hσ)⟩
  · obtain ⟨X, Y, Z, f, g, rfl⟩ := triangle_exists σ
    rw [triangle_face12] at hσ
    rw [triangle_face01] at he
    have : IsIso f := isIso_of_isEquivalenceEdge he
    exact ⟨_, _, _, triangle_face02 _ _,
      (R.cancel_left_of_respectsIso f g).2 (exists_nerveEdge_iff.1 hσ)⟩

/-- Let `p : X ⟶ N(C)` be a map from a quasicategory, and let `L` and `R` be as in
`isFactorizationSystem_nerve`. If the morphisms of `L` have coCartesian lifts with given source,
then the coCartesian edges over `L` and the edges over `R` form a factorization system on `X`. -/
theorem isFactorizationSystem_over_nerve
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (q : X ⟶ Y), L i → R q → HasUniqueLiftingProperty i q)
    {X : SSet.{u}} [X.Quasicategory] (p : X ⟶ nerve C)
    (hp : ∀ (M N : C) (f : M ⟶ N), L f → ∀ x : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M →
      ∃ (y : X _⦋0⦌) (e : Edge x y), IsCocartesianLift p e f) :
    IsFactorizationSystem
      {e | (∃ (M N : C) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ L f) ∧ IsCocartesianEdge p e}
      {e | ∃ (M N : C) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ R f} := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have F := isFactorizationSystem_of_exists_isCocartesianEdge X (nerve C) p _ _
    (isFactorizationSystem_nerve h) (by
      rintro x _ ⟨M, N, f, rfl, hf⟩ hx
      obtain ⟨y, e, he, hc⟩ := hp M N f hf x (hx.symm.trans (ComposableArrows.ext₀ rfl))
      refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_, hc⟩
      · have h := e.δ_one_yonedaEquiv_symm
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
        have h := congrArg SSet.yonedaEquiv h
        rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
      · rw [SSet.yonedaEquiv_symm_comp]
        exact congrArg _ he)
  simpa only [Set.mem_ofPred_eq, and_comm] using F

end HigherAlgebra.FactorizationSystems
