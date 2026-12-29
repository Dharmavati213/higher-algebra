module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
-- `import all` unfolds `homotopyHomPrecompose` and `homotopyHomPostcompose`, which are not exposed,
-- to use `homotopyEnrichment_cylinder_naturality`.
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Natural families of coCartesian edges and mapping spaces

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category and `f` a
morphism of `C`. Consider a homotopy over `f` between two maps `k`, `k' : A ⟶ X` that is a
coCartesian edge at each object of `A`, and suppose that `k'` factors through a map `F` from `A` to
the fiber of `p` over the target of `f`. For two objects `x`, `y` of `A` we compare two maps on the
mapping space of `A` from `x` to `y`. One is the action of `F`. The other is the action of `k`
followed by composition with the edge of the family at `y`. The result is that they agree up to a
homotopy equivalence between their targets, which are the mapping space of the fiber and the part
of the mapping space of `X` over `f`.

The proof pulls `p` back along `f`. Over `Δ[1]`, composition with the edge at `x` is an equivalence
of mapping spaces with target in the last fiber, and it relates the two maps by naturality.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose toKanHomotopyCategory
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- The restriction of a homotopy `H` from `g₀` to `g₁` to one vertex `c` is an edge from `g₀ c` to
`g₁ c`. -/
theorem exists_edge_of_cylinder {A P : SSet.{u}} (H : A ⊗ Δ[1] ⟶ P) {g₀ g₁ : A ⟶ P}
    (h₀ : ι₀ ≫ H = g₀) (h₁ : ι₁ ≫ H = g₁) (c : A _⦋0⦌) :
    ∃ e : Edge (g₀.app (op ⦋0⦌) c) (g₁.app (op ⦋0⦌) c),
      SSet.yonedaEquiv.symm e.edge = lift (SSet.const c) (𝟙 _) ≫ H := by
  let T : SSet.Homotopy g₀ g₁ :=
    { h := H
      h₀ := h₀
      h₁ := h₁
      rel := by
        ext d ⟨x, _⟩
        exact x.property.elim }
  exact ⟨_, HigherToposTheory.simplicialHomotopy_component_yoneda T c⟩

section

open HigherToposTheory (rightMappingSpaceHomotopyIso homotopyHomMap homotopyHomPrecompose
  homotopyHomPostcompose homotopyEnrichmentEdge toSimplicialGeometricHomotopyCategory)

/-- An isomorphism between Kan complexes in the localization at the weak equivalences is given by a
homotopy equivalence. -/
private theorem exists_hasSimplicialHomotopyInverse_map_eq {A B : SSet.{u}} [A.KanComplex]
    [B.KanComplex] (Θ : toSimplicialGeometricHomotopyCategory.{u}.obj A ⟶
      toSimplicialGeometricHomotopyCategory.obj B) [IsIso Θ] :
    ∃ θ : A ⟶ B, toSimplicialGeometricHomotopyCategory.map θ = Θ ∧
      HasSimplicialHomotopyInverse θ := by
  obtain ⟨θ, hθ⟩ := HigherToposTheory.surjective_map_into_kan_of_geometric_localization
    toSimplicialGeometricHomotopyCategory Θ
  obtain ⟨θ', hθ'⟩ := HigherToposTheory.surjective_map_into_kan_of_geometric_localization
    toSimplicialGeometricHomotopyCategory (inv Θ)
  refine ⟨θ, hθ, θ', ?_, ?_⟩
  · rw [← HigherToposTheory.map_into_kan_eq_iff_homotopy_of_geometric_localization
      toSimplicialGeometricHomotopyCategory, Functor.map_comp, hθ, hθ', IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id]
  · rw [← HigherToposTheory.map_into_kan_eq_iff_homotopy_of_geometric_localization
      toSimplicialGeometricHomotopyCategory, Functor.map_comp, hθ, hθ', IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id]

/-- The comparison over the base `Δ[1]`. For a natural family of coCartesian edges from `g₀` to
`g₁`, the action of `g₁` on mapping spaces is the action of `g₀` followed by composition with the
family, up to an equivalence. -/
private theorem exists_comparison_over_interval {A P : SSet.{u}} [A.Quasicategory] (q : P ⟶ Δ[1])
    [InnerFibration q] (H : A ⊗ Δ[1] ⟶ P) {g₀ g₁ : A ⟶ P} (h₀ : ι₀ ≫ H = g₀) (h₁ : ι₁ ≫ H = g₁)
    (hH : H ≫ q = snd _ _)
    (hc : ∀ c : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ H))
    [P.Quasicategory] (x y : A _⦋0⦌) (e : Edge (g₀.app (op ⦋0⦌) y) (g₁.app (op ⦋0⦌) y))
    (he : SSet.yonedaEquiv.symm e.edge = lift (SSet.const y) (𝟙 _) ≫ H) :
    ∃ θ : rightMappingSpace (g₁.app (op ⦋0⦌) x) (g₁.app (op ⦋0⦌) y) ⟶
        rightMappingSpace (g₀.app (op ⦋0⦌) x) (g₁.app (op ⦋0⦌) y),
      HasSimplicialHomotopyInverse θ ∧
      Nonempty (SSet.Homotopy (rightMappingSpaceMap g₁ x y ≫ θ)
        (rightMappingSpaceMap g₀ x y ≫ rightMappingSpacePostcompose (g₀.app (op ⦋0⦌) x) e)) := by
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  obtain ⟨d, hd⟩ := exists_edge_of_cylinder H h₀ h₁ x
  have K₁ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (g₁.app (op ⦋0⦌) x) (g₁.app (op ⦋0⦌) y)
  have K₂ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (g₀.app (op ⦋0⦌) x) (g₁.app (op ⦋0⦌) y)
  have hz : q.app (op ⦋0⦌) (g₁.app (op ⦋0⦌) y) = stdSimplex.obj₀Equiv.symm 1 := by
    have : g₁ ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [← h₁, Category.assoc, hH, ι₁_snd]
    exact ConcreteCategory.congr_hom (congr_app this (op ⦋0⦌)) y
  have hpre : IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge d)
      (HigherToposTheory.SimplicialMap.homotopyEnrichmentVertex P (g₁.app (op ⦋0⦌) y))) :=
    HigherToposTheory.isIso_enrichedHomPrecompose_of_cocartesianEdge q d
      (by rw [hd, Category.assoc, hH, CartesianMonoidalCategory.lift_snd])
      (by rw [hd]; exact hc x) hz
  have nat := HigherToposTheory.homotopyEnrichment_cylinder_naturality H g₀ g₁ x y h₀ h₁ d e
    hd.symm he.symm
  change homotopyHomMap g₀ (x := x) (y := y) rfl rfl ≫ homotopyHomPostcompose _
      (homotopyEnrichmentEdge e) = homotopyHomMap g₁ (x := x) (y := y) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge d) _ at nat
  let Θ := (rightMappingSpaceHomotopyIso (g₁.app (op ⦋0⦌) x) (g₁.app (op ⦋0⦌) y)).hom ≫
    homotopyHomPrecompose (homotopyEnrichmentEdge d) _ ≫
    (rightMappingSpaceHomotopyIso (g₀.app (op ⦋0⦌) x) (g₁.app (op ⦋0⦌) y)).inv
  have : IsIso Θ := inferInstance
  obtain ⟨θ, hθ, hinv⟩ := exists_hasSimplicialHomotopyInverse_map_eq Θ
  refine ⟨θ, hinv, ?_⟩
  rw [← HigherToposTheory.map_into_kan_eq_iff_homotopy_of_geometric_localization Q,
    Functor.map_comp, hθ, Functor.map_comp,
    ← cancel_mono (rightMappingSpaceHomotopyIso (g₀.app (op ⦋0⦌) x) (g₁.app (op ⦋0⦌) y)).hom]
  simp only [Θ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [HigherToposTheory.rightMappingSpaceHomotopyIso_naturality_assoc,
    HigherToposTheory.rightMappingSpaceHomotopyIso_postcompose,
    HigherToposTheory.rightMappingSpaceHomotopyIso_naturality_assoc, nat]

end

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} {p : X ⟶ nerve C} {M N : C} {f : M ⟶ N}

/-- The edges of a homotopy over `f` lie over `f`. -/
theorem edgeOver_of_cylinder {A : SSet.{u}} {H : A ⊗ Δ[1] ⟶ X}
    (hp : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) {y : A _⦋0⦌}
    {a b : X _⦋0⦌} {e : Edge a b}
    (he : SSet.yonedaEquiv.symm e.edge = lift (SSet.const y) (𝟙 _) ≫ H) : EdgeOver p e f := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, he, Category.assoc, hp, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- Let `H` be a homotopy over `f` from `k` to a map `F ≫ l` with `F` a map to the fiber of `p` over
`N`, and suppose that `H` is a coCartesian edge at each object. Then the action of `F` on the
mapping space from `x` to `y`, followed by a homotopy equivalence to the part over `f` of a mapping
space of `X`, is homotopic to the action of `k` followed by composition with the edge of `H` at
`y`. -/
theorem exists_comparison_of_cocartesian_cylinder [X.Quasicategory] {A B : SSet.{u}}
    [A.Quasicategory] {k : A ⟶ X} {l : B ⟶ X} {r : B ⟶ Δ[0]}
    (hB : IsPullback l r p (SSet.const (ComposableArrows.mk₀ N)))
    (F : A ⟶ B) (H : A ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = k) (h₁ : ι₁ ≫ H = F ≫ l)
    (hp : H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
    (hc : ∀ c : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H))
    (x y : A _⦋0⦌) (e : Edge (k.app (op ⦋0⦌) y) (l.app (op ⦋0⦌) (F.app (op ⦋0⦌) y)))
    (he : SSet.yonedaEquiv.symm e.edge = lift (SSet.const y) (𝟙 _) ≫ H) :
    ∃ g : rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ⟶
        (mappingSpaceOver p (k.app (op ⦋0⦌) x) (l.app (op ⦋0⦌) (F.app (op ⦋0⦌) y)) f : SSet.{u}),
      HasSimplicialHomotopyInverse g ∧
      Nonempty (SSet.Homotopy (rightMappingSpaceMap F x y ≫ g ≫ (mappingSpaceOver p _ _ f).ι)
        (rightMappingSpaceMap k x y ≫ rightMappingSpacePostcompose (k.app (op ⦋0⦌) x) e)) := by
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨b, hb⟩ : ∃ b : (Δ[1] : SSet.{u}) ⟶ nerve C,
      b = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) := ⟨_, rfl⟩
  have hbe : SSet.yonedaEquiv b = (ComposableArrows.mk₁ f : (nerve C) _⦋1⦌) := by
    rw [hb]
    exact Equiv.apply_symm_apply _ _
  rw [← hb] at hp
  have hb₁ : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ b =
      (SSet.const (ComposableArrows.mk₀ N) : (Δ[0] : SSet.{u}) ⟶ _) := by
    rw [← stdSimplex.δ_zero_eq_const, hb]
    refine (nerve.edgeMk f).δ_zero_yonedaEquiv_symm.trans ?_
    exact SSet.yonedaEquiv_symm_zero _
  -- the base change of `p` along `f`
  let P := pullback p b
  let a : P ⟶ X := pullback.fst p b
  let q : P ⟶ Δ[1] := pullback.snd p b
  have sq : IsPullback a q p b := IsPullback.of_hasPullback p b
  have iq : InnerFibration q := (innerFibration_iff _).2
    (innerFibrations.of_isPullback sq (mem_innerFibrations p))
  have qP : P.Quasicategory := quasicategory_of_innerFibration q
  let W : A ⊗ Δ[1] ⟶ P := sq.lift H (snd _ _) hp
  have hWa : W ≫ a = H := sq.lift_fst _ _ _
  have hWq : W ≫ q = snd _ _ := sq.lift_snd _ _ _
  obtain ⟨j, hja, hjq⟩ : ∃ j : B ⟶ P, j ≫ a = l ∧
      j ≫ q = r ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    have w : l ≫ p = (r ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ b := by
      rw [Category.assoc, hb₁, hB.w]
    exact ⟨sq.lift _ _ w, sq.lift_fst _ _ w, sq.lift_snd _ _ w⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : A ⟶ P, ι₀ ≫ W = g₀ := ⟨_, rfl⟩
  have hga : g₀ ≫ a = k := by rw [← hg₀, Category.assoc, hWa, h₀]
  have hg₁ : ι₁ ≫ W = F ≫ j := by
    apply sq.hom_ext
    · rw [Category.assoc, hWa, h₁, Category.assoc, hja]
    · rw [Category.assoc, hWq, Category.assoc, hjq, ι₁_snd]
      simp [SSet.comp_const]
  subst hga hja
  have hP : IsPullback j r q (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
    refine IsPullback.of_right (h₁₂ := a) (v₁₃ := p) (h₂₂ := b) ?_ hjq sq
    rw [hb₁]
    exact hB
  have v₀ (c : A _⦋0⦌) : q.app (op ⦋0⦌) (g₀.app (op ⦋0⦌) c) = stdSimplex.obj₀Equiv.symm 0 := by
    have : g₀ ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      rw [← hg₀, Category.assoc, hWq, ι₀_snd]
    exact ConcreteCategory.congr_hom (congr_app this (op ⦋0⦌)) c
  have v₁ (c : A _⦋0⦌) : q.app (op ⦋0⦌) (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) c)) =
      stdSimplex.obj₀Equiv.symm 1 := by
    have : (F ≫ j) ≫ q = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      rw [← hg₁, Category.assoc, hWq, ι₁_snd]
    exact ConcreteCategory.congr_hom (congr_app this (op ⦋0⦌)) c
  have hcq (c : A _⦋0⦌) : IsCocartesianEdge q (lift (SSet.const c) (𝟙 _) ≫ W) := by
    refine HigherToposTheory.isCocartesianEdge_of_isPullback sq _ ?_
    rw [Category.assoc, hWa]
    exact hc c
  obtain ⟨e', he'⟩ := exists_edge_of_cylinder W hg₀ hg₁ y
  obtain rfl : e = e'.map a := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [he, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he', Category.assoc, hWa]
  obtain ⟨θ, hθ, ⟨T⟩⟩ := exists_comparison_over_interval q W hg₀ hg₁ hWq hcq x y e' he'
  -- the inclusion of the fiber over the end point
  have hj : IsIso (rightMappingSpaceMap j (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)) := by
    refine isIso_rightMappingSpaceMap_of_isPullback hP _ _
      (nonempty_isTerminal_rightMappingSpace_point _ _).some ?_
    rw [v₁, v₁]
    exact LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
      (le_refl (1 : Fin 2))
  -- the part of the mapping space over `f`
  obtain ⟨m, hm, hmi⟩ := exists_isIso_mappingSpaceOver_of_isPullback sq (g₀.app (op ⦋0⦌) x)
    (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) y)) f
    (by
      rw [v₀, v₁]
      exact LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
        (show (0 : Fin 2) ≤ 1 by decide))
    (fun d ↦ by
      have hd : d.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := by
        have h1 := congrArg stdSimplex.obj₀Equiv (d.src_eq.trans (v₀ x))
        have h2 := congrArg stdSimplex.obj₀Equiv (d.tgt_eq.trans (v₁ y))
        rw [Equiv.apply_symm_apply] at h1 h2
        apply stdSimplex.ext
        intro i
        fin_cases i
        · exact h1
        · exact h2
      rw [hd, ← SSet.yonedaEquiv_comp, Category.id_comp, hbe])
  have iB : InnerFibration r := (innerFibration_iff _).2
    (innerFibrations.of_isPullback hB (mem_innerFibrations p))
  have qB : B.Quasicategory := quasicategory_of_innerFibration r
  have kan {Y : SSet.{u}} [Y.Quasicategory] (a b : Y _⦋0⦌) : (rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  have := kan (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  have := kan (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) y))
  have := kan (g₀.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) y))
  have := kan (a.app (op ⦋0⦌) (g₀.app (op ⦋0⦌) x))
    (a.app (op ⦋0⦌) (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) y)))
  refine ⟨rightMappingSpaceMap j (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ≫ θ ≫ m, ?_, ?_⟩
  · have := (isIso_toKanHomotopyCategory_map_iff_of_kan θ).2 hθ
    refine (isIso_toKanHomotopyCategory_map_iff_of_kan
      (rightMappingSpaceMap j (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ≫ θ ≫ m)).1 ?_
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · refine (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 ?_
    have T' := (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨T⟩
    have nat := HigherToposTheory.rightMappingSpacePostcompose_naturality_in_homotopyCategory a
      (g₀.app (op ⦋0⦌) x) e'
    have e₁ : rightMappingSpaceMap F x y ≫
        (rightMappingSpaceMap j (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ≫ θ ≫ m) ≫
          (mappingSpaceOver p _ _ f).ι =
        (rightMappingSpaceMap (F ≫ j) x y ≫ θ) ≫ rightMappingSpaceMap a (g₀.app (op ⦋0⦌) x)
          (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) y)) := by
      rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, ← hm]
      simp only [Category.assoc]
    refine (congrArg toKanHomotopyCategory.map e₁).trans ?_
    rw [Functor.map_comp, T', Functor.map_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) nat.symm).trans ?_
    rw [← Category.assoc, ← Functor.map_comp,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact (Functor.map_comp _ _ _).symm

end HigherAlgebra.Quasicategory
