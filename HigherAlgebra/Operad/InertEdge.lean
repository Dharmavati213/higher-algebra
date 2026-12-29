module

public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter5.FactorizationSystems
import HigherAlgebra.Operad.DirectSum
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.EquivalenceEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Inert edges

Let `p : X ⟶ N(Fin∗)` be a map to the nerve of the category of finite pointed sets. An edge of `X`
is inert if it is `p`-coCartesian and lies over an inert morphism.

Suppose that `p` has coCartesian lifts of inert morphisms and that its mapping spaces decompose
along the morphisms `ρ N i`. Then an edge `e : x ⟶ y` over an inert morphism to `N` is coCartesian
if and only if its composites with coCartesian lifts of the morphisms `ρ N i` are coCartesian
(`isCocartesianEdge_iff_forall_ρ`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (IsCocartesianEdge nerveEdge)
open HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})

/-- An edge is inert if it is coCartesian and lies over an inert morphism. -/
def IsInertEdge (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (∃ (M N : FinitePointed.{u}) (f : M ⟶ N), e ≫ p = nerveEdge f ∧ IsInert f) ∧
    IsCocartesianEdge p e

variable {p}

/-- For an edge with given source and target, the two ways to say that it lies over a morphism
agree. -/
theorem symm_edge_comp_eq_nerveEdge_iff {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}}
    (f : M ⟶ N) : SSet.yonedaEquiv.symm e.edge ≫ p = nerveEdge f ↔ EdgeOver p e f := by
  rw [SSet.yonedaEquiv_symm_comp]
  exact SSet.yonedaEquiv.symm.injective.eq_iff

/-- An edge with given source and target is inert if and only if it is a coCartesian lift of an
inert morphism. -/
theorem isInertEdge_iff {x y : X _⦋0⦌} {e : Edge x y} :
    IsInertEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∃ (M N : FinitePointed.{u}) (f : M ⟶ N), IsInert f ∧ IsCocartesianLift p e f := by
  simp only [IsInertEdge, symm_edge_comp_eq_nerveEdge_iff, IsCocartesianLift]
  exact ⟨fun ⟨⟨M, N, f, he, hf⟩, hc⟩ ↦ ⟨M, N, f, hf, he, hc⟩,
    fun ⟨M, N, f, hf, he, hc⟩ ↦ ⟨⟨M, N, f, he, hf⟩, hc⟩⟩

variable [X.Quasicategory] {M N : FinitePointed.{u}} {f : M ⟶ N} {x y : X _⦋0⦌} {e : Edge x y}
  {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {c : ∀ i, Edge y (z i)} {d : ∀ i, Edge x (z i)}

/-- Suppose that `p` has coCartesian lifts of inert morphisms and that its mapping spaces decompose
along the morphisms `ρ N i`. Then an edge over an inert morphism is coCartesian if and only if its
composites with coCartesian lifts of the morphisms `ρ N i` are coCartesian. -/
theorem isCocartesianEdge_iff_forall_ρ (h₁ : HasInertLifts p) (h₂ : HasSegalMappingSpaces p)
    (hf : IsInert f) (he : EdgeOver p e f) (hc : ∀ i, IsCocartesianLift p (c i) (ρ N i))
    (τ : ∀ i, Edge.CompStruct e (c i) (d i)) :
    IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ i, IsCocartesianEdge p (SSet.yonedaEquiv.symm (d i).edge) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  refine ⟨fun h i ↦ (isCocartesianEdge_iff_of_compStruct (τ i) h).1 (hc i).2, fun h ↦ ?_⟩
  -- Compare `e` with a coCartesian lift `a` of `f`, whose target is `y'`.
  obtain ⟨y', a, ha⟩ := h₁ M N f hf x he.source
  choose w b hb using fun i ↦ h₁ N _ (ρ N i) (FinitePointed.isInert_ρ N i) y' ha.1.target
  choose b' β using fun i ↦ exists_compStruct a (b i)
  have hb' (i) : IsCocartesianLift p (b' i) (f ≫ ρ N i) :=
    ⟨ha.1.comp (β i).some (hb i).1,
      (isCocartesianEdge_iff_of_compStruct (β i).some ha.2).1 (hb i).2⟩
  -- Change the lifts of the morphisms `ρ N i` at `y'` so that their targets are the `z i`.
  choose v hv υ hv' using fun i ↦ (hb' i).exists_invStruct ⟨he.comp (τ i) (hc i).1, h i⟩
  choose c' γ using fun i ↦ exists_compStruct (b i) (v i)
  have hc' (i) : IsCocartesianLift p (c' i) (ρ N i) := by
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct (v i)).2 (hv i)
    exact ⟨by simpa using (hb i).1.comp (γ i).some (hv' i),
      (isCocartesianEdge_iff_of_compStruct (γ i).some (hb i).2).1
        (isCocartesianEdge_of_isIso_homMk p (v i))⟩
  -- Now `y'` and `y` are direct sums of the `z i`.
  obtain ⟨g, hg, hg₁, hgc, -⟩ := IsDirectSum.exists_invStruct h₂
    (s := y') (e := c') ⟨ha.1.target, hc'⟩ (s' := y) (e' := c) ⟨he.target, hc⟩
  have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).2 hg
  obtain ⟨a', ⟨σ⟩⟩ := exists_compStruct a g
  have key : homMk a' = homMk e := by
    refine (h₂ M N f x y he.source he.target z c hc).homMk_eq
      (by simpa using ha.1.comp σ hg₁) he fun i ↦ ?_
    rw [← homMk_comp_homMk σ, Category.assoc, homMk_comp_homMk (hgc i).some,
      ← homMk_comp_homMk (γ i).some, ← Category.assoc, homMk_comp_homMk (β i).some,
      homMk_comp_homMk (υ i).some, homMk_comp_homMk (τ i)]
  obtain ⟨σ'⟩ := nonempty_compStruct_iff.2 ((homMk_comp_homMk σ).trans key)
  exact (isCocartesianEdge_iff_of_compStruct σ' ha.2).1 (isCocartesianEdge_of_isIso_homMk p g)

end HigherAlgebra.Operad
