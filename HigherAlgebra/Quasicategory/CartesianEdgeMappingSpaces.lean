module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import HigherToposTheory.Chapter2.CartesianEdges
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.FinalObjects
import HigherAlgebra.Quasicategory.DiscreteCone
import HigherAlgebra.Quasicategory.EdgeTransport
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.FiberFinalObjects
import HigherAlgebra.Quasicategory.MappingSpaceProductComposition
import HigherAlgebra.Quasicategory.MappingSpaceProductSigma
import HigherAlgebra.Quasicategory.TransportRelativeLimits
import HigherToposTheory.Chapter5.PresentableFibrations
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter2.CartesianFibrations

/-!
# Cartesian edges and mapping spaces

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category. An edge
`e : x ⟶ y` over `r` is `p`-Cartesian if and only if composition with `e` is an equivalence from the
mapping spaces to `x` over `f` to the mapping spaces to `y` over `f ≫ r`. In the language of
decompositions of mapping spaces, `e` is a decomposition with one member.

Let `p` be a coCartesian fibration and `z` a final object of the fiber over `N`. Then all mapping
spaces to `z` over a morphism with target `N` are contractible. In other words, they decompose along
the empty family.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCartesianEdge IsCocartesianEdge IsCocartesianFibration)
open HigherToposTheory.PresentableFibrations (strictFiber)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsFinal
  homotopyOfCoherentCylinder)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ nerve C}
  {M N R : C}

/-- An edge is Cartesian if and only if composition with it is an equivalence on the mapping spaces
over each morphism. -/
theorem isCartesianEdge_iff_isMappingSpaceProduct {x y : X _⦋0⦌} {e : Edge x y} {r : N ⟶ R}
    (he : EdgeOver p e r) :
    IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge) ↔
      ∀ (z : X _⦋0⦌) (M : C) (f : M ⟶ N), p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M →
        IsMappingSpaceProduct p (fun _ : PUnit.{u + 1} ↦ r) f z x (fun _ ↦ y) fun _ ↦ e := by
  have h (k : (Δ[1] : SSet.{u}) ⟶ X) : 𝟙 _ ≫ k = k := Category.id_comp k
  exact trivialKanFibrations_relativeComparison_iff_isMappingSpaceProduct (k := stdSimplex.δ 0)
    (l := stdSimplex.δ 1) (a := fun _ ↦ 𝟙 _) (by
      rw [stdSimplex.δ_one_eq_const]
      exact LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialVertex 1)
    (Cofan.IsColimit.mk _ (fun c ↦ c.inj PUnit.unit) (fun c j ↦ Category.id_comp _)
      fun c m hm ↦ (Category.id_comp m).symm.trans (hm PUnit.unit))
    (fun _ ↦ e) (fun _ ↦ 𝟙 _) (fun _ ↦ Category.comp_id _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero x))
    (fun _ ↦ h _) (fun _ ↦ he) he.source

/-- The mapping spaces to an object decompose along its degenerate edge. -/
theorem isMappingSpaceProduct_id {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N)
    (f : M ⟶ N) {z : X _⦋0⦌} (hz : p.app (op ⦋0⦌) z = ComposableArrows.mk₀ M) :
    IsMappingSpaceProduct p (fun _ : PUnit.{u + 1} ↦ 𝟙 N) f z x (fun _ ↦ x) fun _ ↦ Edge.id x := by
  have : InnerFibration p :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 inferInstance
  refine (isCartesianEdge_iff_isMappingSpaceProduct (EdgeOver.id hx)).1 ?_ z M f hz
  rw [HigherToposTheory.yonedaEquiv_symm_id_edge]
  exact HigherToposTheory.isPCartesianEdge_const p x

/-- A map between simplicial sets that lift against all monomorphisms is a homotopy equivalence. -/
private theorem hasSimplicialHomotopyInverse_of_rlp_terminal {A B : SSet.{u}} (f : A ⟶ B)
    (hA : (monomorphisms SSet.{u}).rlp (terminal.from A))
    (hB : (monomorphisms SSet.{u}).rlp (terminal.from B)) : HasSimplicialHomotopyInverse f := by
  have := hA (⊥ : B.Subcomplex).ι (monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι (terminal.from A)
    (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨H, h₀, h₁, -⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hA
    (f := f ≫ sq.lift) (g := 𝟙 A) rfl (terminalIsTerminal.hom_ext _ _)
  obtain ⟨H', h₀', h₁', -⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hB
    (f := sq.lift ≫ f) (g := 𝟙 B) rfl (terminalIsTerminal.hom_ext _ _)
  exact ⟨sq.lift, ⟨homotopyOfCoherentCylinder H h₀ h₁⟩, ⟨homotopyOfCoherentCylinder H' h₀' h₁'⟩⟩

/-- Let `p` be a coCartesian fibration and `z` a final object of the fiber over `N`. Then the
mapping spaces to `z` over a morphism with target `N` decompose along the empty family, that is,
they are contractible. -/
theorem isMappingSpaceProduct_of_isFinal_fiber (hp : IsCocartesianFibration p)
    {z : (pullback p (SSet.const (ComposableArrows.mk₀ N) : (Δ[0] : SSet.{u}) ⟶ nerve C)) _⦋0⦌}
    (hz : IsFinal _ z) {J : Type u} [IsEmpty J] {R : J → C} (r : ∀ j, N ⟶ R j) (f : M ⟶ N)
    {w : X _⦋0⦌} (hw : p.app (op ⦋0⦌) w = ComposableArrows.mk₀ M) {y : J → X _⦋0⦌}
    (e : ∀ j, Edge ((pullback.fst p _).app (op ⦋0⦌) z) (y j)) :
    IsMappingSpaceProduct p r f w ((pullback.fst p _).app (op ⦋0⦌) z) y e := by
  let B (j : J) : SSet.{u} := strictFiber p (ComposableArrows.mk₀ (R j))
  let F : strictFiber p (ComposableArrows.mk₀ N) ⟶ ∏ᶜ B := Pi.lift fun j ↦ isEmptyElim j
  obtain ⟨c, ⟨hc, -⟩, -⟩ := existsUnique_discreteCone (J := J)
    ((pullback.fst p _).app (op ⦋0⦌) z) (fun j ↦ isEmptyElim j) fun j ↦ isEmptyElim j
  refine (isRelativeLimitDiagram_iff_isMappingSpaceProduct hc (fun j ↦ isEmptyElim j)
    (fun j ↦ isEmptyElim j) ?_).1 ((isRelativeLimitDiagram_iff_of_isEdgeTransport (J := J) hp
      (g := fun j ↦ isEmptyElim j) (F := F) (H := fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j) z
      hc fun j ↦ isEmptyElim j).2 fun x ↦ ?_) w M f hw
  · exact strictFiber_over z
  · have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
    have := quasicategory_pullback_const p (ComposableArrows.mk₀ N)
    have : (∏ᶜ B).Quasicategory := ⟨fun _ _ _ _ _ ↦
      ⟨Pi.lift fun j ↦ isEmptyElim j, Pi.hom_ext _ _ fun j ↦ isEmptyElim j⟩⟩
    refine hasSimplicialHomotopyInverse_of_rlp_terminal _
      ((LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace _).1
        hz _)
      ((LeanFormalizations.Quasicategories.isFinal_iff_rlp_monomorphisms_rightMappingSpace _).1
        (fun n g _ ↦ ⟨Pi.lift fun j ↦ isEmptyElim j, Pi.hom_ext _ _ fun j ↦ isEmptyElim j⟩) _)

end HigherAlgebra.Quasicategory
