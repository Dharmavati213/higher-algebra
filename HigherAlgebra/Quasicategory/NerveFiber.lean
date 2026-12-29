module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherToposTheory.Chapter2.CocartesianEdges
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpacePullback
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion

/-!
# Fibers over the nerve of a category

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category. The fiber
`nerveFiber p M` over an object `M` is the strict pullback of `p` along the vertex `M`. It is a
quasicategory. Its objects are the objects of `X` over `M`, its edges are the edges over the
identity of `M`, and its mapping spaces are the parts of the mapping spaces of `X` over this
identity. An edge of the fiber with coCartesian image in `X` is invertible.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}}

/-- The fiber of `p : X ⟶ N(C)` over the object `M`, as a strict pullback. It is reducibly equal to
`HigherToposTheory.vertexFibre p (ComposableArrows.mk₀ M)`, so lemmas for either form apply to both.
That definition is not imported here because its module has a large public import. -/
noncomputable abbrev nerveFiber (p : X ⟶ nerve C) (M : C) : SSet.{u} :=
  pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ nerve C)

/-- The inclusion of the fiber over `M`. -/
noncomputable abbrev nerveFiberι (p : X ⟶ nerve C) (M : C) : nerveFiber p M ⟶ X :=
  pullback.fst p _

variable {p : X ⟶ nerve C} {M : C}

private theorem innerFibration_nerveFiber_snd [X.Quasicategory] : InnerFibration
    (pullback.snd p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ nerve C)) := by
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  exact (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (mem_innerFibrations p))

/-- The fibers of a quasicategory over the nerve of a category are quasicategories. -/
instance quasicategory_nerveFiber [X.Quasicategory] (p : X ⟶ nerve C) (M : C) :
    (nerveFiber p M).Quasicategory :=
  have := innerFibration_nerveFiber_snd (p := p) (M := M)
  quasicategory_of_innerFibration
    (pullback.snd p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ nerve C))

/-- The objects of the fiber over `M` lie over `M`. -/
theorem nerveFiber_over (x : (nerveFiber p M) _⦋0⦌) :
    p.app (op ⦋0⦌) ((nerveFiberι p M).app (op ⦋0⦌) x) = ComposableArrows.mk₀ M :=
  ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
    (g := (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ nerve C))) (op ⦋0⦌)) x

/-- The edges of the fiber over `M` lie over the identity of `M`. -/
theorem edgeOver_map_nerveFiberι {a b : (nerveFiber p M) _⦋0⦌} (k : Edge a b) :
    EdgeOver p (k.map (nerveFiberι p M)) (𝟙 M) := by
  have h := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p)
    (g := (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ nerve C))) (op ⦋1⦌)) k.edge
  exact h.trans (nerve.σ₀_mk₀_eq M)

/-- Two objects of the fiber agree if their images in `X` agree. -/
theorem nerveFiber_vertex_ext {a b : (nerveFiber p M) _⦋0⦌}
    (h : (nerveFiberι p M).app (op ⦋0⦌) a = (nerveFiberι p M).app (op ⦋0⦌) b) : a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An object of `X` over `M` is an object of the fiber. -/
theorem exists_nerveFiber_vertex {x : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) :
    ∃ y : (nerveFiber p M) _⦋0⦌, (nerveFiberι p M).app (op ⦋0⦌) y = x :=
  ⟨_, HigherToposTheory.strictFiberVertex_fst p x hx⟩

/-- An edge of `X` over the identity of `M` between objects of the fiber is an edge of the fiber. -/
theorem exists_nerveFiber_edge {a b : (nerveFiber p M) _⦋0⦌}
    (k : Edge ((nerveFiberι p M).app (op ⦋0⦌) a) ((nerveFiberι p M).app (op ⦋0⦌) b))
    (hk : EdgeOver p k (𝟙 M)) :
    ∃ l : Edge a b, (nerveFiberι p M).app (op ⦋1⦌) l.edge = k.edge := by
  have w : SSet.yonedaEquiv.symm k.edge ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (ComposableArrows.mk₀ M) := by
    refine Eq.trans ?_ (SSet.comp_const _ _).symm
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
    exact Eq.trans hk (nerve.σ₀_mk₀_eq M).symm
  let g := pullback.lift _ _ w
  have hg : (nerveFiberι p M).app (op ⦋1⦌) (SSet.yonedaEquiv g) = k.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv g) (nerveFiber_vertex_ext ?_) (nerveFiber_vertex_ext ?_), hg⟩
  · exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hg).trans k.src_eq)
  · exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hg).trans k.tgt_eq)

/-- An edge of a fiber whose image is coCartesian is invertible. -/
theorem nonempty_invStruct_of_nerveFiber_edge [X.Quasicategory] {a b : (nerveFiber p M) _⦋0⦌}
    (k : Edge a b)
    (h : IsCocartesianEdge p (SSet.yonedaEquiv.symm ((nerveFiberι p M).app (op ⦋1⦌) k.edge))) :
    Nonempty k.InvStruct := by
  let s := pullback.snd p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ nerve C)
  have : InnerFibration s := innerFibration_nerveFiber_snd
  refine nonempty_invStruct_of_isCocartesianEdge (p := s) k ?_ ?_
  · refine HigherToposTheory.isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p _) _ ?_
    rwa [SSet.yonedaEquiv_symm_comp]
  · refine ⟨(Edge.InvStruct.invStructId (s.app (op ⦋0⦌) a)).ofEq ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The mapping spaces of the fiber of `p : X ⟶ N(C)` over `M` are the parts over the identity of
`M` of the mapping spaces of `X`. -/
theorem exists_isIso_mappingSpaceOver_nerveFiber (x y : (nerveFiber p M) _⦋0⦌) :
    ∃ l : rightMappingSpace x y ⟶ (mappingSpaceOver p ((nerveFiberι p M).app (op ⦋0⦌) x)
        ((nerveFiberι p M).app (op ⦋0⦌) y) (𝟙 M) : SSet.{u}),
      l ≫ (mappingSpaceOver p _ _ (𝟙 M)).ι = rightMappingSpaceMap (nerveFiberι p M) x y ∧
        IsIso l :=
  exists_isIso_mappingSpaceOver_of_isPullback (IsPullback.of_hasPullback p _) x y (𝟙 M)
    (nonempty_isTerminal_rightMappingSpace_point _ _).some fun _ ↦ nerve.σ₀_mk₀_eq M

end HigherAlgebra.Quasicategory
