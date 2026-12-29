module

public import HigherAlgebra.Operad.InertEdge
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal

/-!
# Maps of ∞-operads

Let `p : X ⟶ N(Fin∗)` and `q : Y ⟶ N(Fin∗)` be maps to the nerve of the category of finite pointed
sets. A map `F : X ⟶ Y` is a map of ∞-operads from `p` to `q` if it is a map over `N(Fin∗)` that
sends inert edges to inert edges. Identities are maps of ∞-operads, and maps of ∞-operads are closed
under composition.

An inert morphism followed by a morphism `ρ N i` is again of the form `ρ M j` (`exists_comp_ρ_eq`).
If `p` and `q` are ∞-operads, then it is enough to check the condition on the inert edges over the
morphisms `ρ N i` (`forall_isInertEdge_iff_forall_ρ`).
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory (nerveEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (IsInert ρ)

variable {X Y Z : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}} {q : Y ⟶ FinitePointed.nerve.{u}}
  {r : Z ⟶ FinitePointed.nerve.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}

variable (p q F) in
/-- A map over the nerve of the category of finite pointed sets is a map of ∞-operads if it sends
inert edges to inert edges. -/
def IsOperadMap : Prop :=
  F ≫ q = p ∧ ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsInertEdge p e → IsInertEdge q (e ≫ F)

variable (p) in
/-- The identity is a map of ∞-operads. -/
theorem IsOperadMap.id : IsOperadMap p p (𝟙 X) :=
  ⟨Category.id_comp p, fun e he ↦ by rwa [Category.comp_id]⟩

/-- Maps of ∞-operads are closed under composition. -/
theorem IsOperadMap.comp (hF : IsOperadMap p q F) (hG : IsOperadMap q r G) :
    IsOperadMap p r (F ≫ G) :=
  ⟨by rw [Category.assoc, hG.1, hF.1], fun e he ↦ by
    rw [← Category.assoc]
    exact hG.2 _ (hF.2 e he)⟩

/-- If an inert morphism `f` sends `j` to `i`, then `f` followed by `ρ N i` is `ρ M j`. -/
theorem comp_ρ_eq {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    {i : ULift.{u} (Fin N.arity)} {j : ULift.{u} (Fin M.arity)} (h : f.toFun (some j) = some i) :
    f ≫ ρ N i = ρ M j := by
  refine Pointed.Hom.ext (funext fun x ↦ Option.ext fun a ↦ ?_)
  refine (FinitePointed.comp_ρ_toFun_eq_some_iff f i a x).trans
    (Iff.trans ⟨fun hx ↦ (hf i).unique hx h, ?_⟩
      (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 M) j a x).symm)
  rintro rfl
  exact h

/-- An inert morphism to `N` followed by a morphism `ρ N i` is a morphism `ρ M j`. -/
theorem exists_comp_ρ_eq {M N : FinitePointed.{u}} {f : M ⟶ N} (hf : IsInert f)
    (i : ULift.{u} (Fin N.arity)) : ∃ j, f ≫ ρ N i = ρ M j := by
  obtain ⟨x, hx, -⟩ := hf i
  cases x with
  | none => exact absurd (f.map_point.symm.trans hx) (Option.some_ne_none i).symm
  | some j => exact ⟨j, comp_ρ_eq hf hx⟩

/-- A map over the nerve of the category of finite pointed sets preserves the morphism under an
edge. -/
private theorem edgeOver_map (hF : F ≫ q = p) {x y : X _⦋0⦌} {e : Edge x y}
    {M N : FinitePointed.{u}} {f : M ⟶ N} (he : EdgeOver p e f) : EdgeOver q (e.map F) f := by
  subst hF
  exact he

variable [X.Quasicategory] [Y.Quasicategory]

/-- A map over the nerve of the category of finite pointed sets between ∞-operads preserves inert
edges if and only if it preserves the inert edges over the morphisms `ρ N i`. Of the conditions on
∞-operads, only the coCartesian lifts of inert morphisms for `p` and `q` and the decomposition of
the mapping spaces for `q` are needed. -/
theorem forall_isInertEdge_iff_forall_ρ (hp : HasInertLifts p) (hq : HasInertLifts q)
    (hq' : HasSegalMappingSpaces q) (hF : F ≫ q = p) :
    (∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsInertEdge p e → IsInertEdge q (e ≫ F)) ↔
      ∀ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) (e : (Δ[1] : SSet.{u}) ⟶ X),
        e ≫ p = nerveEdge (ρ N i) → IsInertEdge p e → IsInertEdge q (e ≫ F) := by
  refine ⟨fun h _ _ e _ he ↦ h e he, fun h e he ↦ ?_⟩
  have : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨e, rfl⟩ : ∃ d, SSet.yonedaEquiv.symm (Edge.mk' d).edge = e :=
    SSet.yonedaEquiv.symm.surjective e
  obtain ⟨M, N, f, hf, he, hc⟩ := isInertEdge_iff.1 he
  have key {x y : X _⦋0⦌} {d : Edge x y} {L : FinitePointed.{u}} {j} (hd : IsCocartesianLift p d
      (ρ L j)) : IsCocartesianLift q (d.map F) (ρ L j) := by
    refine ⟨edgeOver_map hF hd.1, ?_⟩
    have := (h L j _ ((symm_edge_comp_eq_nerveEdge_iff d _).2 hd.1)
      (isInertEdge_iff.2 ⟨_, _, _, FinitePointed.isInert_ρ L j, hd⟩)).2
    rwa [SSet.yonedaEquiv_symm_comp] at this
  choose z c hz using fun i ↦ hp N _ (ρ N i) (FinitePointed.isInert_ρ N i) _ he.target
  choose d τ using fun i ↦ exists_compStruct (Edge.mk' e) (c i)
  have hF' := edgeOver_map hF he
  rw [SSet.yonedaEquiv_symm_comp]
  refine isInertEdge_iff.2 ⟨M, N, f, hf, hF', (isCocartesianEdge_iff_forall_ρ hq hq' hf hF'
    (fun i ↦ key (hz i)) fun i ↦ (τ i).some.map F).2 fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_comp_ρ_eq hf i
  exact (key ⟨hj ▸ he.comp (τ i).some (hz i).1,
    (isCocartesianEdge_iff_of_compStruct (τ i).some hc).1 (hz i).2⟩).2

end HigherAlgebra.Operad
