module

public import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Direct sums of objects in an ∞-operad

Let `p : X ⟶ N(Fin∗)` be an ∞-operad and `z i` a family of objects over `⟨1⟩`, indexed by the
ordinary elements of `N`. A direct sum of the family is an object `s` over `N` with coCartesian
edges `e i : s ⟶ z i` over the morphisms `ρ N i` (`IsDirectSum`).

Every family has a direct sum, and every object over `N` is the direct sum of a family. Two direct
sums of a family are related by an invertible edge that is compatible with the edges `e i`, and
this edge is unique up to homotopy. The family of a direct sum is unique up to invertible edges.
Let `m` and `n` be the numbers of elements of `M` and `N` other than the base point. Two objects `x`
over `M` and `y` over `N` have a direct sum over `⟨m + n⟩`: it is a direct sum of every family of
`x` followed by every family of `y`.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory HomotopicalAlgebra Limits Opposite SSet
open HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open HigherToposTheory (IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (ρ)

variable {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})

/-- The object `s` with the edges `e i` is a direct sum of the objects `z i`: it lies over `N`, and
the edges `e i` are coCartesian lifts of the morphisms `ρ N i`. -/
def IsDirectSum {N : FinitePointed.{u}} (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (s : X _⦋0⦌)
    (e : ∀ i, Edge s (z i)) : Prop :=
  p.app (op ⦋0⦌) s = ComposableArrows.mk₀ N ∧ ∀ i, IsCocartesianLift p (e i) (ρ N i)

variable {p}

/-- An endomorphism of `N` that is compatible with the morphisms `ρ N i` is the identity. -/
private theorem eq_id_of_comp_ρ {N : FinitePointed.{u}} (f : N ⟶ N)
    (h : ∀ i, f ≫ ρ N i = ρ N i) : f = 𝟙 N := by
  apply Pointed.Hom.ext
  funext x
  change f.toFun x = x
  cases x with
  | none => exact f.map_point
  | some i =>
    refine (FinitePointed.comp_ρ_toFun_eq_some_iff f i ⟨0⟩ _).1 ?_
    rw [h i]
    exact (FinitePointed.comp_ρ_toFun_eq_some_iff (𝟙 N) i ⟨0⟩ _).2 rfl

namespace IsDirectSum

variable {N : FinitePointed.{u}} {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {s s' : X _⦋0⦌}
  {e : ∀ i, Edge s (z i)} {e' : ∀ i, Edge s' (z i)}

/-- An edge between direct sums that is compatible with the edges to the `z i` lies over the
identity. -/
theorem edgeOver_id (h : IsDirectSum p z s e) (h' : IsDirectSum p z s' e') {g : Edge s s'}
    (hg : ∀ i, Nonempty (Edge.CompStruct g (e' i) (e i))) : EdgeOver p g (𝟙 N) := by
  obtain ⟨f, hf⟩ := exists_edgeOver g h.1 h'.1
  rwa [eq_id_of_comp_ρ f fun i ↦ (hf.comp (hg i).some (h'.2 i).1).unique (h.2 i).1] at hf

variable [X.Quasicategory]

/-- Let `a : s ⟶ s'` and `b : s' ⟶ s` be edges over the identity, where `s` is a direct sum. If the
composite of `a` and `b` is compatible with the edges `e i` in the homotopy category, then it is the
identity there. -/
private theorem homMk_comp_homMk_eq_id (h₂ : HasSegalMappingSpaces p) (h : IsDirectSum p z s e)
    {a : Edge s s'} {b : Edge s' s} (ha : EdgeOver p a (𝟙 N)) (hb : EdgeOver p b (𝟙 N))
    (H : ∀ i, (homMk a ≫ homMk b) ≫ homMk (e i) = homMk (e i)) : homMk a ≫ homMk b = 𝟙 _ := by
  obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct a b
  have hc := ha.comp τ hb
  rw [Category.id_comp] at hc
  rw [homMk_comp_homMk τ, ← homMk_id]
  refine (h₂ N N (𝟙 N) s s h.1 h.1 z e h.2).homMk_eq hc (EdgeOver.id h.1) fun i ↦ ?_
  rw [← homMk_comp_homMk τ, H, homMk_id, Category.id_comp]

/-- Two direct sums of the same family are related by an invertible edge over the identity that is
compatible with the edges to the `z i`. Every other compatible edge is homotopic to it. -/
theorem exists_invStruct (h₂ : HasSegalMappingSpaces p) (h : IsDirectSum p z s e)
    (h' : IsDirectSum p z s' e') :
    ∃ g : Edge s s', Nonempty g.InvStruct ∧ EdgeOver p g (𝟙 N) ∧
      (∀ i, Nonempty (Edge.CompStruct g (e' i) (e i))) ∧
      ∀ g' : Edge s s', (∀ i, Nonempty (Edge.CompStruct g' (e' i) (e i))) →
        Nonempty (Edge.CompStruct g (Edge.id s') g') := by
  have P := h₂ N N (𝟙 N) s s' h.1 h'.1 z e' h'.2
  obtain ⟨g, hg, hge⟩ := P.exists_edge e fun i ↦ (Category.id_comp (ρ N i)).symm ▸ (h.2 i).1
  obtain ⟨k, hk, hke⟩ := (h₂ N N (𝟙 N) s' s h'.1 h.1 z e h.2).exists_edge e'
    fun i ↦ (Category.id_comp (ρ N i)).symm ▸ (h'.2 i).1
  refine ⟨g, (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct g).1 ⟨homMk k,
    homMk_comp_homMk_eq_id h₂ h hg hk fun i ↦ ?_, homMk_comp_homMk_eq_id h₂ h' hk hg fun i ↦ ?_⟩,
    hg, hge, fun g' hg' ↦ nonempty_compStruct_iff.2 ?_⟩
  · rw [Category.assoc, nonempty_compStruct_iff.1 (hke i), nonempty_compStruct_iff.1 (hge i)]
  · rw [Category.assoc, nonempty_compStruct_iff.1 (hge i), nonempty_compStruct_iff.1 (hke i)]
  · rw [homMk_id, Category.comp_id]
    refine P.homMk_eq hg (h.edgeOver_id h' hg') fun i ↦ ?_
    rw [nonempty_compStruct_iff.1 (hge i), nonempty_compStruct_iff.1 (hg' i)]

/-- The members of the family of a direct sum are unique up to invertible edges over the identity
that are compatible with the edges of the direct sum. -/
theorem exists_invStruct_component {z' : ULift.{u} (Fin N.arity) → X _⦋0⦌}
    {d : ∀ i, Edge s (z' i)} (h : IsDirectSum p z s e) (h' : IsDirectSum p z' s d) (i) :
    ∃ k : Edge (z i) (z' i), Nonempty k.InvStruct ∧ EdgeOver p k (𝟙 (FinitePointed.obj 1)) ∧
      Nonempty (Edge.CompStruct (e i) k (d i)) := by
  obtain ⟨k, hk, τ, hk'⟩ := (h.2 i).exists_invStruct (h'.2 i)
  exact ⟨k, hk, hk', τ⟩

end IsDirectSum

/-- Every object over `N` is a direct sum of objects over `⟨1⟩`. -/
theorem HasInertLifts.exists_isDirectSum (h₁ : HasInertLifts p) {N : FinitePointed.{u}}
    {s : X _⦋0⦌} (hs : p.app (op ⦋0⦌) s = ComposableArrows.mk₀ N) :
    ∃ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge s (z i)),
      (∀ i, p.app (op ⦋0⦌) (z i) = ComposableArrows.mk₀ (FinitePointed.obj 1)) ∧
        IsDirectSum p z s e := by
  choose z e he using fun i ↦ h₁ N _ (ρ N i) (FinitePointed.isInert_ρ N i) s hs
  exact ⟨z, e, fun i ↦ (he i).1.target, hs, he⟩

variable [X.Quasicategory]

/-- A coCartesian lift followed by an invertible edge over the identity is a coCartesian lift of the
same morphism. -/
private theorem exists_isCocartesianLift_comp {y z z' : X _⦋0⦌} {e : Edge y z}
    {M N : FinitePointed.{u}} {f : M ⟶ N} (h : IsCocartesianLift p e f) {k : Edge z z'}
    (hk : EdgeOver p k (𝟙 N)) (I : k.InvStruct) :
    ∃ e' : Edge y z', IsCocartesianLift p e' f := by
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  obtain ⟨e', ⟨τ⟩⟩ := exists_compStruct e k
  exact ⟨e', by simpa using h.1.comp τ hk, (isCocartesianEdge_iff_of_compStruct τ h.2).1
    ((HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _
        ⟨I.ofEq (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩))⟩

/-- A direct sum of one family is a direct sum of every family with equivalent members. -/
private theorem IsDirectSum.exists_of_invStruct {N : FinitePointed.{u}}
    {z z' : ULift.{u} (Fin N.arity) → X _⦋0⦌} {s : X _⦋0⦌} {e : ∀ i, Edge s (z i)}
    (h : IsDirectSum p z s e) (H : ∀ i, ∃ k : Edge (z i) (z' i), Nonempty k.InvStruct ∧
      EdgeOver p k (𝟙 (FinitePointed.obj 1))) : ∃ e', IsDirectSum p z' s e' := by
  choose k I hk using H
  choose e' he' using fun i ↦ exists_isCocartesianLift_comp (h.2 i) (hk i) (I i).some
  exact ⟨e', h.1, he'⟩

/-- For `x` over `M` and `y` over `N` there is an object over `⟨m + n⟩` that is a direct sum of
every family with direct sum `x` followed by every family with direct sum `y`. -/
theorem exists_isDirectSum_append (h₁ : HasInertLifts p) (h₃ : HasSegalObjects p)
    {M N : FinitePointed.{u}} {x y : X _⦋0⦌} (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) :
    ∃ s : X _⦋0⦌, ∀ (z : ULift.{u} (Fin M.arity) → X _⦋0⦌) (w : ULift.{u} (Fin N.arity) → X _⦋0⦌)
      (a : ∀ i, Edge x (z i)) (b : ∀ j, Edge y (w j)), IsDirectSum p z x a →
      IsDirectSum p w y b → ∃ e, IsDirectSum p (N := FinitePointed.obj (M.arity + N.arity))
        (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down) s e := by
  obtain ⟨z, a, hz, ha⟩ := h₁.exists_isDirectSum hx
  obtain ⟨w, b, hw, hb⟩ := h₁.exists_isDirectSum hy
  obtain ⟨s, e, hs⟩ := h₃ (FinitePointed.obj (M.arity + N.arity))
    (fun k ↦ Fin.append (z ∘ ULift.up) (w ∘ ULift.up) k.down) (by
      rintro ⟨k⟩
      induction k using Fin.addCases with
      | left i => simpa using hz ⟨i⟩
      | right i => simpa using hw ⟨i⟩)
  refine ⟨s, fun z' w' a' b' ha' hb' ↦ IsDirectSum.exists_of_invStruct (e := e) hs ?_⟩
  have cast {c c' d d' : X _⦋0⦌} (hc : c' = c) (hd : d' = d) (H : ∃ k : Edge c d,
      Nonempty k.InvStruct ∧ EdgeOver p k (𝟙 (FinitePointed.obj 1))) : ∃ k : Edge c' d',
      Nonempty k.InvStruct ∧ EdgeOver p k (𝟙 (FinitePointed.obj 1)) := by
    subst hc hd
    exact H
  rintro ⟨k⟩
  induction k using Fin.addCases with
  | left i =>
    obtain ⟨k, hk, hk', _⟩ := ha.exists_invStruct_component ha' ⟨i⟩
    exact cast (Fin.append_left _ _ i) (Fin.append_left _ _ i) ⟨k, hk, hk'⟩
  | right i =>
    obtain ⟨k, hk, hk', _⟩ := hb.exists_invStruct_component hb' ⟨i⟩
    exact cast (Fin.append_right _ _ i) (Fin.append_right _ _ i) ⟨k, hk, hk'⟩

end HigherAlgebra.Operad
