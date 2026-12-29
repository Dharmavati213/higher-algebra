module

public import HigherAlgebra.FinitePointed.Fiber
public import HigherAlgebra.Operad.InfinityOperad
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Wedges of finite pointed sets

The wedge of `M` and `N` has the ordinary elements of both. Its projections `wedgeFst` to `M` and
`wedgeSnd` to `N` send the elements of the other summand to the basepoint. Two morphisms `a : R ⟶ M`
and `b : R ⟶ N` have disjoint supports if they send no element to ordinary elements at the same time
(`DisjointSupport`). They are then the components of a unique morphism to the wedge (`wedgeLift`,
`wedge_hom_ext`). So the wedge is a product for pairs of morphisms with disjoint supports. For
example, `⟨2⟩` is the wedge of two copies of `⟨1⟩` with the projections `ρ 0` and `ρ 1`
(`isIso_wedgeLift_ρ`).
-/

@[expose] public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

variable {R M N K L : FinitePointed.{u}}

/-- Morphisms of finite pointed sets agree if they agree on ordinary elements. -/
theorem hom_ext_some {f g : M ⟶ N} (h : ∀ i, f.toFun (some i) = g.toFun (some i)) : f = g := by
  apply Pointed.Hom.ext
  funext x
  rcases x with _ | i
  · exact f.map_point.trans g.map_point.symm
  · exact h i

/-! ### The wedge and its projections -/

/-- The wedge of two finite pointed sets. -/
def wedge (M N : FinitePointed.{u}) : FinitePointed.{u} := FinitePointed.obj (M.arity + N.arity)

/-- The ordinary elements of a wedge are those of the two summands. -/
def wedgeEquiv (M N : FinitePointed.{u}) :
    ULift.{u} (Fin (wedge M N).arity) ≃ ULift.{u} (Fin M.arity) ⊕ ULift.{u} (Fin N.arity) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))

/-- The projection of a wedge to the first summand. -/
def wedgeFst (M N : FinitePointed.{u}) : wedge M N ⟶ M :=
  ⟨fun x ↦ x.bind fun k ↦ Sum.elim some (fun _ ↦ none) (wedgeEquiv M N k), rfl⟩

/-- The projection of a wedge to the second summand. -/
def wedgeSnd (M N : FinitePointed.{u}) : wedge M N ⟶ N :=
  ⟨fun x ↦ x.bind fun k ↦ Sum.elim (fun _ ↦ none) some (wedgeEquiv M N k), rfl⟩

/-- The first projection on ordinary elements. -/
theorem wedgeFst_toFun_some (k : ULift.{u} (Fin (wedge M N).arity)) :
    (wedgeFst M N).toFun (some k) = Sum.elim some (fun _ ↦ none) (wedgeEquiv M N k) := rfl

/-- The second projection on ordinary elements. -/
theorem wedgeSnd_toFun_some (k : ULift.{u} (Fin (wedge M N).arity)) :
    (wedgeSnd M N).toFun (some k) = Sum.elim (fun _ ↦ none) some (wedgeEquiv M N k) := rfl

/-- Only the basepoint of a wedge goes to the basepoint under both projections. -/
theorem eq_none_of_wedgeFst_of_wedgeSnd {x : Option (ULift.{u} (Fin (wedge M N).arity))}
    (h₁ : (wedgeFst M N).toFun x = none) (h₂ : (wedgeSnd M N).toFun x = none) : x = none := by
  rcases x with _ | k
  · rfl
  · rw [wedgeFst_toFun_some] at h₁
    rw [wedgeSnd_toFun_some] at h₂
    rcases hk : wedgeEquiv M N k with i | j <;> rw [hk] at h₁ h₂
    · cases h₁
    · cases h₂

/-- Morphisms to a wedge are determined by their composites with the projections. -/
theorem wedge_hom_ext {f g : R ⟶ wedge M N} (h₁ : f ≫ wedgeFst M N = g ≫ wedgeFst M N)
    (h₂ : f ≫ wedgeSnd M N = g ≫ wedgeSnd M N) : f = g := by
  have key (x y : Option (ULift.{u} (Fin (wedge M N).arity)))
      (h₁ : (wedgeFst M N).toFun x = (wedgeFst M N).toFun y)
      (h₂ : (wedgeSnd M N).toFun x = (wedgeSnd M N).toFun y) : x = y := by
    rcases x with _ | x
    · exact (eq_none_of_wedgeFst_of_wedgeSnd h₁.symm h₂.symm).symm
    rcases y with _ | y
    · exact eq_none_of_wedgeFst_of_wedgeSnd h₁ h₂
    rw [wedgeFst_toFun_some, wedgeFst_toFun_some] at h₁
    rw [wedgeSnd_toFun_some, wedgeSnd_toFun_some] at h₂
    refine congrArg some ((wedgeEquiv M N).injective ?_)
    rcases hx : wedgeEquiv M N x with i | j <;> rcases hy : wedgeEquiv M N y with i' | j' <;>
      rw [hx, hy] at h₁ h₂
    · exact congrArg Sum.inl (Option.some.inj h₁)
    · cases h₁
    · cases h₁
    · exact congrArg Sum.inr (Option.some.inj h₂)
  refine hom_ext_some fun x ↦ key _ _ ?_ ?_
  · exact congrArg (fun f : R ⟶ M ↦ f.toFun (some x)) h₁
  · exact congrArg (fun f : R ⟶ N ↦ f.toFun (some x)) h₂

/-- For an element `i` of the first summand, the morphism `ρ` of the wedge factors through the first
projection. -/
theorem ρ_wedge_of_inl {k : ULift.{u} (Fin (wedge M N).arity)} {i : ULift.{u} (Fin M.arity)}
    (h : wedgeEquiv M N k = Sum.inl i) : ρ (wedge M N) k = wedgeFst M N ≫ ρ M i := by
  refine hom_ext_some fun x ↦ ?_
  change (if some x = some k then _ else _) =
    if (wedgeFst M N).toFun (some x) = some i then _ else _
  refine if_congr ?_ rfl rfl
  rw [wedgeFst_toFun_some]
  constructor
  · intro e
    cases e
    rw [h]
    rfl
  · intro e
    rcases h' : wedgeEquiv M N x with i' | j <;> rw [h'] at e
    · cases e
      exact congrArg some ((wedgeEquiv M N).injective (h'.trans h.symm))
    · cases e

/-- For an element `j` of the second summand, the morphism `ρ` of the wedge factors through the
second projection. -/
theorem ρ_wedge_of_inr {k : ULift.{u} (Fin (wedge M N).arity)} {j : ULift.{u} (Fin N.arity)}
    (h : wedgeEquiv M N k = Sum.inr j) : ρ (wedge M N) k = wedgeSnd M N ≫ ρ N j := by
  refine hom_ext_some fun x ↦ ?_
  change (if some x = some k then _ else _) =
    if (wedgeSnd M N).toFun (some x) = some j then _ else _
  refine if_congr ?_ rfl rfl
  rw [wedgeSnd_toFun_some]
  constructor
  · intro e
    cases e
    rw [h]
    rfl
  · intro e
    rcases h' : wedgeEquiv M N x with i' | j <;> rw [h'] at e
    · cases e
    · cases e
      exact congrArg some ((wedgeEquiv M N).injective (h'.trans h.symm))

/-! ### Morphisms with disjoint supports -/

/-- Each ordinary element goes to the basepoint under at least one of the two morphisms. -/
def DisjointSupport (a : R ⟶ M) (b : R ⟶ N) : Prop :=
  ∀ i, a.toFun (some i) = none ∨ b.toFun (some i) = none

namespace DisjointSupport

/-- The projections of a wedge have disjoint supports. -/
theorem wedge (M N : FinitePointed.{u}) : DisjointSupport (wedgeFst M N) (wedgeSnd M N) := by
  intro k
  rw [wedgeFst_toFun_some, wedgeSnd_toFun_some]
  rcases wedgeEquiv M N k with i | j
  · exact Or.inr rfl
  · exact Or.inl rfl

variable {a : R ⟶ M} {b : R ⟶ N} (h : DisjointSupport a b)

include h

/-- Disjointness of supports is symmetric. -/
theorem symm : DisjointSupport b a := fun i ↦ (h i).symm

/-- Disjointness of supports is preserved by precomposition. -/
theorem precomp (f : K ⟶ R) : DisjointSupport (f ≫ a) (f ≫ b) := fun i ↦ by
  change a.toFun (f.toFun (some i)) = none ∨ b.toFun (f.toFun (some i)) = none
  rcases f.toFun (some i) with _ | k
  · exact Or.inl a.map_point
  · exact h k

/-- Disjointness of supports is preserved by postcomposition. -/
theorem postcomp (f : M ⟶ K) (g : N ⟶ L) : DisjointSupport (a ≫ f) (b ≫ g) := fun i ↦
  (h i).imp (fun h ↦ (congrArg f.toFun h).trans f.map_point)
    (fun h ↦ (congrArg g.toFun h).trans g.map_point)

end DisjointSupport

/-- The morphism to a wedge with components `a` and `b`. If the supports of `a` and `b` are not
disjoint, then `a` has priority. -/
def wedgeLift (a : R ⟶ M) (b : R ⟶ N) : R ⟶ wedge M N :=
  ⟨fun x ↦ (a.toFun x).elim ((b.toFun x).map fun j ↦ (wedgeEquiv M N).symm (Sum.inr j))
    fun i ↦ some ((wedgeEquiv M N).symm (Sum.inl i)), by
      change (a.toFun none).elim ((b.toFun none).map _) _ = none
      rw [show a.toFun none = none from a.map_point, show b.toFun none = none from b.map_point]
      rfl⟩

/-- The value of `wedgeLift` on an element. -/
private theorem wedgeLift_toFun (a : R ⟶ M) (b : R ⟶ N) (x : Option (ULift.{u} (Fin R.arity))) :
    (wedgeLift a b).toFun x =
      (a.toFun x).elim ((b.toFun x).map fun j ↦ (wedgeEquiv M N).symm (Sum.inr j))
        fun i ↦ some ((wedgeEquiv M N).symm (Sum.inl i)) := rfl

/-- The first component of `wedgeLift a b` is `a`. -/
@[reassoc (attr := simp)]
theorem wedgeLift_fst (a : R ⟶ M) (b : R ⟶ N) : wedgeLift a b ≫ wedgeFst M N = a := by
  refine hom_ext_some fun x ↦ ?_
  change (wedgeFst M N).toFun ((wedgeLift a b).toFun (some x)) = _
  rw [wedgeLift_toFun]
  rcases a.toFun (some x) with _ | i
  · rcases b.toFun (some x) with _ | j
    · rfl
    · change (wedgeFst M N).toFun (some _) = none
      rw [wedgeFst_toFun_some, Equiv.apply_symm_apply]
      rfl
  · change (wedgeFst M N).toFun (some _) = _
    rw [wedgeFst_toFun_some, Equiv.apply_symm_apply]
    rfl

/-- The second component of `wedgeLift a b` is `b` if the supports are disjoint. -/
@[reassoc]
theorem wedgeLift_snd {a : R ⟶ M} {b : R ⟶ N} (h : DisjointSupport a b) :
    wedgeLift a b ≫ wedgeSnd M N = b := by
  refine hom_ext_some fun x ↦ ?_
  change (wedgeSnd M N).toFun ((wedgeLift a b).toFun (some x)) = _
  rw [wedgeLift_toFun]
  rcases h x with h | h
  · rw [h]
    rcases b.toFun (some x) with _ | j
    · rfl
    · change (wedgeSnd M N).toFun (some _) = _
      rw [wedgeSnd_toFun_some, Equiv.apply_symm_apply]
      rfl
  · rw [h]
    rcases a.toFun (some x) with _ | i
    · rfl
    · change (wedgeSnd M N).toFun (some _) = none
      rw [wedgeSnd_toFun_some, Equiv.apply_symm_apply]
      rfl

/-- The morphism that sends all elements to the basepoint. -/
private def collapse (M N : FinitePointed.{u}) : M ⟶ N := ⟨fun _ ↦ none, rfl⟩

/-- The first projection of a wedge is an epimorphism. -/
instance epi_wedgeFst (M N : FinitePointed.{u}) : Epi (wedgeFst M N) :=
  have : IsSplitEpi (wedgeFst M N) := .mk' ⟨wedgeLift (𝟙 M) (collapse M N), wedgeLift_fst _ _⟩
  inferInstance

/-- The second projection of a wedge is an epimorphism. -/
instance epi_wedgeSnd (M N : FinitePointed.{u}) : Epi (wedgeSnd M N) :=
  have : IsSplitEpi (wedgeSnd M N) :=
    .mk' ⟨wedgeLift (collapse N M) (𝟙 N), wedgeLift_snd fun _ ↦ Or.inl rfl⟩
  inferInstance

/-! ### The wedge of two copies of `⟨1⟩` -/

/-- The morphisms `ρ` for the two elements of `⟨2⟩` have disjoint supports. -/
theorem disjointSupport_ρ :
    DisjointSupport (ρ (FinitePointed.obj.{u} 2) ⟨0⟩) (ρ (FinitePointed.obj.{u} 2) ⟨1⟩) := by
  rintro ⟨i⟩
  rw [ρ_toFun, ρ_toFun]
  fin_cases i
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The morphism from the wedge of two copies of `⟨1⟩` to `⟨2⟩`. -/
private def fold (M N : FinitePointed.{u}) : wedge M N ⟶ FinitePointed.obj 2 :=
  ⟨fun x ↦ x.bind fun k ↦ some (Sum.elim (fun _ ↦ ⟨0⟩) (fun _ ↦ ⟨1⟩) (wedgeEquiv M N k)), rfl⟩

private theorem fold_toFun_some (k : ULift.{u} (Fin (wedge M N).arity)) :
    (fold M N).toFun (some k) =
      some (Sum.elim (fun _ ↦ ⟨0⟩) (fun _ ↦ ⟨1⟩) (wedgeEquiv M N k)) := rfl

/-- The first component of the fold morphism is the first projection of the wedge. -/
private theorem fold_ρ_zero : fold (FinitePointed.obj.{u} 1) (FinitePointed.obj.{u} 1) ≫ ρ _ ⟨0⟩ =
    wedgeFst _ _ := by
  refine hom_ext_some fun k ↦ ?_
  change (ρ _ _).toFun ((fold _ _).toFun _) = _
  rw [fold_toFun_some, ρ_toFun, wedgeFst_toFun_some]
  rcases wedgeEquiv _ _ k with i | i
  · rw [eq_up_zero i]
    rfl
  · rfl

/-- The second component of the fold morphism is the second projection of the wedge. -/
private theorem fold_ρ_one : fold (FinitePointed.obj.{u} 1) (FinitePointed.obj.{u} 1) ≫ ρ _ ⟨1⟩ =
    wedgeSnd _ _ := by
  refine hom_ext_some fun k ↦ ?_
  change (ρ _ _).toFun ((fold _ _).toFun _) = _
  rw [fold_toFun_some, ρ_toFun, wedgeSnd_toFun_some]
  rcases wedgeEquiv _ _ k with i | i
  · rfl
  · rw [eq_up_zero i]
    rfl

/-- The set `⟨2⟩` is the wedge of two copies of `⟨1⟩`. The projections are the morphisms `ρ`. -/
theorem isIso_wedgeLift_ρ :
    IsIso (wedgeLift (ρ (FinitePointed.obj.{u} 2) ⟨0⟩) (ρ (FinitePointed.obj.{u} 2) ⟨1⟩)) := by
  refine ⟨fold _ _, hom_ext_some ?_, wedge_hom_ext ?_ ?_⟩
  · rintro ⟨i⟩
    change (fold _ _).toFun ((wedgeLift _ _).toFun _) = _
    rw [wedgeLift_toFun, ρ_toFun, ρ_toFun]
    fin_cases i
    · change (fold _ _).toFun (some _) = _
      rw [fold_toFun_some, Equiv.apply_symm_apply]
      rfl
    · change (fold _ _).toFun (some _) = _
      rw [fold_toFun_some, Equiv.apply_symm_apply]
      rfl
  · rw [Category.assoc, wedgeLift_fst, fold_ρ_zero, Category.id_comp]
  · rw [Category.assoc, wedgeLift_snd disjointSupport_ρ, fold_ρ_one, Category.id_comp]

end HigherAlgebra.FinitePointed
