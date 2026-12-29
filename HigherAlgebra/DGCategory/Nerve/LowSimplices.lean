module

public import HigherAlgebra.DGCategory.Nerve.Basic

/-!
# Simplices of the differential graded nerve in dimensions at most two

For a model `M` of the differential graded nerve we describe the simplices of low dimension.
* A vertex is an object, see `NerveModel.vertex`.
* An edge consists of objects `X`, `Y` and a cycle of degree `0` from `X` to `Y`, see
  `NerveModel.edge`.
* A triangle consists of objects `X`, `Y`, `Z`, of three cycles `f`, `g`, `h` of degree `0` for its
  edges, and of an element `z` of degree `1` with `d z = g ∘ f - h`, see `NerveModel.triangle`.

We also compute the faces of edges and triangles, and the degenerate edges.
-/

@[expose] public section

open CategoryTheory Finset
open scoped Simplicial

universe w v u

namespace HigherAlgebra

namespace DGNerve

/-- The ends and the degree of the full subset of an ordinal with two elements. -/
theorem hasEnds_edge : HasEnds ({0, 1} : Finset (Fin (1 + 1))) 0 1 0 := by simp [HasEnds]

/-- The ends and the degree of the subset `{0, 1}` of an ordinal with three elements. -/
theorem hasEnds_zero_one : HasEnds ({0, 1} : Finset (Fin (2 + 1))) 0 1 0 := by simp [HasEnds]

/-- The ends and the degree of the subset `{1, 2}` of an ordinal with three elements. -/
theorem hasEnds_one_two : HasEnds ({1, 2} : Finset (Fin (2 + 1))) 1 2 0 := by simp [HasEnds]

/-- The ends and the degree of the subset `{0, 2}` of an ordinal with three elements. -/
theorem hasEnds_zero_two : HasEnds ({0, 2} : Finset (Fin (2 + 1))) 0 2 0 := by simp [HasEnds]

/-- The ends and the degree of the full subset of an ordinal with three elements. -/
theorem hasEnds_zero_one_two : HasEnds ({0, 1, 2} : Finset (Fin (2 + 1))) 0 2 1 := by
  simp [HasEnds]

/-- An ordinal with one element has no subset with two different ends. -/
theorem not_hasEnds_fin_one {I : Finset (Fin (0 + 1))} {a b : Fin (0 + 1)} {m : ℤ} :
    ¬ HasEnds I a b m := fun h => by
  have := h.2.2.1; grind

/-- An ordinal with two elements has only itself as a subset with two different ends. -/
theorem hasEnds_fin_two {I : Finset (Fin (1 + 1))} {a b : Fin (1 + 1)} {m : ℤ}
    (h : HasEnds I a b m) : I = {0, 1} ∧ a = 0 ∧ b = 1 ∧ m = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have key : ∀ (I : Finset (Fin (1 + 1))) (a b : Fin (1 + 1)), a ∈ I ∧ b ∈ I ∧ a < b →
    I = {0, 1} ∧ a = 0 ∧ b = 1 := by decide
  obtain ⟨rfl, rfl, rfl⟩ := key I a b ⟨h1, h2, h3⟩
  exact ⟨rfl, rfl, rfl, by simp at h5; lia⟩

/-- The subsets with two different ends in an ordinal with three elements. -/
theorem hasEnds_fin_three {I : Finset (Fin (2 + 1))} {a b : Fin (2 + 1)} {m : ℤ}
    (h : HasEnds I a b m) :
    (I = {0, 1} ∧ a = 0 ∧ b = 1 ∧ m = 0) ∨ (I = {1, 2} ∧ a = 1 ∧ b = 2 ∧ m = 0) ∨
    (I = {0, 2} ∧ a = 0 ∧ b = 2 ∧ m = 0) ∨ (I = {0, 1, 2} ∧ a = 0 ∧ b = 2 ∧ m = 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have key : ∀ (I : Finset (Fin (2 + 1))) (a b : Fin (2 + 1)),
    a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) →
    (I = {0, 1} ∧ a = 0 ∧ b = 1) ∨ (I = {1, 2} ∧ a = 1 ∧ b = 2) ∨
    (I = {0, 2} ∧ a = 0 ∧ b = 2) ∨ (I = {0, 1, 2} ∧ a = 0 ∧ b = 2) := by decide
  rcases key I a b ⟨h1, h2, h3, h4⟩ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ <;> simp at h5 <;> simp <;> lia

end DGNerve

namespace DGCategory

open DGNerve

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}

/-- The coherence equation at a subset with two elements says that the element is a cycle. -/
theorem IsCoherent.diff_eq_zero {n : ℕ} {x : D.Family n} (hx : D.IsCoherent x)
    {I : Finset (Fin (n + 1))} {a b : Fin (n + 1)} (h : HasEnds I a b 0) :
    D.diff (x.2 I h) = 0 := by
  rw [← coeff_of x h, (isCoherent_iff x).1 hx _ _ _ _ h, boundary_zero _ _ h]

/-- The coherence equation at a subset with three elements. -/
theorem IsCoherent.diff_eq_comp_sub {n : ℕ} {x : D.Family n} (hx : D.IsCoherent x)
    {I : Finset (Fin (n + 1))} {a b i : Fin (n + 1)} (h : HasEnds I a b 1)
    (hi : i ∈ between I a b) (h1 : HasEnds {a, b} a b 0) (h2 : HasEnds {i, b} i b 0)
    (h3 : HasEnds {a, i} a i 0) :
    D.diff (x.2 I h) = D.comp (add_zero 0) (x.2 {i, b} h2) (x.2 {a, i} h3) - x.2 {a, b} h1 := by
  rw [← coeff_of x h, (isCoherent_iff x).1 hx _ _ _ _ h, boundary_one _ _ h hi, coeff_of x h1,
    coeff_of x h2, coeff_of x h3]

/-- Coherence of a family of dimension `1`. -/
theorem isCoherent_one_iff (x : D.Family 1) :
    D.IsCoherent x ↔ D.diff (x.2 {0, 1} hasEnds_edge) = 0 := by
  refine ⟨fun h => h.diff_eq_zero _, fun h => (isCoherent_iff x).2 fun I a b m s => ?_⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hasEnds_fin_two s
  rwa [boundary_zero _ _ s, coeff_of x s]

/-- Coherence of a family of dimension `2`. -/
theorem isCoherent_two_iff (x : D.Family 2) :
    D.IsCoherent x ↔ D.diff (x.2 {0, 1} hasEnds_zero_one) = 0 ∧
      D.diff (x.2 {1, 2} hasEnds_one_two) = 0 ∧ D.diff (x.2 {0, 2} hasEnds_zero_two) = 0 ∧
      D.diff (x.2 {0, 1, 2} hasEnds_zero_one_two) =
        D.comp (add_zero 0) (x.2 {1, 2} hasEnds_one_two) (x.2 {0, 1} hasEnds_zero_one) -
          x.2 {0, 2} hasEnds_zero_two := by
  constructor
  · exact fun h => ⟨h.diff_eq_zero _, h.diff_eq_zero _, h.diff_eq_zero _,
      h.diff_eq_comp_sub _ (by decide) _ _ _⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine (isCoherent_iff x).2 fun I a b m s => ?_
    rcases hasEnds_fin_three s with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rwa [boundary_zero _ _ s, coeff_of x s]
    · rwa [boundary_zero _ _ s, coeff_of x s]
    · rwa [boundary_zero _ _ s, coeff_of x s]
    · rwa [boundary_one (i := 1) _ _ s (by decide), coeff_of x hasEnds_zero_one,
        coeff_of x hasEnds_one_two, coeff_of x hasEnds_zero_two, coeff_of x s]

/-- The two objects and the morphism of a family of dimension `1`. -/
def edgeData (x : D.Family 1) : Σ X Y : C, (D.Map X Y).X 0 :=
  ⟨x.1 0, x.1 1, x.2 {0, 1} hasEnds_edge⟩

/-- The objects `X`, `Y`, `Z` and the elements `f`, `g`, `h`, `z` of a family of dimension `2`, for
the subsets `{0, 1}`, `{1, 2}`, `{0, 2}` and `{0, 1, 2}`. -/
def triangleData (x : D.Family 2) :
    Σ X Y Z : C, (D.Map X Y).X 0 × (D.Map Y Z).X 0 × (D.Map X Z).X 0 × (D.Map X Z).X 1 :=
  ⟨x.1 0, x.1 1, x.1 2, x.2 {0, 1} hasEnds_zero_one, x.2 {1, 2} hasEnds_one_two,
    x.2 {0, 2} hasEnds_zero_two, x.2 {0, 1, 2} hasEnds_zero_one_two⟩

/-- A family of dimension `1` is given by two objects and one element. -/
theorem edgeData_bijective : Function.Bijective (edgeData (D := D)) := by
  constructor
  · intro x y h
    have a0 : x.1 0 = y.1 0 := congrArg (fun t => t.1) h
    have a1 : x.1 1 = y.1 1 := congrArg (fun t => t.2.1) h
    obtain ⟨X, f⟩ := x
    obtain ⟨Y, g⟩ := y
    obtain rfl : X = Y := by
      funext i; fin_cases i
      · exact a0
      · exact a1
    simp only [edgeData, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    refine family_ext rfl fun I a b m s => heq_of_eq ?_
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hasEnds_fin_two s
    exact h
  · rintro ⟨X, Y, f⟩
    have : ∀ (I : Finset (Fin (1 + 1))) (a b : Fin (1 + 1)) (m : ℤ), HasEnds I a b m →
        ∃ z : (D.Map (![X, Y] a) (![X, Y] b)).X m, HEq z f := by
      intro I a b m s
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hasEnds_fin_two s
      exact ⟨f, HEq.rfl⟩
    choose F hF using this
    refine ⟨⟨![X, Y], fun I {a b m} s => F I a b m s⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (hF _ _ _ _ hasEnds_edge)))

/-- A family of dimension `2` is given by three objects and four elements. -/
theorem triangleData_bijective : Function.Bijective (triangleData (D := D)) := by
  constructor
  · intro x y h
    have a0 : x.1 0 = y.1 0 := congrArg (fun t => t.1) h
    have a1 : x.1 1 = y.1 1 := congrArg (fun t => t.2.1) h
    have a2 : x.1 2 = y.1 2 := congrArg (fun t => t.2.2.1) h
    obtain ⟨X, f⟩ := x
    obtain ⟨Y, g⟩ := y
    obtain rfl : X = Y := by
      funext i; fin_cases i
      · exact a0
      · exact a1
      · exact a2
    simp only [triangleData, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h
    refine family_ext rfl fun I a b m s => heq_of_eq ?_
    rcases hasEnds_fin_three s with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · rintro ⟨X, Y, Z, f, g, h, z⟩
    have : ∀ (I : Finset (Fin (2 + 1))) (a b : Fin (2 + 1)) (m : ℤ), HasEnds I a b m →
        ∃ t : (D.Map (![X, Y, Z] a) (![X, Y, Z] b)).X m, (I = {0, 1} → HEq t f) ∧
          (I = {1, 2} → HEq t g) ∧ (I = {0, 2} → HEq t h) ∧ (I = {0, 1, 2} → HEq t z) := by
      have n1 : ({0, 1} : Finset (Fin (2 + 1))) ≠ {1, 2} := by decide
      have n2 : ({0, 1} : Finset (Fin (2 + 1))) ≠ {0, 2} := by decide
      have n3 : ({0, 1} : Finset (Fin (2 + 1))) ≠ {0, 1, 2} := by decide
      have n4 : ({1, 2} : Finset (Fin (2 + 1))) ≠ {0, 2} := by decide
      have n5 : ({1, 2} : Finset (Fin (2 + 1))) ≠ {0, 1, 2} := by decide
      have n6 : ({0, 2} : Finset (Fin (2 + 1))) ≠ {0, 1, 2} := by decide
      intro I a b m s
      rcases hasEnds_fin_three s with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨f, fun _ => HEq.rfl, fun e => (n1 e).elim, fun e => (n2 e).elim,
          fun e => (n3 e).elim⟩
      · exact ⟨g, fun e => (n1 e.symm).elim, fun _ => HEq.rfl, fun e => (n4 e).elim,
          fun e => (n5 e).elim⟩
      · exact ⟨h, fun e => (n2 e.symm).elim, fun e => (n4 e.symm).elim, fun _ => HEq.rfl,
          fun e => (n6 e).elim⟩
      · exact ⟨z, fun e => (n3 e.symm).elim, fun e => (n5 e.symm).elim,
          fun e => (n6 e.symm).elim, fun _ => HEq.rfl⟩
    choose F hF using this
    refine ⟨⟨![X, Y, Z], fun I {a b m} s => F I a b m s⟩, ?_⟩
    have e1 := eq_of_heq ((hF _ _ _ _ hasEnds_zero_one).1 rfl)
    have e2 := eq_of_heq ((hF _ _ _ _ hasEnds_one_two).2.1 rfl)
    have e3 := eq_of_heq ((hF _ _ _ _ hasEnds_zero_two).2.2.1 rfl)
    have e4 := eq_of_heq ((hF _ _ _ _ hasEnds_zero_one_two).2.2.2 rfl)
    exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
      (Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))))))))

private theorem edgeData_pullback (x : D.Family 2) (α : Fin (1 + 1) →o Fin (2 + 1))
    (hα : Function.Injective α) {I : Finset (Fin (2 + 1))} (hI : univ.image α = I)
    (s : HasEnds I (α 0) (α 1) 0) :
    edgeData (D.pullback α x) = ⟨x.1 (α 0), x.1 (α 1), x.2 I s⟩ := by
  subst hI
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  exact pullback_snd_of_injOn α x hasEnds_edge hα.injOn

namespace NerveModel

variable (M : D.NerveModel)

/-- The object of a vertex. -/
def vertex (s : M.toSSet _⦋0⦌) : C :=
  (M.equiv 0 s).1.1 0

/-- The two objects and the cycle of an edge. -/
def edge (s : M.toSSet _⦋1⦌) : Σ X Y : C, (D.Map X Y).X 0 :=
  edgeData (M.equiv 1 s).1

/-- The objects `X`, `Y`, `Z` and the elements `f`, `g`, `h`, `z` of a triangle. -/
def triangle (s : M.toSSet _⦋2⦌) :
    Σ X Y Z : C, (D.Map X Y).X 0 × (D.Map Y Z).X 0 × (D.Map X Z).X 0 × (D.Map X Z).X 1 :=
  triangleData (M.equiv 2 s).1

/-- The vertices of the nerve are the objects. -/
theorem vertex_bijective : Function.Bijective M.vertex := by
  constructor
  · intro s t h
    refine (M.equiv 0).injective (Subtype.ext (family_ext ?_ fun I a b m s =>
      (not_hasEnds_fin_one s).elim))
    funext i; fin_cases i; exact h
  · intro X
    refine ⟨(M.equiv 0).symm ⟨⟨fun _ => X, fun I {a b m} s => (not_hasEnds_fin_one s).elim⟩,
      fun I a b m s => (not_hasEnds_fin_one s).elim⟩, ?_⟩
    rw [vertex, Equiv.apply_symm_apply]

/-- An edge is determined by its objects and its cycle. -/
theorem edge_injective : Function.Injective M.edge := fun _ _ h =>
  (M.equiv 1).injective (Subtype.ext (edgeData_bijective.1 h))

/-- A triangle is determined by its objects and its elements. -/
theorem triangle_injective : Function.Injective M.triangle := fun _ _ h =>
  (M.equiv 2).injective (Subtype.ext (triangleData_bijective.1 h))

/-- An element of degree `0` comes from an edge exactly when it is a cycle. -/
theorem exists_edge_eq_iff (X Y : C) (f : (D.Map X Y).X 0) :
    (∃ s, M.edge s = ⟨X, Y, f⟩) ↔ (D.Map X Y).d 0 (-1) f = 0 := by
  constructor
  · rintro ⟨s, h⟩
    have h1 := (isCoherent_one_iff _).1 (M.equiv 1 s).2
    rw [edge, edgeData] at h; cases h; exact h1
  · intro hf
    obtain ⟨x, hx⟩ := edgeData_bijective.2 ⟨X, Y, f⟩
    refine ⟨(M.equiv 1).symm ⟨x, (isCoherent_one_iff x).2 ?_⟩, by
      rw [edge, Equiv.apply_symm_apply]; exact hx⟩
    rw [edgeData] at hx; cases hx; exact hf

/-- The elements `f`, `g`, `h`, `z` come from a triangle exactly when `f`, `g`, `h` are cycles and
the differential of `z` is the composite of `g` and `f` minus `h`. -/
theorem exists_triangle_eq_iff (X Y Z : C) (f : (D.Map X Y).X 0) (g : (D.Map Y Z).X 0)
    (h : (D.Map X Z).X 0) (z : (D.Map X Z).X 1) :
    (∃ s, M.triangle s = ⟨X, Y, Z, f, g, h, z⟩) ↔
      (D.Map X Y).d 0 (-1) f = 0 ∧ (D.Map Y Z).d 0 (-1) g = 0 ∧ (D.Map X Z).d 0 (-1) h = 0 ∧
        (D.Map X Z).d 1 0 z = D.comp (add_zero 0) g f - h := by
  constructor
  · rintro ⟨s, h⟩
    have h1 := (isCoherent_two_iff _).1 (M.equiv 2 s).2
    rw [triangle, triangleData] at h; cases h; exact h1
  · intro hf
    obtain ⟨x, hx⟩ := triangleData_bijective.2 ⟨X, Y, Z, f, g, h, z⟩
    refine ⟨(M.equiv 2).symm ⟨x, (isCoherent_two_iff x).2 ?_⟩, by
      rw [triangle, Equiv.apply_symm_apply]; exact hx⟩
    rw [triangleData] at hx; cases hx; exact hf

/-- An edge starts at its face `δ 1` and ends at its face `δ 0`. -/
theorem vertex_δ_of_edge_eq (s : M.toSSet _⦋1⦌) (X Y : C) (f : (D.Map X Y).X 0)
    (h : M.edge s = ⟨X, Y, f⟩) :
    M.vertex (M.toSSet.δ 1 s) = X ∧ M.vertex (M.toSSet.δ 0 s) = Y := by
  rw [edge, edgeData] at h; cases h
  exact ⟨congrArg (fun y => y.1 0) (M.equiv_map _ _ (SimplexCategory.δ 1) s),
    congrArg (fun y => y.1 0) (M.equiv_map _ _ (SimplexCategory.δ 0) s)⟩

/-- The faces `δ 2`, `δ 0` and `δ 1` of a triangle are given by `f`, `g` and `h`. -/
theorem edge_δ_of_triangle_eq (s : M.toSSet _⦋2⦌) (X Y Z : C) (f : (D.Map X Y).X 0)
    (g : (D.Map Y Z).X 0) (h : (D.Map X Z).X 0) (z : (D.Map X Z).X 1)
    (hs : M.triangle s = ⟨X, Y, Z, f, g, h, z⟩) :
    M.edge (M.toSSet.δ 2 s) = ⟨X, Y, f⟩ ∧ M.edge (M.toSSet.δ 0 s) = ⟨Y, Z, g⟩ ∧
      M.edge (M.toSSet.δ 1 s) = ⟨X, Z, h⟩ := by
  rw [triangle, triangleData] at hs; cases hs
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg edgeData (M.equiv_map _ _ (SimplexCategory.δ 2) s)).trans
      (edgeData_pullback _ _ (Fin.succAbove_right_injective (p := 2)) (by decide)
        hasEnds_zero_one)
  · exact (congrArg edgeData (M.equiv_map _ _ (SimplexCategory.δ 0) s)).trans
      (edgeData_pullback _ _ (Fin.succAbove_right_injective (p := 0)) (by decide)
        hasEnds_one_two)
  · exact (congrArg edgeData (M.equiv_map _ _ (SimplexCategory.δ 1) s)).trans
      (edgeData_pullback _ _ (Fin.succAbove_right_injective (p := 1)) (by decide)
        hasEnds_zero_two)

/-- The degenerate edges are the identities. -/
theorem edge_σ (s : M.toSSet _⦋0⦌) :
    M.edge (M.toSSet.σ 0 s) = ⟨M.vertex s, M.vertex s, D.one (M.vertex s)⟩ := by
  refine (congrArg edgeData (M.equiv_map _ _ (SimplexCategory.σ 0) s)).trans ?_
  have h1 : (SimplexCategory.σ (0 : Fin (0 + 1))).toOrderHom 0 = 0 := rfl
  have h2 : (SimplexCategory.σ (0 : Fin (0 + 1))).toOrderHom 1 = 0 := rfl
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
  exact (pullback_snd hasEnds_edge).trans
    (pullbackCoeff_of_eq _ (M.equiv 0 s).1 hasEnds_edge (h1.trans h2.symm) rfl)

end NerveModel

end DGCategory

end HigherAlgebra
