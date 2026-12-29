module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Disjoint unions and products of Kan complexes

The file defines the disjoint union `SSet.sigmaFamily` and the product `SSet.piFamily` of a family
of simplicial sets by the formulas for their simplices. The index type and the members of the family
may lie in different universes. For a family in one universe, `HigherToposTheory.sigmaObjEquiv`
gives the same description of the simplices of the coproduct.

A disjoint union is a Kan complex exactly if every member is one. The faces of a horn in a simplex
of positive dimension all lie in the same member, since any two of them share a face or are equal. A
product of Kan complexes is a Kan complex, because horns can be filled in each factor. The theorem
`LeanFormalizations.Quasicategories.kanComplex_pi` does not suffice here, since it needs the index
type and the factors in one universe. Being a Kan complex is also invariant under isomorphism, where
the two simplicial sets may lie in different universes.

The proofs use the description of horns by compatible families of faces.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace SSet

/-- The disjoint union of a family of simplicial sets. -/
@[simps]
def sigmaFamily {α : Type u} (X : α → SSet.{v}) : SSet.{max u v} where
  obj n := Σ a, (X a).obj n
  map s := ↾fun p ↦ ⟨p.1, (X p.1).map s p.2⟩
  map_id _ := by
    ext p
    exacts [rfl, heq_of_eq (Functor.map_id_apply _ _ _)]
  map_comp _ _ := by
    ext p
    exacts [rfl, heq_of_eq (Functor.map_comp_apply _ _ _ _)]

/-- The product of a family of simplicial sets. -/
@[simps]
def piFamily {J : Type w} (X : J → SSet.{v}) : SSet.{max v w} where
  obj n := ∀ j, (X j).obj n
  map s := ↾fun p j ↦ (X j).map s (p j)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact funext fun j ↦ Functor.map_id_apply (X j) n (p j)
  map_comp s t := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact funext fun j ↦ Functor.map_comp_apply (X j) s t (p j)

/-- The condition that the `n`-simplices `x j`, for `j ≠ i`, are the faces of a horn. -/
private def CompatibleFaces (K : SSet.{u}) {n : ℕ} {i : Fin (n + 2)}
    (x : ∀ j (_ : j ≠ i), K _⦋n⦌) : Prop :=
  match n with
  | 0 => True
  | n + 1 => ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      K.δ (k.pred (Fin.ne_zero_of_lt hjk)) (x j hj) =
        K.δ (j.castPred (Fin.ne_last_of_lt hjk)) (x k hk)

private theorem isCompatible_iff_compatibleFaces (K : SSet.{u}) {n : ℕ} {i : Fin (n + 2)}
    (x : ∀ j (_ : j ≠ i), K _⦋n⦌) :
    horn.IsCompatible (fun j hj ↦ yonedaEquiv.symm (x j hj)) ↔ CompatibleFaces K x := by
  obtain _ | n := n
  · exact Iff.rfl
  · refine forall_congr' fun j ↦ forall_congr' fun k ↦ forall_congr' fun hj ↦
      forall_congr' fun hk ↦ forall_congr' fun hjk ↦ ?_
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact yonedaEquiv.symm.injective.eq_iff

private theorem kanComplex_iff_compatibleFaces (K : SSet.{u}) : K.KanComplex ↔
    ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (x : ∀ j (_ : j ≠ i), K _⦋n⦌), CompatibleFaces K x →
      ∃ φ : K _⦋n + 1⦌, ∀ j hj, K.δ j φ = x j hj := by
  rw [KanComplex.iff]
  constructor
  · intro h n i x hx
    obtain ⟨φ, hφ⟩ := h _ ((isCompatible_iff_compatibleFaces K x).2 hx)
    refine ⟨yonedaEquiv φ, fun j hj ↦ yonedaEquiv.symm.injective ?_⟩
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hφ j hj]
  · intro h n i f hf
    obtain ⟨φ, hφ⟩ := h (fun j hj ↦ yonedaEquiv (f j hj))
      ((isCompatible_iff_compatibleFaces K _).1 (by simpa only [Equiv.symm_apply_apply] using hf))
    refine ⟨yonedaEquiv.symm φ, fun j hj ↦ ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hφ, Equiv.symm_apply_apply]

/-- A simplicial set is a Kan complex if it is isomorphic to a Kan complex, which may lie in another
universe. The isomorphism is given by bijections `e n` that commute with the simplicial operators.
-/
theorem KanComplex.of_bijective {K : SSet.{u}} {L : SSet.{v}} (e : ∀ n, K.obj n → L.obj n)
    (he : ∀ n, Function.Bijective (e n))
    (hmap : ∀ {m n} (s : m ⟶ n) x, e n (K.map s x) = L.map s (e m x)) (h : K.KanComplex) :
    L.KanComplex := by
  refine (kanComplex_iff_compatibleFaces L).2 fun n i x hx ↦ ?_
  choose y hy using fun j hj ↦ (he _).2 (x j hj)
  have hc : CompatibleFaces K y := by
    obtain _ | n := n
    · trivial
    · intro j k hj hk hjk
      refine (he _).1 ((hmap _ _).trans (Eq.trans ?_ (hmap _ _).symm))
      rw [hy, hy]
      exact hx j k hj hk hjk
  obtain ⟨φ, hφ⟩ := (kanComplex_iff_compatibleFaces K).1 h y hc
  exact ⟨e _ φ, fun j hj ↦ (hmap _ _).symm.trans ((congrArg _ (hφ j hj)).trans (hy j hj))⟩

/-- A product of Kan complexes is a Kan complex. -/
theorem kanComplex_piFamily {J : Type w} {X : J → SSet.{v}} (h : ∀ j, (X j).KanComplex) :
    (piFamily X).KanComplex := by
  refine (kanComplex_iff_compatibleFaces _).2 fun n i x hx ↦ ?_
  have hc (b) : CompatibleFaces (X b) fun j hj ↦ x j hj b := by
    obtain _ | n := n
    · trivial
    · exact fun j k hj hk hjk ↦ congrFun (hx j k hj hk hjk) b
  choose φ hφ using fun b ↦ (kanComplex_iff_compatibleFaces _).1 (h b) _ (hc b)
  exact ⟨φ, fun j hj ↦ funext fun b ↦ hφ b j hj⟩

private theorem exists_index_of_compatibleFaces {α : Type u} {X : α → SSet.{v}} {n : ℕ}
    {i : Fin (n + 2)} (x : ∀ j (_ : j ≠ i), (sigmaFamily X) _⦋n⦌) (hx : CompatibleFaces _ x) :
    ∃ a, ∃ z : ∀ j (_ : j ≠ i), (X a) _⦋n⦌, ∀ j hj, x j hj = ⟨a, z j hj⟩ := by
  obtain ⟨j₀, h₀⟩ : ∃ j : Fin (n + 2), j ≠ i := exists_ne i
  have key (j) (hj : j ≠ i) : (x j hj).1 = (x j₀ h₀).1 := by
    obtain _ | n := n
    · obtain rfl : j = j₀ := by omega
      rfl
    have aux (j k) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k) : (x j hj).1 = (x k hk).1 := by
      have h := congrArg Sigma.fst (hx j k hj hk hjk)
      exact h
    rcases lt_trichotomy j j₀ with h | rfl | h
    · exact aux _ _ _ _ h
    · rfl
    · exact (aux _ _ _ _ h).symm
  generalize (x j₀ h₀).1 = a at key
  have (j) (hj : j ≠ i) : ∃ z, x j hj = ⟨a, z⟩ := by
    have := key j hj
    generalize x j hj = t at this
    obtain ⟨b, t⟩ := t
    obtain rfl : b = a := this
    exact ⟨t, rfl⟩
  choose z hz using this
  exact ⟨a, z, hz⟩

/-- A disjoint union of simplicial sets is a Kan complex if and only if each of them is one. -/
theorem kanComplex_sigmaFamily_iff {α : Type u} {X : α → SSet.{v}} :
    (sigmaFamily X).KanComplex ↔ ∀ a, (X a).KanComplex := by
  constructor
  · intro h a
    refine (kanComplex_iff_compatibleFaces _).2 fun n i x hx ↦ ?_
    obtain ⟨⟨b, φ⟩, hφ⟩ := (kanComplex_iff_compatibleFaces _).1 h
      (fun j hj ↦ (⟨a, x j hj⟩ : (sigmaFamily X) _⦋n⦌)) (by
        obtain _ | n := n
        · trivial
        · exact fun j k hj hk hjk ↦ Sigma.ext rfl (heq_of_eq (hx j k hj hk hjk)))
    obtain ⟨j₀, h₀⟩ : ∃ j : Fin (n + 2), j ≠ i := exists_ne i
    obtain rfl : b = a := congrArg Sigma.fst (hφ j₀ h₀)
    exact ⟨φ, fun j hj ↦ eq_of_heq (Sigma.mk.inj (hφ j hj)).2⟩
  · intro h
    refine (kanComplex_iff_compatibleFaces _).2 fun n i x hx ↦ ?_
    obtain ⟨a, z, hz⟩ := exists_index_of_compatibleFaces x hx
    obtain ⟨φ, hφ⟩ := (kanComplex_iff_compatibleFaces _).1 (h a) z (by
      obtain _ | n := n
      · trivial
      · intro j k hj hk hjk
        have := hx j k hj hk hjk
        rw [hz, hz] at this
        exact eq_of_heq (Sigma.mk.inj this).2)
    refine ⟨⟨a, φ⟩, fun j hj ↦ Eq.trans ?_ (hz j hj).symm⟩
    exact congrArg (Sigma.mk (β := fun a ↦ (X a) _⦋n⦌) a) (hφ j hj)

end SSet
