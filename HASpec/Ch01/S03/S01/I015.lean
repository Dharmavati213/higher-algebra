module

public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

@[expose] public section

open CategoryTheory Finset MonoidalCategory Opposite SimplicialThickening
open scoped Simplicial

universe w v

namespace HASpec

/-- Higher Algebra, Notation 1.3.1.15. The homotopy coherent nerve and the simplices `τ_{I,σ}`.

`J n` is the ordered set `[n]`, moved to the universe `v`. `P a b` is the printed `P_{a,b}`. It
consists of the subsets of `[n]` with least element `a` and greatest element `b`, ordered by
inclusion. The simplicial category `ℂ[Δ^n]` is Mathlib's `SimplicialThickening (J n)`, with the
objects `mk a` for `a` in `[n]`.

First part. The mapping space of `ℂ[Δ^n]` from `a` to `b` is identified by `φ` with the nerve of
`P a b`. Here `set t r` is the subset at the vertex `r` of a simplex `t` of the mapping space.
* `φ` keeps the subsets that Mathlib uses.
* The mapping space is empty if `b < a`.
* The identity of `a` is the subset `{a}`, and composition is the union of subsets.

Second part. Let `C` be a simplicial category. `N(C)` is Mathlib's `SimplicialNerve C`. By
definition its `n`-simplices are the simplicial functors from `ℂ[Δ^n]` to `C`. The statement writes
out what these are. The bijection `E` sends a functor `F` to its objects `X a` and its maps from
the nerve of `P a b` to the mapping space from `X a` to `X b`. The image consists of all such
families that respect identities and composition. An operator `α` replaces `X a` by `X (α a)` and
composes the maps with the map that sends a subset to its image under `α`.

Third part. Let `a < b`, and let `i 0 > i 1 > … > i (m - 1)` be elements strictly between them. The
printed `i_j` is `i (j - 1)`, and `a`, `b` are the printed `i₋`, `i₊`. The set `I` consists of all
of these. For a permutation `σ` the printed chain has at the vertex `r` the subset consisting of
`a`, `b` and of `i_{σ(1)}, …, i_{σ(r)}`. The statement says that there is exactly one family `τ` of
simplices with these subsets. The source only introduces the notation. To have a claim that can be
checked, the statement also says that `σ ↦ τ σ` is a bijection from the permutations to the
nondegenerate `m`-simplices whose first vertex is `{a, b}` and whose last vertex is `I`. -/
def coherentNerveChains : Prop :=
  let J (n : ℕ) : Type v := ULift.{v} (Fin (n + 1))
  let P {n : ℕ} (a b : J n) : Type v :=
    {S : Finset (J n) // IsLeast (S : Set (J n)) a ∧ IsGreatest (S : Set (J n)) b}
  ∃ φ : ∀ {n : ℕ} (a b : J n), (mk a ⟶[SSet.{v}] mk b) ≅ nerve (P a b),
    let set {n m : ℕ} {a b : J n} (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (r : Fin (m + 1)) :
        Finset (J n) :=
      (((φ a b).hom.app (op ⦋m⦌) t).obj r).1
    (∀ (n m : ℕ) (a b : J n) (t : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌) (r : Fin (m + 1)),
      (set t r : Set (J n)) = ((t : ComposableArrows (Path a b) m).obj r).I) ∧
    (∀ (n m : ℕ) (a b : J n), b < a → IsEmpty ((mk a ⟶[SSet.{v}] mk b) _⦋m⦌)) ∧
    (∀ (n m : ℕ) (a : J n) (z : (𝟙_ SSet.{v}) _⦋m⦌) (r : Fin (m + 1)),
      set ((eId SSet.{v} (mk a)).app (op ⦋m⦌) z) r = {a}) ∧
    (∀ (n m : ℕ) (a b c : J n) (s : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌)
      (t : (mk b ⟶[SSet.{v}] mk c) _⦋m⦌) (r : Fin (m + 1)),
      set ((eComp SSet.{v} (mk a) (mk b) (mk c)).app (op ⦋m⦌) (s, t)) r = set s r ∪ set t r) ∧
    (∀ (C : Type w) [Category.{v} C] [SimplicialCategory C],
      ∃ E : ∀ n : ℕ, (SimplicialNerve C) _⦋n⦌ ≃
          {x : Σ X : J n → C, ∀ a b : J n, nerve (P a b) ⟶ (X a ⟶[SSet.{v}] X b) //
            (∀ (a : J n) (m : ℕ) (z : (𝟙_ SSet.{v}) _⦋m⦌),
              (x.2 a a).app (op ⦋m⦌) ((φ a a).hom.app (op ⦋m⦌)
                ((eId SSet.{v} (mk a)).app (op ⦋m⦌) z)) =
                  (eId SSet.{v} (x.1 a)).app (op ⦋m⦌) z) ∧
            ∀ (a b c : J n) (m : ℕ) (s : (mk a ⟶[SSet.{v}] mk b) _⦋m⦌)
              (t : (mk b ⟶[SSet.{v}] mk c) _⦋m⦌),
              (x.2 a c).app (op ⦋m⦌) ((φ a c).hom.app (op ⦋m⦌)
                ((eComp SSet.{v} (mk a) (mk b) (mk c)).app (op ⦋m⦌) (s, t))) =
                  (eComp SSet.{v} (x.1 a) (x.1 b) (x.1 c)).app (op ⦋m⦌)
                    ((x.2 a b).app (op ⦋m⦌) ((φ a b).hom.app (op ⦋m⦌) s),
                      (x.2 b c).app (op ⦋m⦌) ((φ b c).hom.app (op ⦋m⦌) t))},
        (∀ (n : ℕ) (F : (SimplicialNerve C) _⦋n⦌),
          (E n F).1 = ⟨fun a => EnrichedFunctor.obj F (mk a),
            fun a b => (φ a b).inv ≫ EnrichedFunctor.map F (mk a) (mk b)⟩) ∧
        ∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (F : (SimplicialNerve C) _⦋n⦌),
          let α' : J m →o J n := α.toOrderHom.uliftMap
          let image (a b : J m) : P a b →o P (α' a) (α' b) :=
            ⟨fun S => ⟨S.1.image α', by
              simpa using ⟨α'.monotone.map_isLeast S.2.1, α'.monotone.map_isGreatest S.2.2⟩⟩,
              fun _ _ h => Finset.image_subset_image h⟩
          (E m ((SimplicialNerve C).map α.op F)).1 =
            ⟨fun a => (E n F).1.1 (α' a), fun a b =>
              nerveMap (image a b).monotone.functor ≫ (E n F).1.2 (α' a) (α' b)⟩) ∧
    ∀ (n m : ℕ) (a b : J n) (i : Fin m → J n), a < b → StrictAnti i →
      (∀ j, a < i j ∧ i j < b) →
        ∃! τ : Equiv.Perm (Fin m) → (mk a ⟶[SSet.{v}] mk b) _⦋m⦌,
          (∀ (σ : Equiv.Perm (Fin m)) (r : Fin (m + 1)),
            set (τ σ) r = {a, b} ∪ {j : Fin m | j.castSucc < r}.image (fun j => i (σ j))) ∧
          Function.Injective τ ∧
          Set.range τ = {t | t ∈ (mk a ⟶[SSet.{v}] mk b).nonDegenerate m ∧
            set t 0 = {a, b} ∧ set t (Fin.last m) = {a, b} ∪ univ.image i}

end HASpec
