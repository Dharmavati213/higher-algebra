module

public import HASpec.Ch04.S05.S01.I003

open CategoryTheory Opposite SSet
open HASpec.Ch04S05S01
open scoped Simplicial

universe u

/-- Higher Algebra, Construction 4.2.2.6 (September 2017, pp. 514–515).
The pointed set of cuts of [n] consists of its lower sets. The empty set is the
basepoint and the full set is the unique module input. A nonempty cut is indexed
here by its greatest element, so its zero-based label i corresponds to i + 1 in
the book. The action is inverse image. Each fiber over a nonempty cut is ordered
by inclusion.

We compare the existing LM operators of 4.5.1.3 with these set-theoretic data
and require their functor on the opposite simplex category to induce the left
endpoint of the existing transformation γ of 4.2.2.8. -/
@[expose] public def HASpec.leftCutConstruction : Prop :=
  let cut (n : ℕ) (x : Option (ULift.{u} (Fin (n + 1)))) : Set (Fin (n + 1)) :=
    x.elim ∅ (fun i ↦ Set.Iic i.down)
  let act {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) := (LMHom.toAssoc (lcutHom.{u} α)).toFinStar.toFun
  (∀ n : ℕ, Function.Injective (cut n) ∧
    (∀ U, (∃ x, cut n x = U) ↔ IsLowerSet U) ∧
    ∀ i, i ∈ (γObj.{u} n 0).marked ↔ cut n (some i) = Set.univ) ∧
  (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
    (∀ x, cut m (act α x) = α.toOrderHom ⁻¹' cut n x) ∧
    ∀ i j k, act α (some i) = some k → act α (some j) = some k →
      ((LMHom.toAssoc (lcutHom.{u} α)).lt i j ↔ cut n (some i) ⊂ cut n (some j))) ∧
  ∃ (L : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ LMOperad.{u})
    (h : ∀ n : ℕ, L.obj (AsSmall.up.obj (op ⦋n⦌)) = γObj.{u} n 0),
    (∀ (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌),
      eqToHom (h n).symm ≫ L.map (AsSmall.up.map α.op) ≫ eqToHom (h m) = lcutHom.{u} α) ∧
    nerveMap L = (ι₀ : deltaOpNerve.{u} ⟶ _) ≫ γMap.{u}
