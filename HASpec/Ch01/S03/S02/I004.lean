module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section

open CategoryTheory

universe v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.2.4. Let `A` be an abelian category. The predicate `IsProj` is
the printed definition: composition with every epimorphism `M ⟶ N` is a surjection from the
morphisms `P ⟶ M` to the morphisms `P ⟶ N`. It agrees with Mathlib's `Projective`. The printed
condition that every object receives an epimorphism from a projective object agrees with
Mathlib's `EnoughProjectives`. -/
def enoughProjectives : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A],
    let IsProj (P : A) : Prop := ∀ (M N : A) (p : M ⟶ N), Epi p →
      Function.Surjective (fun f : P ⟶ M => f ≫ p)
    (∀ P : A, IsProj P ↔ Projective P) ∧
    ((∀ M : A, ∃ (P : A) (p : P ⟶ M), IsProj P ∧ Epi p) ↔ EnoughProjectives A)

end HASpec
