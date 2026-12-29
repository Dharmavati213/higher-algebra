module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.ReedyCategory

public section

open CategoryTheory HigherToposTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- In a square of finite pointed sets with inert left edge and active right edge,
there is a unique diagonal filler. -/
theorem hasUniqueLiftingProperty_of_inert_active {A B X Y : FinitePointed.{u}}
    (i : A ⟶ B) (p : X ⟶ Y)
    (hi : ∀ b : ULift.{u} (Fin B.arity),
      ∃! a : Option (ULift.{u} (Fin A.arity)), i.toFun a = some b)
    (hp : p.toFun ⁻¹' {none} = {none}) :
    HasUniqueLiftingProperty i p := by
  -- Choose the unique preimage of each ordinary point and fix the basepoint.
  choose t ht using fun b => (hi b).exists
  let s : B ⟶ A := ⟨fun b => b.elim none t, rfl⟩
  have hs : s ≫ i = 𝟙 B := by
    apply Pointed.Hom.ext
    funext b
    cases b with
    | none => exact i.map_point
    | some b => exact ht b
  apply hasUniqueLiftingProperty_iff.mpr
  intro f g sq
  refine ⟨s ≫ f, ⟨?_, ?_⟩, ?_⟩
  · apply Pointed.Hom.ext
    funext a
    change f.toFun (s.toFun (i.toFun a)) = f.toFun a
    cases h : i.toFun a with
    | none =>
      -- Activity forces f to kill every input killed by i.
      have e : p.toFun (f.toFun a) = g.toFun (i.toFun a) :=
        congrArg (fun k : A ⟶ Y => k.toFun a) sq.w
      rw [h] at e
      have hx : f.toFun a ∈ p.toFun ⁻¹' {none} := e.trans g.map_point
      rw [hp] at hx
      exact f.map_point.trans (show f.toFun a = none from hx).symm
    | some b => exact congrArg f.toFun ((hi b).unique (ht b) h)
  · rw [Category.assoc, sq.w, ← Category.assoc, hs, Category.id_comp]
  · intro d hd
    rw [← hd.1, ← Category.assoc, hs, Category.id_comp]

end HigherAlgebra.FinitePointed
