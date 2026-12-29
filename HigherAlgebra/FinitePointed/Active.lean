module

public import HigherAlgebra.FinitePointed.Defs

public section

open CategoryTheory

universe u

namespace HigherAlgebra.FinitePointed

/-- A pointed map is active exactly when it restricts to a function on ordinary points. -/
theorem active_iff_exists (X Y : FinitePointed.{u}) (f : X ⟶ Y) :
    f.toFun ⁻¹' {none} = {none} ↔
      ∃ a : ULift.{u} (Fin X.arity) → ULift.{u} (Fin Y.arity),
        ∀ i, f.toFun (some i) = some (a i) := by
  constructor
  · intro hf
    have ordinary (i : ULift.{u} (Fin X.arity)) : f.toFun (some i) ≠ none := by
      intro h
      have hx : some i ∈ f.toFun ⁻¹' {none} := h
      rw [hf] at hx
      exact Option.some_ne_none i hx
    choose a ha using fun i => Option.ne_none_iff_exists.mp (ordinary i)
    exact ⟨a, fun i => (ha i).symm⟩
  · rintro ⟨a, ha⟩
    ext x
    change f.toFun x = none ↔ x = none
    cases x with
    | none => exact iff_of_true f.map_point rfl
    | some i => simp [ha i]

/-- Every function on ordinary points extends uniquely to a pointed map. -/
theorem existsUnique_of_function (X Y : FinitePointed.{u})
    (a : ULift.{u} (Fin X.arity) → ULift.{u} (Fin Y.arity)) :
    ∃! f : X ⟶ Y, ∀ i, f.toFun (some i) = some (a i) := by
  refine ⟨typeToPointed.map (TypeCat.ofHom a), fun _ => rfl, ?_⟩
  intro f hf
  apply Pointed.Hom.ext
  funext x
  cases x with
  | none => exact f.map_point
  | some i => exact hf i

/-- A pointed isomorphism reflects the basepoint. -/
theorem active_iso (X Y : FinitePointed.{u}) (e : X ≅ Y) :
    e.hom.toFun ⁻¹' {none} = {none} := by
  ext x
  change e.hom.toFun x = none ↔ x = none
  refine ⟨fun h => ?_, fun h => h.symm ▸ e.hom.map_point⟩
  have hx : e.inv.toFun (e.hom.toFun x) = x :=
    congrArg (fun k : X ⟶ X => k.toFun x) e.hom_inv_id
  rw [h] at hx
  exact hx.symm.trans e.inv.map_point

/-- Active pointed maps are closed under composition. -/
theorem active_comp (X Y Z : FinitePointed.{u}) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : f.toFun ⁻¹' {none} = {none}) (hg : g.toFun ⁻¹' {none} = {none}) :
    (f ≫ g).toFun ⁻¹' {none} = {none} := by
  change f.toFun ⁻¹' (g.toFun ⁻¹' {none}) = {none}
  rw [hg, hf]

end HigherAlgebra.FinitePointed
