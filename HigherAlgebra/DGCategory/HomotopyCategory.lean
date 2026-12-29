module

public import HigherAlgebra.DGCategory.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homotopy category of a differential graded category

Let `D` be a differential graded category over `k` with objects `C`. The cycles of degree `0` are
closed under composition, and the composition is compatible with boundaries. So there is a category
`D.homotopyCategory` with objects `C`, whose morphisms are the classes of cycles of degree `0`
modulo boundaries. The module of these classes is isomorphic to Mathlib's homology of the complex
`D.Map X Y` in degree `0`.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace HigherAlgebra

variable {k : Type u} [CommRing k]

/-- Mathlib's homology of a chain complex of modules in degree `0` is the module of cycles modulo
boundaries. The class of a cycle `f` corresponds to its homology class. -/
theorem exists_cyclesQuotientEquivHomology (K : ChainComplex (ModuleCat.{v} k) ℤ) :
    ∃ η : ((LinearMap.ker (K.d 0 (-1)).hom) ⧸ (LinearMap.range (K.d 1 0).hom).comap
        (LinearMap.ker (K.d 0 (-1)).hom).subtype) ≃ₗ[k] K.homology 0,
      ∀ (z : K.cycles 0) (f : LinearMap.ker (K.d 0 (-1)).hom),
        K.iCycles 0 z = f.1 → η (Submodule.Quotient.mk f) = K.homologyπ 0 z := by
  let e := K.isoSc' 1 0 (-1) (by simp) (by simp)
  let L := (K.sc' 1 0 (-1)).moduleCatLeftHomologyData
  let L' : (K.sc 0).LeftHomologyData := .ofIso e.symm L
  refine ⟨(Submodule.quotEquivOfEq _ _ (LinearMap.range_codRestrict _ _ _).symm).trans
    L'.homologyIso.symm.toLinearEquiv, fun z f h => ?_⟩
  have hz : L'.cyclesIso.inv f = z := by
    refine (ModuleCat.mono_iff_injective (K.iCycles 0)).1 inferInstance ?_
    rw [h]
    exact ConcreteCategory.congr_hom L'.cyclesIso_inv_comp_iCycles f
  rw [← hz]
  exact ConcreteCategory.congr_hom L'.π_comp_homologyIso_inv f

namespace DGCategory

variable {C : Type w} (D : DGCategory.{w, v} k C)

/-- The module of cycles of degree `0`. -/
abbrev zeroCycles (X Y : C) : Submodule k ((D.Map X Y).X 0) :=
  LinearMap.ker ((D.Map X Y).d 0 (-1)).hom

/-- The boundaries, as a submodule of the cycles of degree `0`. -/
abbrev zeroBoundaries (X Y : C) : Submodule k (D.zeroCycles X Y) :=
  (LinearMap.range ((D.Map X Y).d 1 0).hom).comap (D.zeroCycles X Y).subtype

/-- The morphisms of the homotopy category, cycles of degree `0` modulo boundaries. -/
abbrev HomotopyHom (X Y : C) : Type v :=
  D.zeroCycles X Y ⧸ D.zeroBoundaries X Y

variable {D}

/-- Boundaries are cycles. -/
theorem d_mem_zeroCycles {X Y : C} (z : (D.Map X Y).X 1) :
    (D.Map X Y).d 1 0 z ∈ D.zeroCycles X Y := by
  change (D.Map X Y).d 0 (-1) ((D.Map X Y).d 1 0 z) = 0
  rw [← ConcreteCategory.comp_apply, (D.Map X Y).d_comp_d]
  rfl

/-- Two cycles have the same class exactly when their difference is a boundary. -/
theorem homotopyClass_eq_iff {X Y : C} (f g : D.zeroCycles X Y) :
    (Submodule.Quotient.mk f : D.HomotopyHom X Y) = Submodule.Quotient.mk g ↔
      ∃ z : (D.Map X Y).X 1, (D.Map X Y).d 1 0 z = f.1 - g.1 :=
  Submodule.Quotient.eq _

variable (D) in
/-- The identity of an object, as a cycle. -/
def oneCycle (X : C) : D.zeroCycles X X :=
  ⟨D.one X, D.d_one X⟩

/-- The composition of cycles of degree `0`. -/
def compCycles {X Y Z : C} :
    D.zeroCycles Y Z →ₗ[k] D.zeroCycles X Y →ₗ[k] D.zeroCycles X Z :=
  LinearMap.mk₂ k (fun g f => ⟨D.comp (add_zero 0) g.1 f.1, by
      have hg : (D.Map Y Z).d 0 (0 - 1) g.1 = 0 := g.2
      have hf : (D.Map X Y).d 0 (0 - 1) f.1 = 0 := f.2
      refine (D.leibniz (add_zero 0) g.1 f.1).trans ?_
      rw [hg, hf, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

/-- The composite of a boundary and a cycle is a boundary. -/
theorem compCycles_mem_zeroBoundaries_left {X Y Z : C} {g : D.zeroCycles Y Z}
    (hg : g ∈ D.zeroBoundaries Y Z) (f : D.zeroCycles X Y) :
    compCycles g f ∈ D.zeroBoundaries X Z := by
  obtain ⟨y, hy : (D.Map Y Z).d 1 (1 - 1) y = g.1⟩ := hg
  have hf : (D.Map X Y).d 0 (0 - 1) f.1 = 0 := f.2
  refine ⟨D.comp (add_zero 1) y f.1, (D.leibniz (add_zero 1) y f.1).trans ?_⟩
  rw [hf, map_zero, smul_zero, add_zero, hy]
  rfl

/-- The composite of a cycle and a boundary is a boundary. -/
theorem compCycles_mem_zeroBoundaries_right {X Y Z : C} (g : D.zeroCycles Y Z)
    {f : D.zeroCycles X Y} (hf : f ∈ D.zeroBoundaries X Y) :
    compCycles g f ∈ D.zeroBoundaries X Z := by
  obtain ⟨z, hz : (D.Map X Y).d 1 (1 - 1) z = f.1⟩ := hf
  have hg : (D.Map Y Z).d 0 (0 - 1) g.1 = 0 := g.2
  refine ⟨D.comp (zero_add 1) g.1 z, (D.leibniz (zero_add 1) g.1 z).trans ?_⟩
  rw [hg, map_zero, LinearMap.zero_apply, zero_add, hz, Int.negOnePow_zero, one_smul]
  rfl

/-- The composition in the homotopy category. -/
def homotopyComp {X Y Z : C} :
    D.HomotopyHom Y Z →ₗ[k] D.HomotopyHom X Y →ₗ[k] D.HomotopyHom X Z :=
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _
      (compCycles.compr₂ (D.zeroBoundaries X Z).mkQ).flip fun _ hf => LinearMap.ext fun g =>
        (Submodule.Quotient.mk_eq_zero _).2 (compCycles_mem_zeroBoundaries_right g hf)))
    fun _ hg => LinearMap.ext fun f => by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
      exact (Submodule.Quotient.mk_eq_zero _).2 (compCycles_mem_zeroBoundaries_left hg f)

/-- The composite of two classes is the class of the composite. -/
@[simp]
theorem homotopyComp_mk {X Y Z : C} (g : D.zeroCycles Y Z) (f : D.zeroCycles X Y) :
    homotopyComp (Submodule.Quotient.mk g : D.HomotopyHom Y Z) (Submodule.Quotient.mk f) =
      (Submodule.Quotient.mk (compCycles g f) : D.HomotopyHom X Z) :=
  rfl

variable (D) in
/-- There is exactly one composition of classes that is given by the composition of cycles. -/
theorem existsUnique_homotopyComp :
    ∃! c : ∀ X Y Z : C, D.HomotopyHom Y Z → D.HomotopyHom X Y → D.HomotopyHom X Z,
      ∀ (X Y Z : C) (g : D.zeroCycles Y Z) (f : D.zeroCycles X Y),
        c X Y Z (Submodule.Quotient.mk g) (Submodule.Quotient.mk f) =
          Submodule.Quotient.mk (compCycles g f) := by
  refine ⟨fun X Y Z g f => homotopyComp g f, fun _ _ _ _ _ => rfl, fun c hc => ?_⟩
  funext X Y Z g f
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact hc X Y Z g f

variable (D) in
/-- The homotopy category of a differential graded category. The composite `f ≫ g` in Mathlib's
notation is `homotopyComp g f`. This is not an instance, since `C` is only a type of objects. -/
@[implicit_reducible]
def homotopyCategory : Category.{v} C where
  Hom := D.HomotopyHom
  id X := Submodule.Quotient.mk (D.oneCycle X)
  comp f g := homotopyComp g f
  id_comp f := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    exact congrArg Submodule.Quotient.mk (Subtype.ext (D.comp_one f.1))
  comp_id f := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    exact congrArg Submodule.Quotient.mk (Subtype.ext (D.one_comp f.1))
  assoc f g h := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      (D.assoc (add_zero 0) (add_zero 0) (add_zero 0) (add_zero 0) f.1 g.1 h.1).symm)

end DGCategory

end HigherAlgebra
