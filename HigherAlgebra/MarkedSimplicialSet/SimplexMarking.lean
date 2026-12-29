module

public import HigherAlgebra.MarkedSimplicialSet.RestrictedMarking
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Marked simplicial sets given by sets of 1-simplices

An edge of a simplicial set `X` can be given as a 1-simplex of `X` or as a map `Δ[1] ⟶ X`. The
category `MarkedOver E` uses maps. This file describes the same category by 1-simplices.

Let `T` be a set of 1-simplices of `S`. An object of `SimplexMarkedOver T` is a simplicial set `X`
with a set `M` of 1-simplices that contains the degenerate ones and a map `X ⟶ S` that sends `M`
into `T`. If `E` is the set of edges `Δ[1] ⟶ S` that corresponds to `T`, then the functor
`SimplexMarkedOver.toMarkedOver` from `SimplexMarkedOver T` to `MarkedOver E` is an equivalence and
a bijection on objects.
-/

@[expose] public section

open CategoryTheory Opposite
open HigherToposTheory (MarkedSSet MarkedSSetOver)
open scoped Simplicial

universe u

namespace HigherAlgebra

variable {S : SSet.{u}}

/-- Triples of a simplicial set `X`, a set of 1-simplices of `X` that contains the degenerate ones,
and a map `X ⟶ S` that sends the chosen 1-simplices into `T`. -/
def SimplexMarkedOver (T : Set (S _⦋1⦌)) : Type (u + 1) :=
  {P : Σ X : SSet.{u}, Set (X _⦋1⦌) × (X ⟶ S) //
    P.1.degenerate 1 ⊆ P.2.1 ∧ ∀ e ∈ P.2.1, P.2.2.app (op ⦋1⦌) e ∈ T}

namespace SimplexMarkedOver

variable {T : Set (S _⦋1⦌)}

/-- A morphism is a map of simplicial sets over `S` that preserves the chosen 1-simplices. -/
instance : Category.{u} (SimplexMarkedOver T) where
  Hom P Q := {g : P.1.1 ⟶ Q.1.1 //
    (∀ e ∈ P.1.2.1, g.app (op ⦋1⦌) e ∈ Q.1.2.1) ∧ g ≫ Q.1.2.2 = P.1.2.2}
  id P := ⟨𝟙 P.1.1, fun _ h ↦ h, Category.id_comp _⟩
  comp g h := ⟨g.1 ≫ h.1, fun e he ↦ h.2.1 _ (g.2.1 e he),
    by rw [Category.assoc, h.2.2, g.2.2]⟩

/-- The marked simplicial set of a triple. A map `Δ[1] ⟶ X` is marked if its 1-simplex is one of
the chosen ones. -/
def toMarkedSSet (P : SimplexMarkedOver T) : MarkedSSet.{u} where
  obj := P.1.1
  marked := {e | SSet.yonedaEquiv e ∈ P.1.2.1}
  const_mem x := P.2.1 ⟨0, by lia, SimplexCategory.const _ _ 0, x, rfl⟩

variable (T) (E : Set ((Δ[1] : SSet.{u}) ⟶ S)) (h : ∀ s, SSet.yonedaEquiv.symm s ∈ E ↔ s ∈ T)

/-- The functor that replaces each chosen 1-simplex by the corresponding map from `Δ[1]`. -/
def toMarkedOver : SimplexMarkedOver T ⥤ MarkedOver E where
  obj P := ⟨MarkedSSetOver.mk P.toMarkedSSet P.1.2.2, fun e he ↦ by
    have h' : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ P.1.2.2)) ∈ E :=
      (h _).2 (P.2.2 _ he)
    rwa [Equiv.symm_apply_apply] at h'⟩
  map {P Q} g := ObjectProperty.homMk (Over.homMk
    (⟨g.1, fun he ↦ (congrArg (· ∈ Q.1.2.1) (SSet.yonedaEquiv_comp _ _)).mpr (g.2.1 _ he)⟩ :
      P.toMarkedSSet ⟶ Q.toMarkedSSet) (MarkedSSet.hom_ext g.2.2))

instance : (toMarkedOver T E h).Faithful where
  map_injective {P Q _ _} h' := Subtype.ext
    (congrArg (fun k : (toMarkedOver T E h).obj P ⟶ (toMarkedOver T E h).obj Q ↦
      k.hom.left.hom) h')

instance : (toMarkedOver T E h).Full where
  map_surjective {P Q} g := by
    refine ⟨⟨g.hom.left.hom, fun e he ↦ ?_, congrArg (fun k ↦ k.hom) (Over.w g.hom)⟩, rfl⟩
    obtain ⟨e, rfl⟩ := SSet.yonedaEquiv.surjective e
    exact g.hom.left.map_mem (e := e) he

/-- The functor `toMarkedOver T E h` is a bijection on objects. -/
theorem toMarkedOver_obj_bijective : Function.Bijective (toMarkedOver T E h).obj := by
  constructor
  · rintro ⟨⟨X, M, f⟩, hP⟩ ⟨⟨Y, N, g⟩, hQ⟩ h'
    have h' : (⟨X, SSet.yonedaEquiv ⁻¹' M, f⟩ :
        Σ X : SSet.{u}, Set ((Δ[1] : SSet.{u}) ⟶ X) × (X ⟶ S)) =
          ⟨Y, SSet.yonedaEquiv ⁻¹' N, g⟩ :=
      congrArg (fun Z : MarkedOver E ↦ (⟨Z.obj.left.obj, Z.obj.left.marked, Z.obj.hom.hom⟩ :
        Σ X : SSet.{u}, Set ((Δ[1] : SSet.{u}) ⟶ X) × (X ⟶ S))) h'
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
    obtain ⟨h', rfl⟩ := Prod.ext_iff.1 (eq_of_heq h')
    obtain rfl : M = N := SSet.yonedaEquiv.surjective.preimage_injective h'
    rfl
  · rintro ⟨⟨⟨X, M, hM⟩, ⟨⟨⟩⟩, f⟩, hX⟩
    obtain ⟨M, rfl⟩ := SSet.yonedaEquiv.injective.preimage_surjective M
    refine ⟨⟨⟨X, M, f.hom⟩, ?_, fun e he ↦ ?_⟩, rfl⟩
    · rintro _ ⟨m, hm, a, x, rfl⟩
      obtain rfl : m = 0 := by lia
      obtain rfl : a = SimplexCategory.const _ _ 0 := Subsingleton.elim _ _
      exact hM x
    · have h' := hX (SSet.yonedaEquiv.symm e)
        ((congrArg (· ∈ M) (Equiv.apply_symm_apply _ e)).mpr he)
      change SSet.yonedaEquiv.symm e ≫ f.hom ∈ E at h'
      rwa [SSet.yonedaEquiv_symm_comp, h] at h'

/-- Marking 1-simplices and marking maps from `Δ[1]` give equivalent categories of marked
simplicial sets over `S` with prescribed images of the marked edges. -/
theorem toMarkedOver_isEquivalence : (toMarkedOver T E h).IsEquivalence where
  essSurj := (toMarkedOver T E h).essSurj_of_surj (toMarkedOver_obj_bijective T E h).surjective

end SimplexMarkedOver

end HigherAlgebra
