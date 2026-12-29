module

public import HigherAlgebra.Operad.InfinityOperad
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import HigherAlgebra.Quasicategory.NerveMappingSpaceProduct

/-!
# ∞-operads that are nerves of ordinary categories

Let `F : E ⥤ Fin∗` be a functor from an ordinary category to the category of finite pointed sets. We
give conditions on `F` under which its nerve is an ∞-operad (`isInfinityOperad_nerveMap`). They are
the three conditions of the definition, with strongly coCartesian morphisms in place of coCartesian
edges, and with sets of morphisms in place of mapping spaces.

A simple case is a faithful functor that is surjective on objects
(`isInfinityOperad_nerveMap_of_faithful`). Then the conditions only concern the class of those
morphisms of finite pointed sets that lift to `E`.
-/

public section

open CategoryTheory HigherAlgebra.Quasicategory Opposite SSet
open HigherAlgebra.FinitePointed (IsInert ρ)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {E : Type u} [SmallCategory E] (F : E ⥤ FinitePointed.{u})

/-- The nerve of a functor `F` to the category of finite pointed sets is an ∞-operad if the
following conditions hold.

* Inert morphisms have strongly coCartesian lifts with given source.
* For each object `b` there are strongly coCartesian lifts `e i : b ⟶ z i` of the morphisms `ρ i`
  such that every family of lifts `a ⟶ z i` of the morphisms `f ≫ ρ i` is induced by exactly one
  lift `a ⟶ b` of `f`.
* Each family of objects over `⟨1⟩` consists of the targets of strongly coCartesian lifts of the
  morphisms `ρ i` with a common source. -/
theorem isInfinityOperad_nerveMap
    (hlift : ∀ (a : E) (N : FinitePointed.{u}) (f : F.obj a ⟶ N), IsInert f →
      ∃ (b : E) (φ : a ⟶ b), F.IsStronglyCocartesian f φ)
    (hhom : ∀ b : E, ∃ (z : ULift.{u} (Fin (F.obj b).arity) → E) (e : ∀ i, b ⟶ z i),
      (∀ i, F.IsStronglyCocartesian (ρ (F.obj b) i) (e i)) ∧
      ∀ (a : E) (f : F.obj a ⟶ F.obj b) (g : ∀ i, a ⟶ z i),
        (∀ i, F.IsHomLift (f ≫ ρ (F.obj b) i) (g i)) →
        ∃! h : a ⟶ b, F.IsHomLift f h ∧ ∀ i, h ≫ e i = g i)
    (hobj : ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → E),
      (∀ i, F.obj (z i) = FinitePointed.obj 1) →
      ∃ (b : E) (e : ∀ i, b ⟶ z i), F.obj b = N ∧ ∀ i, F.IsStronglyCocartesian (ρ N i) (e i)) :
    IsInfinityOperad (nerveMap.{u, u} F) := by
  refine isInfinityOperad_iff.2 ⟨fun M N f hf x hx ↦ ?_, fun M N f x y hx hy ↦ ?_,
    fun N z hz ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain rfl := nerveMap_app_mk₀_eq_iff.1 hx
    obtain ⟨b, φ, hφ⟩ := hlift a N f hf
    exact ⟨_, nerve.edgeMk φ, isCocartesianLift_nerveMap φ f⟩
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    obtain rfl := nerveMap_app_mk₀_eq_iff.1 hx
    obtain rfl := nerveMap_app_mk₀_eq_iff.1 hy
    obtain ⟨z, e, he, h⟩ := hhom b
    exact ⟨_, fun i ↦ nerve.edgeMk (e i), fun i ↦ isCocartesianLift_nerveMap (e i) _,
      isMappingSpaceProduct_nerveMap e (h a f)⟩
  · obtain ⟨z, rfl⟩ := (Equiv.piCongrRight fun _ ↦ nerveEquiv.symm).surjective z
    obtain ⟨b, e, hb, he⟩ := hobj N z fun i ↦ nerveMap_app_mk₀_eq_iff.1 (hz i)
    exact ⟨_, fun i ↦ nerve.edgeMk (e i), nerveMap_app_mk₀_eq_iff.2 hb,
      fun i ↦ isCocartesianLift_nerveMap (e i) _⟩

/-- Let `F` be a faithful functor to the category of finite pointed sets that is surjective on
objects, and let `W` be the class of the morphisms that lift to `E` with given source and target.
The nerve of `F` is an ∞-operad if `W` contains the inert morphisms, if `f ≫ g ∈ W` implies `g ∈ W`
for inert `f`, and if a morphism `f` belongs to `W` whenever all composites `f ≫ ρ i` do. -/
theorem isInfinityOperad_nerveMap_of_faithful [F.Faithful] (hF : Function.Surjective F.obj)
    (W : MorphismProperty FinitePointed.{u})
    (hW : ∀ {a b : E} (f : F.obj a ⟶ F.obj b), W f ↔ ∃ φ : a ⟶ b, F.map φ = f)
    (inert : ∀ {M N : FinitePointed.{u}} (f : M ⟶ N), IsInert f → W f)
    (cancel : ∀ {L M N : FinitePointed.{u}} (f : L ⟶ M) (g : M ⟶ N), IsInert f → W (f ≫ g) → W g)
    (detect : ∀ {M N : FinitePointed.{u}} (f : M ⟶ N), (∀ i, W (f ≫ ρ N i)) → W f) :
    IsInfinityOperad (nerveMap.{u, u} F) := by
  have unique {a b : E} {M N : FinitePointed.{u}} (f : M ⟶ N) (φ ψ : a ⟶ b)
      [F.IsHomLift f φ] [F.IsHomLift f ψ] : φ = ψ :=
    F.map_injective ((IsHomLift.fac' F f φ).trans (IsHomLift.fac' F f ψ).symm)
  have mem {a b : E} {M N : FinitePointed.{u}} (f : M ⟶ N) (φ : a ⟶ b) [F.IsHomLift f φ] : W f := by
    subst_hom_lift F f φ
    exact (hW _).2 ⟨φ, rfl⟩
  have lift {a b : E} {M N : FinitePointed.{u}} (ha : F.obj a = M) (hb : F.obj b = N) (f : M ⟶ N)
      (hf : IsInert f) : ∃ φ : a ⟶ b, F.IsStronglyCocartesian f φ := by
    subst ha hb
    obtain ⟨φ, rfl⟩ := (hW f).1 (inert f hf)
    refine ⟨φ, { universal_property' := fun {c} g ψ _ ↦ ?_ }⟩
    obtain ⟨χ, rfl⟩ := (hW g).1 (cancel _ g hf (mem _ ψ))
    exact ⟨χ, ⟨inferInstance, unique (F.map φ ≫ F.map χ) _ _⟩,
      fun χ' ⟨_, _⟩ ↦ unique (F.map χ) χ' χ⟩
  refine isInfinityOperad_nerveMap F (fun a N f hf ↦ ?_) (fun b ↦ ?_) (fun N z hz ↦ ?_)
  · obtain ⟨b, hb⟩ := hF N
    exact ⟨b, lift rfl hb f hf⟩
  · obtain ⟨c, hc⟩ := hF (FinitePointed.obj 1)
    choose e he using fun i ↦ lift (a := b) rfl hc _ (FinitePointed.isInert_ρ (F.obj b) i)
    refine ⟨fun _ ↦ c, e, he, fun a f g hg ↦ ?_⟩
    have hf : W f := detect f fun i ↦ mem _ (g i)
    obtain ⟨φ, rfl⟩ := (hW f).1 hf
    exact ⟨φ, ⟨inferInstance, fun i ↦ unique (F.map φ ≫ ρ (F.obj b) i) _ _⟩,
      fun ψ ⟨_, _⟩ ↦ unique (F.map φ) ψ φ⟩
  · obtain ⟨b, hb⟩ := hF N
    choose e he using fun i ↦ lift hb (hz i) _ (FinitePointed.isInert_ρ N i)
    exact ⟨b, e, hb, he⟩

end HigherAlgebra.Operad
