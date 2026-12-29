module

public import HigherAlgebra.ColoredOperad.OperatorsFibers
public import HigherAlgebra.Operad.InfinityOperad

/-!
# Families of colors as products

Let `C` be a colored operad and `X` a family of colors indexed by the ordinary elements of a finite
pointed set `N`. For each `i` there is the morphism `Operators.toSingle X i` from the family `X` to
the color `X i`. It lies over `ρ N i`, and its component is a unit up to relabelling.

Composition of a morphism over `f` with `toSingle X i` keeps only the operation with index `i`,
relabelled along the bijection between the fiber of `f ≫ ρ N i` and the fiber of `f` over `i`. So a
morphism to `X` over `f` is the same as a family of morphisms to the colors `X i` over the
morphisms `f ≫ ρ N i` (`Operators.existsUnique_comp_toSingle_eq`).
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace HigherAlgebra

namespace FinitePointed

variable {S N : FinitePointed.{w}}

/-- The morphism `ρ N i` sends `i` to the ordinary element of `⟨1⟩`. -/
theorem ρ_toFun_some (i : ULift.{w} (Fin N.arity))
    (j : ULift.{w} (Fin (obj.{w} 1).arity)) : (ρ N i).toFun (some i) = some j :=
  (comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).2 rfl

/-- The fiber of `ρ N i` has only one element. -/
theorem fiberρ_eq (i : ULift.{w} (Fin N.arity)) (j : ULift.{w} (Fin (obj.{w} 1).arity))
    (i' : Fiber (ρ N i) j) : i' = ⟨i, ρ_toFun_some i j⟩ :=
  Subtype.ext (Option.some.inj ((comp_ρ_toFun_eq_some_iff (𝟙 N) i j _).1 i'.2))

/-- The fiber of `f ≫ ρ N i` is the fiber of `f` over `i`. -/
def fiberCompρEquiv (f : S ⟶ N) (i : ULift.{w} (Fin N.arity))
    (k : ULift.{w} (Fin (obj.{w} 1).arity)) : Fiber (f ≫ ρ N i) k ≃ Fiber f i :=
  Equiv.subtypeEquivRight fun x ↦ comp_ρ_toFun_eq_some_iff f i k (some x)

end FinitePointed

open FinitePointed (ρ ρ_toFun_some fiberρ_eq fiberCompρEquiv)

namespace ColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  {C : ColoredOperad O Mul}

namespace Operators

variable {N : FinitePointed.{w}} (X : ULift.{w} (Fin N.arity) → O)

/-- The projection of a family of colors to the color with index `i`. -/
def toSingle (i : ULift.{w} (Fin N.arity)) : Hom (of C N X) (single C (X i)) :=
  lift (of C N X) (ρ N i) (fun j ↦ ⟨i, ρ_toFun_some i j⟩) (fiberρ_eq i)

variable {X} {A : C.Operators}

/-- Up to relabelling, composition with `toSingle X i` keeps only the operation with index `i`. -/
theorem comp_toSingle_snd (g : Hom A (of C N X)) (i : ULift.{w} (Fin N.arity))
    (k : ULift.{w} (Fin (FinitePointed.obj.{w} 1).arity)) : (comp g (toSingle X i)).2 k =
      C.relabel (X' := fun i' : FinitePointed.Fiber g.1 i ↦ A.2 i'.1) (fiberCompρEquiv g.1 i k)
        (fun _ ↦ rfl) (g.2 i) := by
  obtain ⟨α, φ⟩ := g
  let j₀ : FinitePointed.Fiber (ρ N i) k := ⟨i, ρ_toFun_some i k⟩
  let e₀ : (Σ _ : PUnit.{w + 1}, FinitePointed.Fiber α i) ≃ FinitePointed.Fiber (α ≫ ρ N i) k :=
    (Equiv.uniqueSigma fun _ ↦ FinitePointed.Fiber α i).trans (fiberCompρEquiv α i k).symm
  refine (C.comp_eq_of_forall_eq (X := fun i' : FinitePointed.Fiber (α ≫ ρ N i) k ↦ A.2 i'.1)
    (Y := fun j : FinitePointed.Fiber (ρ N i) k ↦ X j.1) (FinitePointed.sigmaFiberComp α (ρ N i) k)
    j₀ (fiberρ_eq i k) e₀ (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun j ↦ φ j.1) _).trans ?_
  refine (congrArg (C.comp (X := fun i' : FinitePointed.Fiber (α ≫ ρ N i) k ↦ A.2 i'.1)
    (Y := fun _ ↦ X i) (W := fun _ (a : FinitePointed.Fiber α i) ↦ A.2 a.1) e₀ (fun _ _ ↦ rfl)
    fun _ ↦ φ i) (C.relabel_relabel_cancel (pointEquiv j₀ (fiberρ_eq i k))
      (pointEquiv j₀ (fiberρ_eq i k)).symm (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun j ↦ congrArg X (congrArg Subtype.val (fiberρ_eq i k j))) (C.one (X i)))).trans ?_
  exact C.comp_one_eq_relabel (F := fun _ ↦ FinitePointed.Fiber α i)
    (X := fun i' : FinitePointed.Fiber (α ≫ ρ N i) k ↦ A.2 i'.1)
    (W := fun _ (a : FinitePointed.Fiber α i) ↦ A.2 a.1) (Y := X i) e₀ (fiberCompρEquiv α i k)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ φ i

/-- A morphism to a family of colors over `f` is the same as a family of morphisms to its members
over the morphisms `f ≫ ρ N i`. -/
theorem existsUnique_comp_toSingle_eq (f : A.1 ⟶ N) (g : ∀ i, Hom A (single C (X i)))
    (hg : ∀ i, (g i).1 = f ≫ ρ N i) :
    ∃! h : Hom A (of C N X), h.1 = f ∧ ∀ i, comp h (toSingle X i) = g i := by
  have hg' (i) : ∃ κ, g i = ⟨f ≫ ρ N i, κ⟩ := by
    have h := hg i
    generalize g i = l at h ⊢
    obtain ⟨α, κ⟩ := l
    obtain rfl : α = _ := h
    exact ⟨κ, rfl⟩
  choose κ hκ using hg'
  obtain rfl := funext hκ
  have bij (i) := C.relabel_bijective (Y := X i)
    (X := fun i' : FinitePointed.Fiber (f ≫ ρ N i) ⟨0⟩ ↦ A.2 i'.1)
    (X' := fun i' : FinitePointed.Fiber f i ↦ A.2 i'.1) (fiberCompρEquiv f i ⟨0⟩) (fun _ ↦ rfl)
  choose φ hφ using fun i ↦ (bij i).2 (κ i ⟨0⟩)
  refine ⟨⟨f, φ⟩, ⟨rfl, fun i ↦ ?_⟩, ?_⟩
  · refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    obtain rfl := FinitePointed.eq_up_zero j
    exact (comp_toSingle_snd (X := X) ⟨f, φ⟩ i ⟨0⟩).trans (hφ i)
  · rintro ⟨f', φ'⟩ ⟨h, h'⟩
    obtain rfl : f' = f := h
    refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ (bij i).1 ?_))
    refine ((comp_toSingle_snd (X := X) ⟨f', φ'⟩ i ⟨0⟩).symm.trans ?_).trans (hφ i).symm
    exact congrFun (eq_of_heq (Sigma.mk.inj_iff.1 (h' i)).2) ⟨0⟩

/-- An object over `⟨1⟩` is one color. -/
theorem exists_eq_single (hA : A.1 = FinitePointed.obj 1) : ∃ Y : O, single C Y = A := by
  obtain ⟨M, Y⟩ := A
  obtain rfl : M = _ := hA
  exact ⟨Y ⟨0⟩, Sigma.ext rfl (heq_of_eq (funext fun j ↦
    congrArg Y (FinitePointed.eq_up_zero j).symm))⟩

end Operators

end ColoredOperad

end HigherAlgebra
