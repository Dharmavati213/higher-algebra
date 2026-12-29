module

public import HigherAlgebra.Operad.DirectSum
public import HigherAlgebra.Quasicategory.MappingSpacePrecomposition
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
import HigherAlgebra.Quasicategory.MappingSpaceComponents

/-!
# Multimorphism spaces of an ∞-operad

Let `p : X ⟶ N(Fin∗)` be an ∞-operad, `z i` a family of objects over `⟨1⟩` with direct sum `s`, and
`y` an object over `⟨1⟩`. The space of multimorphisms from the family to `y` is the union of the
components of the mapping space from `s` to `y` that lie over the morphism `N ⟶ ⟨1⟩` sending every
ordinary element to the ordinary element (`multimorphismSpace p N s y`).

It is a Kan complex. For two direct sums `s` and `s'` of the family, precomposition with a
compatible edge from `s'` to `s` is a homotopy equivalence between the two spaces of multimorphisms.
Up to homotopy this equivalence does not depend on the choice of the edge or of the precomposition.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.Quasicategory Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse componentSubcomplex
  rightMappingSpace rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace FinitePointed

/-- The morphism to `⟨1⟩` that sends every ordinary element to the ordinary element. -/
def allToOne (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 :=
  ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩

/-- The morphism `allToOne N` is the only morphism to `⟨1⟩` that sends only the basepoint to the
basepoint. -/
theorem preimage_none_eq_iff {N : FinitePointed.{u}} (f : N ⟶ FinitePointed.obj 1) :
    f.toFun ⁻¹' {none} = {none} ↔ f = allToOne N := by
  constructor
  · intro h
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => exact f.map_point
    | some i =>
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 fun h' : f.toFun (some i) = none ↦
        Option.some_ne_none i (h ▸ h' : (some i : Option _) ∈ ({none} : Set _))
      exact hj.trans (congrArg some (ULift.down_injective (Subsingleton.elim (α := Fin 1) _ _)))
  · rintro rfl
    ext x
    exact Option.map_eq_none_iff

end FinitePointed

namespace Operad

open FinitePointed (allToOne)

variable {X : SSet.{u}} (p : X ⟶ FinitePointed.nerve.{u})

/-- The space of multimorphisms from a family with direct sum `s` over `N` to `y`: the union of the
components of the mapping space from `s` to `y` that contain an edge over `allToOne N`. -/
noncomputable def multimorphismSpace (N : FinitePointed.{u}) (s y : X _⦋0⦌) :
    (rightMappingSpace s y).Subcomplex :=
  componentSubcomplex fun c ↦
    ∃ a, π₀.mk a = c ∧ EdgeOver p (rightMappingSpaceVertexEquiv s y a) (allToOne N)

/-- The space of multimorphisms consists of the simplices whose vertices all lie over
`allToOne N`. -/
theorem multimorphismSpace_eq (N : FinitePointed.{u}) (s y : X _⦋0⦌) :
    multimorphismSpace p N s y = mappingSpaceOver p s y (allToOne N) :=
  componentSubcomplex_edgeOver_eq s y (allToOne N)

variable [X.Quasicategory]

/-- Spaces of multimorphisms are Kan complexes. -/
instance kanComplex_multimorphismSpace (N : FinitePointed.{u}) (s y : X _⦋0⦌) :
    (multimorphismSpace p N s y : SSet.{u}).KanComplex := by
  rw [multimorphismSpace_eq]
  infer_instance

variable {p}

/-- The space of multimorphisms does not depend on the choice of the direct sum. For two direct sums
`s` and `s'` of a family there is a homotopy equivalence that is precomposition with a compatible
edge from `s'` to `s`. Every precomposition with a compatible edge is homotopic to it. -/
theorem IsDirectSum.exists_multimorphismSpace_equivalence (h₂ : HasSegalMappingSpaces p)
    {N : FinitePointed.{u}} {z : ULift.{u} (Fin N.arity) → X _⦋0⦌} {s s' : X _⦋0⦌}
    {e : ∀ i, Edge s (z i)} {e' : ∀ i, Edge s' (z i)} (h : IsDirectSum p z s e)
    (h' : IsDirectSum p z s' e') (y : X _⦋0⦌) :
    ∃ φ : (multimorphismSpace p N s y : SSet.{u}) ⟶ (multimorphismSpace p N s' y : SSet.{u}),
      HasSimplicialHomotopyInverse φ ∧
      (∃ g : Edge s' s, (∀ i, Nonempty (Edge.CompStruct g (e i) (e' i))) ∧
        IsPrecomposition g (φ ≫ (multimorphismSpace p N s' y).ι)
          (multimorphismSpace p N s y).ι) ∧
      ∀ (g : Edge s' s) (φ' : (multimorphismSpace p N s y : SSet.{u}) ⟶
          (multimorphismSpace p N s' y : SSet.{u})),
        (∀ i, Nonempty (Edge.CompStruct g (e i) (e' i))) →
        IsPrecomposition g (φ' ≫ (multimorphismSpace p N s' y).ι)
          (multimorphismSpace p N s y).ι → Nonempty (SSet.Homotopy φ φ') := by
  rw [multimorphismSpace_eq, multimorphismSpace_eq]
  obtain ⟨g, ⟨I⟩, hg, hc, hu⟩ := h'.exists_invStruct h₂ h
  obtain ⟨φ, hφ, hp⟩ := exists_hasSimplicialHomotopyInverse_isPrecomposition y (allToOne N) I hg
  refine ⟨φ, hφ, ⟨g, hc, hp⟩, fun g' φ' hg' hp' ↦ ?_⟩
  have hgg' := nonempty_compStruct_iff.1 (hu g' hg')
  rw [HomotopyCategory.homMk_id, Category.comp_id] at hgg'
  obtain ⟨τ⟩ : Nonempty (Edge.CompStruct (Edge.id s') g' g) :=
    nonempty_compStruct_iff.2 (by rw [HomotopyCategory.homMk_id, Category.id_comp, hgg'])
  exact SimplicialSet.nonempty_homotopy_of_comp_ι (hp.nonempty_homotopy τ hp')

end Operad

end HigherAlgebra
