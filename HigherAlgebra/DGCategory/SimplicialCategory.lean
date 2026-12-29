module

public import HigherAlgebra.DGCategory.Basic
public import HigherAlgebra.DoldKan.NormalizedFamilies
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# The simplicial category of a differential graded category

Let `D` be a differential graded category. We construct a simplicial category with the same objects,
`D.simplicialCategory`. The simplicial set of maps from `X` to `Y` is the simplicial set
`normalizedFamilies (D.Map X Y)`. The composite of two simplices is their Alexander–Whitney product
for the composition of `D`. The identity of `X` is the point of the cycle `D.one X`.

Let `T X Y` be the truncation of `D.Map X Y` to degrees `≥ 0`. Then the simplicial set of maps from
`X` to `Y` is isomorphic to the simplicial set underlying the Dold–Kan construction of `T X Y`. The
theorem `exists_simplicialCategory_gamma` states the result in this form.

The chain complexes in a preadditive category form a similar simplicial category, which is
`chainComplexSimplicialCategory` in `HigherToposTheory.Chapter4.ChainComplexMappingComposition`.
Here `D` is an arbitrary differential graded category over a commutative ring.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject HigherAlgebra.Homology HigherAlgebra.DoldKan
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w} (D : DGCategory.{w, v} k C)

/-- The composition as a pairing of complexes. -/
def compPairing (X Y Z : C) : ComplexPairing (D.Map Y Z) (D.Map X Y) (D.Map X Z) :=
  fun _ _ _ h => D.comp h

/-- The composition satisfies the Leibniz rule. -/
theorem isLeibniz_compPairing (X Y Z : C) : (D.compPairing X Y Z).IsLeibniz :=
  fun _ _ _ h g f => D.leibniz h g f

/-- The simplicial category of a differential graded category. The simplices of the mapping spaces
are the normalized families, and the composition is the Alexander–Whitney product. -/
@[implicit_reducible]
def simplicialCategory : EnrichedCategory SSet.{v} C where
  Hom X Y := normalizedFamilies (D.Map X Y)
  id X := normalizedFamiliesUnit (D.one X) (D.d_one X)
  comp X Y Z :=
    (β_ _ _).hom ≫ normalizedFamiliesProd (D.compPairing X Y Z) (D.isLeibniz_compPairing X Y Z)
  id_comp X Y := normalizedFamilies_hom_ext fun _ x =>
    SimplexFamily.prod_unit (b := D.compPairing X X Y) (fun _ g => D.comp_one g) x.1
  comp_id X Y := normalizedFamilies_hom_ext fun _ x =>
    SimplexFamily.unit_prod (b := D.compPairing X Y Y) (fun _ f => D.one_comp f) x.1
  assoc W X Y Z := normalizedFamilies_hom_ext fun _ x =>
    Eq.symm <| SimplexFamily.prod_assoc (b₁ := D.compPairing X Y Z) (b₂ := D.compPairing W X Z)
      (b₃ := D.compPairing W X Y) (b₄ := D.compPairing W Y Z)
      (fun _ _ _ _ _ _ h1 h2 h3 h4 h g f => D.assoc h1 h2 h3 h4 f g h) x.2.2.1 x.2.1.1 x.1.1

variable {D} {T : C → C → ChainComplex AddCommGrpCat.{v} ℕ}
  {i : ∀ (X Y : C) (n : ℕ), (T X Y).X n →+ (D.Map X Y).X (n : ℤ)}
  (hi : ∀ X Y, IsTruncation (D.Map X Y) (T X Y) (i X Y))

/-- For every choice of truncations `T X Y` of the complexes `D.Map X Y`, there is a simplicial
category whose mapping spaces are the simplicial sets underlying the Dold–Kan constructions of
`T X Y`. The identities and the composition are described by the families of chains of the
simplices. -/
theorem exists_simplicialCategory_gamma :
    ∃ (_ : EnrichedCategory SSet.{v} C)
      (θ : ∀ X Y : C, (X ⟶[SSet.{v}] Y) ≅
        ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj (T X Y))),
      (∀ (X : C) (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n⦌),
        (gammaEquiv (hi X X) n ((θ X X).hom.app (op ⦋n⦌) ((eId SSet.{v} X).app (op ⦋n⦌) z))).1 =
          SimplexFamily.unit n (D.one X)) ∧
      ∀ (X Y Z : C) (n : ℕ) (f : (X ⟶[SSet.{v}] Y) _⦋n⦌) (g : (Y ⟶[SSet.{v}] Z) _⦋n⦌),
        (gammaEquiv (hi X Z) n
          ((θ X Z).hom.app (op ⦋n⦌) ((eComp SSet.{v} X Y Z).app (op ⦋n⦌) (f, g)))).1 =
          SimplexFamily.prod (D.compPairing X Y Z)
            (gammaEquiv (hi Y Z) n ((θ Y Z).hom.app (op ⦋n⦌) g)).1
            (gammaEquiv (hi X Y) n ((θ X Y).hom.app (op ⦋n⦌) f)).1 := by
  refine ⟨D.simplicialCategory, fun X Y => (gammaIso (hi X Y)).symm, fun X n z => ?_,
    fun X Y Z n f g => ?_⟩
  · exact congrArg Subtype.val ((gammaEquiv (hi X X) n).apply_symm_apply _)
  · refine (congrArg Subtype.val ((gammaEquiv (hi X Z) n).apply_symm_apply _)).trans ?_
    exact (congrArg₂ (fun s t => SimplexFamily.prod (D.compPairing X Y Z) s.1 t.1)
      ((gammaEquiv (hi Y Z) n).apply_symm_apply g)
      ((gammaEquiv (hi X Y) n).apply_symm_apply f)).symm

end HigherAlgebra.DGCategory
