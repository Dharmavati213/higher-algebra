module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage

/-!
# Equivalences and strict sections

We collect three facts on a functor `F` of quasicategories. If `F` is an equivalence, then functors
are equivalent if their composites with `F` are. If `F` is an equivalence, then a strict section of
`F` is right adjoint to `F`. If `F` has a strict section `t`, then there is a criterion for `F` to
be an equivalence: it suffices to compare `F ≫ t` with the identity after composition with functors
that are related by an equivalence.
-/

public section

open CategoryTheory SSet HigherToposTheory

universe u

namespace HigherAlgebra.Quasicategory

variable {A B C D T Z : SSet.{u}} [A.Quasicategory] [B.Quasicategory]

/-- Two functors are equivalent if their composites with an equivalence are equivalent. -/
theorem areHomotopic_of_comp_categoricalEquivalences {F : A ⟶ B} (hF : categoricalEquivalences F)
    {f g : T ⟶ A} (h : AreHomotopic (f ≫ F) (g ≫ F)) : AreHomotopic f g :=
  ColimitCompletion.areHomotopic_of_comp_isFullyFaithful
    (CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences hF) h

/-- If `F` is an equivalence, then every strict section of `F` is right adjoint to `F`. -/
theorem isQuasicategoryLeftAdjoint_section_of_categoricalEquivalences {F : A ⟶ B} {G : B ⟶ A}
    (hF : categoricalEquivalences F) (h : G ≫ F = 𝟙 B) : IsQuasicategoryLeftAdjoint F G := by
  refine isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (areHomotopic_of_comp_categoricalEquivalences hF ?_) (h ▸ .refl _)
  rw [Category.assoc, h, Category.comp_id, Category.id_comp]
  exact .refl _

/-- Let `t` be a strict section of `F : A ⟶ B` and let `j : A ⟶ C` be a functor such that functors
to `A` are equivalent if their composites with `j` are. Suppose that there is a functor `h : A ⟶ Z`
and functors `e₁, e₂ : Z ⟶ C` such that `h ≫ e₁ = j` and `h ≫ e₂ = F ≫ t ≫ j`. If `e₂` is an
equivalence, then so is `F`. -/
theorem categoricalEquivalences_of_section [C.Quasicategory] [Z.Quasicategory] {F : A ⟶ B}
    {t : B ⟶ A} (ht : t ≫ F = 𝟙 B) {j : A ⟶ C}
    (hj : ∀ f g : A ⟶ A, AreHomotopic (f ≫ j) (g ≫ j) → AreHomotopic f g) {h : A ⟶ Z}
    {e₁ e₂ : Z ⟶ C} (h₁ : h ≫ e₁ = j) (h₂ : h ≫ e₂ = F ≫ t ≫ j) (he : categoricalEquivalences e₂) :
    categoricalEquivalences F := by
  have k₁ : AreHomotopic ((F ≫ t) ≫ h) h := by
    refine areHomotopic_of_comp_categoricalEquivalences he ?_
    rw [Category.assoc, h₂, Category.assoc, reassoc_of% ht]
    exact .refl _
  have k₂ : AreHomotopic (F ≫ t) (𝟙 A) := by
    refine hj _ _ ?_
    have := k₁.comp_right e₁
    rwa [Category.assoc, h₁, ← Category.id_comp j] at this
  refine (categoricalEquivalences_iff_exists_inverse F).2 ⟨t,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 k₂, by rw [ht]⟩

end HigherAlgebra.Quasicategory
