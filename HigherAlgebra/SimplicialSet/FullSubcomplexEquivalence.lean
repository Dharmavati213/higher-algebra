module

public import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import HigherAlgebra.SimplicialSet.ProductSimplices
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter6.CechNerveFunctor
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Homotopy equivalences of full subcomplexes

Let `h : Y ⟶ Z` be a homotopy equivalence of simplicial sets, and let `P` and `Q` be predicates on
the vertices of `Y` and `Z`. Suppose that `Q` is invariant along edges and that a vertex satisfies
`P` if and only if its image satisfies `Q`. Then `h` restricts to a homotopy equivalence of the full
subcomplexes on `P` and `Q` (`exists_fullSubcategory_hasSimplicialHomotopyInverse`).

Two criteria are added. The first one is for isomorphisms: a map to a product is an isomorphism if
it is bijective on simplices, where a simplex of the product is given by its components
(`isIso_piLift`). The second one is for homotopy equivalences: in a square of Kan complexes that
commutes up to homotopy, one side is a homotopy equivalence if the other three sides are
(`hasSimplicialHomotopyInverse_of_square`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory (fullSubcategory fullSubcategoryMap fullSubcategoryMap_ι
  fullSubcategoryMap_ι_assoc)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse toKanHomotopyCategory
  isIso_toKanHomotopyCategory_map_iff_of_kan)
open LeanFormalizations.Quasicategories.KanHomotopyCategory (homotopy_precomp)
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialSet

variable {Y Z : SSet.{u}}

/-- A homotopy equivalence restricts to a homotopy equivalence of full subcomplexes if the
predicates on the vertices correspond to each other. -/
theorem exists_fullSubcategory_hasSimplicialHomotopyInverse {P : ObjectProperty Y.HomotopyCategory}
    {Q : ObjectProperty Z.HomotopyCategory} {h : Y ⟶ Z} (hh : HasSimplicialHomotopyInverse h)
    (hQ : ∀ ⦃s t : Z _⦋0⦌⦄, Edge s t → (Q (.mk s) ↔ Q (.mk t)))
    (hPQ : ∀ s : Y _⦋0⦌, P (.mk s) ↔ Q (.mk (h.app _ s))) :
    ∃ φ : (fullSubcategory Y P : SSet.{u}) ⟶ (fullSubcategory Z Q : SSet.{u}),
      φ ≫ (fullSubcategory Z Q).ι = (fullSubcategory Y P).ι ≫ h ∧
        HasSimplicialHomotopyInverse φ := by
  obtain ⟨k, ⟨H⟩, ⟨H'⟩⟩ := hh
  have hk (s) (hs : Q (.mk s)) : P (.mk (k.app _ s)) :=
    (hPQ _).2 ((hQ (Edge.ofSimplicialObjectHomotopy H'.toSimplicialObjectHomotopy s)).2 hs)
  refine ⟨fullSubcategoryMap h P Q fun s ↦ (hPQ s).1, fullSubcategoryMap_ι _ _ _ _,
    fullSubcategoryMap k Q P hk, nonempty_homotopy_of_comp_ι ?_, nonempty_homotopy_of_comp_ι ?_⟩
  · rw [Category.assoc, fullSubcategoryMap_ι, fullSubcategoryMap_ι_assoc, Category.id_comp]
    simpa only [Category.comp_id] using homotopy_precomp (fullSubcategory Y P).ι H
  · rw [Category.assoc, fullSubcategoryMap_ι, fullSubcategoryMap_ι_assoc, Category.id_comp]
    simpa only [Category.comp_id] using homotopy_precomp (fullSubcategory Z Q).ι H'

/-- A map to a product is an isomorphism if each family of simplices of the factors comes from
exactly one simplex. -/
theorem isIso_piLift {J : Type u} {B : J → SSet.{u}} (f : ∀ j, Y ⟶ B j)
    (h : ∀ n (b : ∀ j, (B j).obj n), ∃! s : Y.obj n, ∀ j, (f j).app n s = b j) :
    IsIso (Pi.lift f) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((Pi.lift f).app n) := by
    refine (CategoryTheory.isIso_iff_bijective _).2 ⟨fun s t hst ↦ ?_, fun b ↦ ?_⟩
    · refine (h n fun j ↦ (f j).app n t).unique (fun j ↦ ?_) fun _ ↦ rfl
      rw [SSet.piLift_app, SSet.piLift_app] at hst
      have := congrArg ((Pi.π B j).app n) hst
      rwa [SSet.π_app_piMk, SSet.π_app_piMk] at this
    · obtain ⟨s, hs, -⟩ := h n fun j ↦ (Pi.π B j).app n b
      exact ⟨s, (SSet.piLift_app f s).trans ((congrArg SSet.piMk (funext hs)).trans
        (SSet.piMk_π_app b))⟩
  exact NatIso.isIso_of_isIso_app _

/-- In a square of Kan complexes that commutes up to homotopy, the side `g` is a homotopy
equivalence if the other three sides are. -/
theorem hasSimplicialHomotopyInverse_of_square {A B C D : SSet.{u}} [A.KanComplex] [B.KanComplex]
    [C.KanComplex] [D.KanComplex] {a : A ⟶ B} {g : B ⟶ D} {f : A ⟶ C} {b : C ⟶ D}
    (ha : HasSimplicialHomotopyInverse a) (hf : HasSimplicialHomotopyInverse f)
    (hb : HasSimplicialHomotopyInverse b) (H : Nonempty (SSet.Homotopy (a ≫ g) (f ≫ b))) :
    HasSimplicialHomotopyInverse g := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at ha hf hb ⊢
  have h := (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 H
  rw [Functor.map_comp, Functor.map_comp] at h
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map a), h]
  infer_instance

end HigherAlgebra.SimplicialSet
