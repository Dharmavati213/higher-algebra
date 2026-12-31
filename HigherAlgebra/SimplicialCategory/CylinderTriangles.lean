module

public import HigherAlgebra.SimplicialCategory.FibrantArrows
public import HigherAlgebra.SimplicialCategory.StrictTriangles
-- The construction of the cylinder of a collage is not exposed.
import all HigherToposTheory.Chapter5.CoherentCollageCylinder

/-!
# Strict triangles in the cylinder of the arrows

Let `B` be a simplicial category. The functor `FibrantArrow.cylinder` goes from the product of the
coherent nerve of the fibrant arrows of `B` with the interval to the coherent nerve of `B`. It sends
a triangle to a strict triangle if the first component of the triangle repeats its first or its last
vertex.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (fst snd)
open HigherAlgebra.CoherentNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialCategory.FibrantArrow

variable {C : SmallSimplicialCategory.{u}}

private instance mono_identityCollageFst_map (x y : simplicialCollage (𝟙 C)) :
    Mono ((SimplicialEnrichedCollage.identityCollageFst C).map x y) := by
  rcases x with a | a <;> rcases y with b | b
  · exact inferInstanceAs (Mono (𝟙 _))
  · exact inferInstanceAs (Mono (𝟙 _))
  · refine ⟨fun f g _ ↦ ?_⟩
    ext n x
    exact (f.app n x).property.elim
  · exact inferInstanceAs (Mono (𝟙 _))

/-- The cylinder sends a 2-simplex whose component in the nerve repeats its first or its last vertex
to a strict triangle. -/
theorem isStrictTriangle_cylinder (B : SmallSimplicialCategory.{u}) {l : ℕ}
    (s : (simplicialNerveFunctor.obj (category B)) _⦋l⦌) (θ : ⦋2⦌ ⟶ ⦋l⦌)
    (hθ : θ.toOrderHom 1 = θ.toOrderHom 0 ∨ θ.toOrderHom 1 = θ.toOrderHom 2)
    (z : (simplicialNerveFunctor.obj (category B) ⊗ (Δ[1] : SSet.{u})) _⦋2⦌)
    (hz : z.1 = (simplicialNerveFunctor.obj (category B)).map θ.op s) :
    IsStrictTriangle ((cylinder B).app _ z) := by
  let t := (coherentIdentityCollageIso (category B)).inv.app _ z
  have ht : (simplicialNerveFunctor.map (identityCollageCategoryProjection _)).app _ t =
      (simplicialNerveFunctor.obj (category B)).map θ.op s := by
    have h : (coherentIdentityCollageIso (category B)).inv ≫
        simplicialNerveFunctor.map (identityCollageCategoryProjection _) = fst _ _ := by
      rw [Iso.inv_comp_eq, coherentIdentityCollageIso_hom_fst]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋2⦌)) z).trans
      (show NatTrans.app (fst (simplicialNerveFunctor.obj (category B))
        (Δ[1] : SSet.{u}))
        (op ⦋2⦌) z = _ from hz)
  have h : IsStrictTriangle t := .of_map (identityCollageCategoryProjection _)
    mono_identityCollageFst_map (ht ▸ isStrictTriangle_map s θ hθ)
  let F : simplicialCollage (𝟙 (category B)) ⟶ B :=
    (show simplicialCollage (𝟙 (category B)) ⟶ simplicialCollage (𝟙 _) from
      SimplicialEnrichedCollage.identityCollageMap (𝟙 (category B))) ≫
      (show simplicialCollage (𝟙 (category B)) ⟶ B from
        SimplicialEnrichedCollage.desc (𝟙 (category B)) (srcFunctor B) (tgtFunctor B)
          (transformation B))
  have hF : (cylinder B).app _ z = (simplicialNerveFunctor.map F).app _ t := by
    have h : cylinder B = (coherentIdentityCollageIso (category B)).inv ≫
        simplicialNerveFunctor.map F :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (simplicialNerveFunctor.map_comp _ _).symm)
    rw [h]
    rfl
  exact hF ▸ h.map F

end HigherAlgebra.SimplicialCategory.FibrantArrow
