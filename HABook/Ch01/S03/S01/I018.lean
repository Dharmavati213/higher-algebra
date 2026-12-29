module

public import HASpec.Ch01.S03.S01.I018
import HigherAlgebra.DGCategory.Cat

public section

open CategoryTheory HigherAlgebra

universe w v u

namespace HABook

/-- Higher Algebra, Definition 1.3.1.18. Differential graded functors form a category, and the
homotopy category is a functor on this category. -/
theorem dgFunctor : HASpec.dgFunctor.{w, v, u} := by
  intro k _ Data IsDG DG Ob Map comp one Fun
  let toDGCat : DG → DGCat.{w, v} k := fun C =>
    ⟨Ob C, Map C, fun h => C.1.2.2.1 _ _ _ h, one C, C.2.1 _ _ _ _ _ _,
      (C.2.2.1 _ _ _).1, (C.2.2.1 _ _ _).2, C.2.2.2 _ _ _ _ _ _ _ _ _ _⟩
  let e {C D : DG} : DGFunctor (toDGCat C).str (toDGCat D).str ≃ Fun C D :=
    { toFun := fun F => ⟨⟨F.obj, F.map⟩, F.map_one, fun _ _ _ _ _ _ h f g => F.map_comp h g f⟩
      invFun := fun F => ⟨F.1.1, F.1.2, F.2.1, fun h g f => F.2.2 _ _ _ _ _ _ h f g⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cat : Category.{max w v} DG := InducedCategory.instCategory (F := toDGCat)
  refine ⟨cat,
    fun {C D} => (InducedCategory.homEquiv (F := toDGCat)).trans (e (C := C) (D := D)),
    fun _ => rfl, fun _ _ _ _ _ => rfl,
    inducedFunctor toDGCat ⋙ DGCat.homotopyCategoryFunctor k, fun _ => Equiv.refl _,
    fun {C X Y} f => (Submodule.Quotient.mk f : (toDGCat C).str.HomotopyHom X Y),
    fun C X Y => Submodule.Quotient.mk_surjective ((toDGCat C).str.zeroBoundaries X Y),
    fun C X Y f g => DGCategory.homotopyClass_eq_iff (D := (toDGCat C).str) f g,
    fun C X f hf => congrArg _ (Subtype.ext hf),
    fun C X Y Z f g c hc => congrArg _ (Subtype.ext hc),
    fun C D F X Y f f' hf => ?_⟩
  exact congrArg (fun t => (⟨F.hom.obj X, F.hom.obj Y, t⟩ :
      Σ A B : (DGCat.homotopyCategoryFunctor k).obj (toDGCat D), A ⟶ B))
    ((DGCat.homotopyCategoryFunctor_map_mk F.hom f).trans (congrArg _ (Subtype.ext hf.symm)))

end HABook
