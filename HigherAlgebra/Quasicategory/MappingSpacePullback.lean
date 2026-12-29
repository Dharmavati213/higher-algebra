module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import HigherToposTheory.Chapter1.StrictRightMappingComposition
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-!
# Mapping spaces of a strict pullback over a category

Let `P` be the strict pullback of `p : X ⟶ N(C)` along a map `b : T ⟶ N(C)`. Suppose that the
mapping space of `T` between the images of two vertices of `P` is a point, and that the edges
between these images are sent by `b` to the morphism `f` of `C`. Then the mapping space of `P`
between the two vertices is isomorphic to the part over `f` of the mapping space of `X`.

Examples are the fiber of `p` over an object of `C`, where `f` is the identity, and the base change
of `p` along an edge of `N(C)`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap
  rightMappingSpaceHomEquiv rightMappingSpaceMapTo rightMappingSpaceMapTo_homEquiv
  rightMappingSpaceMap_homEquiv rightMappingSpaceVertexEquiv isPullback_rightMappingSpaceMap)
open HigherAlgebra.SimplicialSet
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

private theorem rightMappingSpaceVertexEquiv_mapTo_edge {X Y : SSet.{u}} (p : X ⟶ Y)
    (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌} (hx : p.app (op ⦋0⦌) x = x') (hy : p.app (op ⦋0⦌) y = y')
    (s : (rightMappingSpace x y) _⦋0⦌) :
    (rightMappingSpaceVertexEquiv _ _ ((rightMappingSpaceMapTo p x y hx hy).app _ s)).edge =
      p.app _ (rightMappingSpaceVertexEquiv x y s).edge := by
  subst hx hy
  have h : rightMappingSpaceMapTo p x y rfl rfl = rightMappingSpaceMap p x y := by
    apply (rightMappingSpaceHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← Category.id_comp (rightMappingSpaceMapTo p x y rfl rfl),
      ← Category.id_comp (rightMappingSpaceMap p x y), rightMappingSpaceMap_homEquiv]
    exact rightMappingSpaceMapTo_homEquiv p x y rfl rfl _
  rw [h]
  exact congrArg Edge.edge (HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map p x y s)

private theorem rightMappingSpace_nerve_map_injective {C : Type u} [SmallCategory C]
    {a b : (nerve C) _⦋0⦌} {n : SimplexCategory} (v : ⦋0⦌ ⟶ n) :
    Function.Injective ((rightMappingSpace a b).map v.op) := by
  intro s t h
  have key (s : (rightMappingSpace a b).obj (op n)) : (rightMappingSpace a b).map
      (SimplexCategory.const n ⦋0⦌ 0).op ((rightMappingSpace a b).map v.op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact (rightMappingSpace_nerve_map_eq _ (𝟙 _) s).trans (by simp)
  rw [← key s, h, key t]

/-- Let `P` be the strict pullback of `p : X ⟶ N(C)` and `b : T ⟶ N(C)`. If the mapping space of
`T` between the images of `x` and `y` is a point which `b` sends to `f`, then the mapping space of
`P` from `x` to `y` is the part over `f` of the mapping space of `X`. -/
theorem exists_isIso_mappingSpaceOver_of_isPullback {C : Type u} [SmallCategory C]
    {P T X : SSet.{u}} {a : P ⟶ X} {q : P ⟶ T} {p : X ⟶ nerve C} {b : T ⟶ nerve C}
    (sq : IsPullback a q p b) (x y : P _⦋0⦌) {M N : C} (f : M ⟶ N)
    (hT : IsTerminal (rightMappingSpace (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)))
    (hf : ∀ e : Edge (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y),
      b.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f) :
    ∃ l : rightMappingSpace x y ⟶
        (mappingSpaceOver p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) f : SSet.{u}),
      l ≫ (mappingSpaceOver p _ _ f).ι = rightMappingSpaceMap a x y ∧ IsIso l := by
  have pb := isPullback_rightMappingSpaceMap sq x y
  have hv (s : (rightMappingSpace x y) _⦋0⦌) :
      EdgeOver p (rightMappingSpaceVertexEquiv _ _ ((rightMappingSpaceMap a x y).app _ s)) f := by
    rw [HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map]
    exact (ConcreteCategory.congr_hom (congr_app sq.w (op ⦋1⦌))
      (rightMappingSpaceVertexEquiv x y s).edge).trans
        (hf ((rightMappingSpaceVertexEquiv x y s).map q))
  have hr : Subcomplex.range (rightMappingSpaceMap a x y) ≤
      mappingSpaceOver p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) f :=
    HigherToposTheory.range_le_fullSubcategory_of_vertices _ _ hv
  let l := Subcomplex.lift _ hr
  have hl : l ≫ (mappingSpaceOver p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) f).ι =
    rightMappingSpaceMap a x y := Subcomplex.lift_ι _ _
  have hx := congrArg (fun k : P ⟶ nerve C ↦ k.app (op ⦋0⦌) x) sq.w.symm
  have hy := congrArg (fun k : P ⟶ nerve C ↦ k.app (op ⦋0⦌) y) sq.w.symm
  have w : (mappingSpaceOver p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) f).ι ≫
      rightMappingSpaceMap p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) = hT.from _ ≫
      rightMappingSpaceMapTo b (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) hx hy := by
    ext ⟨n⟩ s
    let v : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
    apply rightMappingSpace_nerve_map_injective v
    refine (ConcreteCategory.congr_hom (((mappingSpaceOver p _ _ f).ι ≫
      rightMappingSpaceMap p _ _).naturality v.op) s).symm.trans (Eq.trans ?_
        (ConcreteCategory.congr_hom ((hT.from _ ≫
          rightMappingSpaceMapTo b _ _ hx hy).naturality v.op) s))
    apply (rightMappingSpaceVertexEquiv _ _).injective
    apply Edge.ext
    refine (congrArg Edge.edge
      (HigherToposTheory.StrictCompositeObstruction.vertexEquiv_map p _ _ _)).trans
      (Eq.trans ?_ (rightMappingSpaceVertexEquiv_mapTo_edge b _ _ hx hy _).symm)
    exact (s.property v).trans (hf _).symm
  let k := pb.lift _ _ w
  have hk : k ≫ rightMappingSpaceMap a x y = _ := pb.lift_fst _ _ w
  refine ⟨l, hl, k, ?_, ?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc, hk, hl, Category.id_comp]
    · exact hT.hom_ext _ _
  · rw [← cancel_mono (mappingSpaceOver p (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y) f).ι,
      Category.assoc, hl, hk, Category.id_comp]

/-- Let `B` be the strict pullback of `q : P ⟶ T` and `c : Z ⟶ T`. If the mapping spaces of `Z` and
`T` between the images of `x` and `y` are points, then the projection from `B` to `P` is an
isomorphism on the mapping space from `x` to `y`. -/
theorem isIso_rightMappingSpaceMap_of_isPullback {B P T Z : SSet.{u}} {j : B ⟶ P} {r : B ⟶ Z}
    {q : P ⟶ T} {c : Z ⟶ T} (sq : IsPullback j r q c) (x y : B _⦋0⦌)
    (hZ : IsTerminal (rightMappingSpace (r.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)))
    (hT : IsTerminal (rightMappingSpace (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) x))
      (q.app (op ⦋0⦌) (j.app (op ⦋0⦌) y)))) :
    IsIso (rightMappingSpaceMap j x y) :=
  (isPullback_rightMappingSpaceMap sq x y).isIso_fst_of_isIso (isIso_of_isTerminal hZ hT _)

/-- The mapping spaces of a point are points. -/
theorem nonempty_isTerminal_rightMappingSpace_point (x y : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Nonempty (IsTerminal (rightMappingSpace x y)) := by
  have h (z : (Δ[0] : SSet.{u}) _⦋0⦌) : z = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rw [h x, h y]
  exact ⟨LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
    (le_refl (0 : Fin 1))⟩

end HigherAlgebra.Quasicategory
