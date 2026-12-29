module

public import HigherAlgebra.Quasicategory.MappingSpaceOver
public import HigherAlgebra.Quasicategory.RightFibrationTransport
public import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import HigherAlgebra.Quasicategory.CocartesianFamilies
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Precomposition on mapping spaces

Let `y` be an object of a quasicategory `X`. The objects over `y` form a right fibration over `X`,
and the right mapping space from `s` to `y` is its fiber over `s`. Precomposition with an edge
`g : s' ⟶ s` is transport along `g` in this right fibration. As a map of simplicial sets it is not
unique, so we use a predicate: for maps `φ'` and `φ` from `A` to the mapping spaces from `s'` and
from `s` to `y`, the statement `IsPrecomposition g φ' φ` says that `φ'` is a transport of `φ`.

An edge between objects over `y` is a triangle in `X`. Hence precomposition with an edge over `h`
sends the part of the mapping space over `f` to the part over `h ≫ f`. Precompositions with
homotopic edges are homotopic, and precomposition with an invertible edge over an identity is a
homotopy equivalence.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse leftJoinExtensions
  leftJoinExtensionsProjection rightFibrations_leftJoinExtensionsProjection rightMappingSpace
  rightMappingSpaceVertexEquiv simplicialJoin simplicialJoinBifunctor simplicialJoinInl
  simplicialJoinStdIso simplicialJoinStdIso_inl simplicialJoinStdIso_naturality
  simplicialJoinUnderRightAdjunction simplicialJoinUnderRight_homEquiv_app_right)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {X A : SSet.{u}} {s s' y : X _⦋0⦌}

/-- The right mapping space from `s` to `y` is the fiber over `s` of the projection from the objects
over `y`. This is its inclusion. -/
noncomputable abbrev rightMappingSpaceToOver (s y : X _⦋0⦌) :
    rightMappingSpace s y ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) :=
  pullback.fst _ _

private theorem toOver_projection (s y : X _⦋0⦌) :
    rightMappingSpaceToOver s y ≫ leftJoinExtensionsProjection _ = SSet.const s :=
  pullback.condition.trans (SSet.comp_const _ _)

private theorem toOver_ext {a b : A ⟶ rightMappingSpace s y}
    (h : a ≫ rightMappingSpaceToOver s y = b ≫ rightMappingSpaceToOver s y) : a = b :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem exists_lift_toOver
    {f : A ⟶ leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)}
    (hf : f ≫ leftJoinExtensionsProjection _ = SSet.const s) :
    ∃ l : A ⟶ rightMappingSpace s y, l ≫ rightMappingSpaceToOver s y = f :=
  ⟨pullback.lift f (stdSimplex.isTerminalObj₀.from _) (by rw [hf, SSet.comp_const]),
    pullback.lift_fst _ _ _⟩

/-- The edge of a vertex of a mapping space, in terms of the join of two points. -/
private theorem rightMappingSpaceVertexEquiv_edge (x w : X _⦋0⦌)
    (s : (rightMappingSpace x w) _⦋0⦌) :
    (rightMappingSpaceVertexEquiv x w s).edge =
      SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
        ((rightMappingSpaceToOver x w).app _ s).right) := by
  let P := (Δ[0] : SSet.{u})
  let p : Under P := Under.mk (SSet.const w)
  let e := (simplicialJoinUnderRightAdjunction P).homEquiv P p
  let f : rightMappingSpace x w ⟶ leftJoinExtensions p.hom :=
    pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x : P ⟶ X)
  let a := e.symm (SSet.yonedaEquiv.symm s ≫ f)
  have eq := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 P))
  change ((e a).app _ (SSet.yonedaEquiv (𝟙 P))).right = _ at eq
  rw [show e a = SSet.yonedaEquiv.symm s ≫ f from e.apply_symm_apply _] at eq
  change (f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s).app _ (SSet.yonedaEquiv (𝟙 P)))).right = _ at eq
  rw [SSet.yonedaEquiv_symm_app_id, Equiv.symm_apply_apply] at eq
  have mapId : simplicialJoinBifunctor.map (𝟙 P ×ₘ 𝟙 P) = 𝟙 _ :=
    simplicialJoinBifunctor.map_id _
  rw [mapId] at eq
  let aMap : simplicialJoin P P ⟶ X := a.right
  let fMap : simplicialJoin P P ⟶ X := (f.app (op ⦋0⦌) s).right
  change fMap = 𝟙 _ ≫ aMap at eq
  rw [Category.id_comp] at eq
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫ aMap) =
    SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫ fMap)
  rw [eq]

private theorem map_δ_simplicialJoinStdIso (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso.{u} 1 0).hom =
      (simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  have hId : stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 Δ[0] := stdSimplex.map_id _
  rw [← hId, CosimplicialObject.δ, simplicialJoinStdIso_naturality]
  congr 1
  apply congrArg stdSimplex.map
  ext k : 3
  fin_cases i <;> fin_cases k <;> decide

private theorem simplicialJoinInl_simplicialJoinStdIso :
    simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso.{u} 1 0).hom =
      stdSimplex.δ (2 : Fin 3) := by
  rw [simplicialJoinStdIso_inl, CosimplicialObject.δ]
  apply congrArg stdSimplex.map
  ext k : 3
  fin_cases k <;> decide

/-- An edge between objects over `y` is a triangle. -/
private theorem over_triangle {s' s y : X _⦋0⦌} (g : Edge s' s) (u : (rightMappingSpace s' y) _⦋0⦌)
    (v : (rightMappingSpace s y) _⦋0⦌)
    (ε : Edge ((rightMappingSpaceToOver s' y).app _ u) ((rightMappingSpaceToOver s y).app _ v))
    (hε : (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).app _ ε.edge =
      g.edge) :
    Nonempty (Edge.CompStruct g (rightMappingSpaceVertexEquiv s y v)
      (rightMappingSpaceVertexEquiv s' y u)) := by
  let r : simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ X := ε.edge.right
  let j := simplicialJoinStdIso.{u} 1 0
  have edge (i : Fin 2) :
      stdSimplex.δ i.castSucc ≫ j.inv = (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      map_δ_simplicialJoinStdIso, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have face (i : Fin 2) : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ r =
      ((leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).δ i ε.edge).right := rfl
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (j.inv ≫ r)) ?_ ?_ ?_⟩
  · have base : stdSimplex.δ (2 : Fin 3) ≫ j.inv = simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
      rw [← simplicialJoinInl_simplicialJoinStdIso, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, base]
    exact hε
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, rightMappingSpaceVertexEquiv_edge]
    change SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2).castSucc ≫ j.inv) ≫ r) = _
    rw [edge, Category.assoc, face, ε.tgt_eq]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, rightMappingSpaceVertexEquiv_edge]
    change SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2).castSucc ≫ j.inv) ≫ r) = _
    rw [edge, Category.assoc, face, ε.src_eq]

/-- The map `φ'` is a precomposition of `φ` with the edge `g`: there is a homotopy from `φ'` to `φ`
in the simplicial set of objects over `y`, and it lies over `g`. -/
@[expose] def IsPrecomposition (g : Edge s' s) (φ' : A ⟶ rightMappingSpace s' y)
    (φ : A ⟶ rightMappingSpace s y) : Prop :=
  IsTransport (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) g
    (φ' ≫ rightMappingSpaceToOver s' y) (φ ≫ rightMappingSpaceToOver s y)

variable [X.Quasicategory]

/-- Every map to a mapping space has a precomposition with a given edge. -/
theorem exists_isPrecomposition (g : Edge s' s) (φ : A ⟶ rightMappingSpace s y) :
    ∃ φ' : A ⟶ rightMappingSpace s' y, IsPrecomposition g φ' φ := by
  obtain ⟨f', hf', hp⟩ := exists_isTransport
    (rightFibrations_leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)) g
    (f := φ ≫ rightMappingSpaceToOver s y)
    (by rw [Category.assoc, toOver_projection, SSet.comp_const])
  obtain ⟨l, rfl⟩ := exists_lift_toOver hp
  exact ⟨l, hf'⟩

omit [X.Quasicategory] in
/-- At a vertex, precomposition with `g` is given by a triangle with first edge `g`. -/
theorem IsPrecomposition.nonempty_compStruct {g : Edge s' s} {φ' : A ⟶ rightMappingSpace s' y}
    {φ : A ⟶ rightMappingSpace s y} (h : IsPrecomposition g φ' φ) (a : A _⦋0⦌) :
    Nonempty (Edge.CompStruct g (rightMappingSpaceVertexEquiv s y (φ.app _ a))
      (rightMappingSpaceVertexEquiv s' y (φ'.app _ a))) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  obtain ⟨ε, hε⟩ := exists_edge_of_cylinder H h₀ h₁ a
  refine over_triangle g (φ'.app _ a) (φ.app _ a) ε ?_
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, hε, Category.assoc, hH, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- Precompositions with homotopic edges are homotopic. -/
theorem IsPrecomposition.nonempty_homotopy {g g' : Edge s' s}
    (τ : Edge.CompStruct (Edge.id s') g' g) {φ₁ φ₂ : A ⟶ rightMappingSpace s' y}
    {φ : A ⟶ rightMappingSpace s y} (h₁ : IsPrecomposition g φ₁ φ)
    (h₂ : IsPrecomposition g' φ₂ φ) : Nonempty (SSet.Homotopy φ₁ φ₂) := by
  obtain ⟨H, h0, h1, hH⟩ := isTransport_id_iff.1 (IsTransport.cancel
    (rightFibrations_leftJoinExtensionsProjection _) τ h₂ h₁)
  obtain ⟨l, rfl⟩ := exists_lift_toOver hH
  refine ⟨LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder l ?_ ?_⟩
  · exact toOver_ext (by rw [Category.assoc, h0])
  · exact toOver_ext (by rw [Category.assoc, h1])

/-- Precompositions with the two short edges of a triangle compose to a precomposition with the long
edge. -/
theorem IsPrecomposition.comp {s'' : X _⦋0⦌} {g : Edge s' s} {h : Edge s'' s'} {k : Edge s'' s}
    (τ : Edge.CompStruct h g k) {φ'' : A ⟶ rightMappingSpace s'' y}
    {φ' : A ⟶ rightMappingSpace s' y} {φ : A ⟶ rightMappingSpace s y}
    (h₁ : IsPrecomposition h φ'' φ') (h₂ : IsPrecomposition g φ' φ) : IsPrecomposition k φ'' φ :=
  IsTransport.comp (rightFibrations_leftJoinExtensionsProjection _) τ h₁ h₂

omit [X.Quasicategory] in
/-- A precomposition can be reindexed along a map of parameters. -/
theorem IsPrecomposition.reindex {B : SSet.{u}} {g : Edge s' s} {φ' : A ⟶ rightMappingSpace s' y}
    {φ : A ⟶ rightMappingSpace s y} (h : IsPrecomposition g φ' φ) (k : B ⟶ A) :
    IsPrecomposition g (k ≫ φ') (k ≫ φ) := by
  simpa only [IsPrecomposition, Category.assoc] using IsTransport.precomp h k

omit [X.Quasicategory] in
/-- Every map is a precomposition of itself with the degenerate edge. -/
theorem isPrecomposition_id (φ : A ⟶ rightMappingSpace s y) :
    IsPrecomposition (Edge.id s) φ φ :=
  isTransport_id_iff.2 ⟨fst _ _ ≫ φ ≫ rightMappingSpaceToOver s y, by simp, by simp, by
    rw [Category.assoc, Category.assoc, toOver_projection, SSet.comp_const, SSet.comp_const]⟩

/-! ### Precomposition on the parts over a morphism -/

variable {C : Type u} [SmallCategory C] {p : X ⟶ nerve C} {L M N : C} {f : M ⟶ N}

/-- Precomposition with an edge over `h` is a map from the part of the mapping space over `f` to the
part over `h ≫ f`. -/
theorem exists_isPrecomposition_mappingSpaceOver (y : X _⦋0⦌) (f : M ⟶ N) {h : L ⟶ M}
    {g : Edge s' s} (hg : EdgeOver p g h) :
    ∃ φ : (mappingSpaceOver p s y f : SSet.{u}) ⟶ (mappingSpaceOver p s' y (h ≫ f) : SSet.{u}),
      IsPrecomposition g (φ ≫ (mappingSpaceOver p s' y (h ≫ f)).ι)
        (mappingSpaceOver p s y f).ι := by
  obtain ⟨l, hl⟩ := exists_isPrecomposition g (mappingSpaceOver p s y f).ι
  refine ⟨Subcomplex.lift l
    (HigherToposTheory.range_le_fullSubcategory_of_vertices _ l fun a ↦ ?_), ?_⟩
  · exact hg.comp (hl.nonempty_compStruct a).some (mem_mappingSpaceOver_zero.1 a.2)
  · rwa [Subcomplex.lift_ι]

private theorem nonempty_homotopy_of_inverse {f' : L ⟶ N} {g : Edge s' s} {h : Edge s s'}
    (τ : Edge.CompStruct h g (Edge.id s))
    {φ : (mappingSpaceOver p s y f : SSet.{u}) ⟶ (mappingSpaceOver p s' y f' : SSet.{u})}
    {ψ : (mappingSpaceOver p s' y f' : SSet.{u}) ⟶ (mappingSpaceOver p s y f : SSet.{u})}
    (hφ : IsPrecomposition g (φ ≫ (mappingSpaceOver p s' y f').ι) (mappingSpaceOver p s y f).ι)
    (hψ : IsPrecomposition h (ψ ≫ (mappingSpaceOver p s y f).ι) (mappingSpaceOver p s' y f').ι) :
    Nonempty (SSet.Homotopy (φ ≫ ψ) (𝟙 _)) := by
  refine nonempty_homotopy_of_comp_ι ?_
  rw [Category.assoc, Category.id_comp]
  exact ((hψ.reindex φ).comp τ hφ).nonempty_homotopy (Edge.CompStruct.idComp _)
    (isPrecomposition_id _)

/-- Precomposition with an invertible edge over an identity is a homotopy equivalence on each part
of the mapping space. -/
theorem exists_hasSimplicialHomotopyInverse_isPrecomposition (y : X _⦋0⦌) (f : M ⟶ N)
    {g : Edge s' s} (I : g.InvStruct) (hg : EdgeOver p g (𝟙 M)) :
    ∃ φ : (mappingSpaceOver p s y f : SSet.{u}) ⟶ (mappingSpaceOver p s' y f : SSet.{u}),
      HasSimplicialHomotopyInverse φ ∧
        IsPrecomposition g (φ ≫ (mappingSpaceOver p s' y f).ι) (mappingSpaceOver p s y f).ι := by
  obtain ⟨φ, hφ⟩ := exists_isPrecomposition_mappingSpaceOver y f hg
  obtain ⟨ψ, hψ⟩ := exists_isPrecomposition_mappingSpaceOver y f (hg.inv I)
  revert φ ψ
  rw [Category.id_comp]
  intro φ hφ ψ hψ
  exact ⟨φ, ⟨ψ, nonempty_homotopy_of_inverse I.invHomId hφ hψ,
    nonempty_homotopy_of_inverse I.homInvId hψ hφ⟩, hφ⟩

end HigherAlgebra.Quasicategory
