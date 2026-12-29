module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Families of maps with fixed ends

Let `x` and `y` be vertices of a simplicial set `C`. The mapping space of `x` and `y` is the
simplicial set of arrows from `x` to `y` with fixed ends. A family of such arrows, indexed by a
simplicial set `K`, is the same as an arrow of `K`-diagrams from the constant diagram at `x` to the
constant diagram at `y`. We state this as an isomorphism of simplicial sets and show that it is
natural in `K` and in `C`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {A B D T : SSet.{u}}

/-- Two maps to a mapping space are equal if they are given by the same map on `Δ[1] ⊗ T`. -/
theorem mappingFiber_hom_ext {x y : A _⦋0⦌} {f g : T ⟶ cylinderMappingFiber x y}
    (h : (cylinderMappingFiberHomEquiv x y f).val = (cylinderMappingFiberHomEquiv x y g).val) :
    f = g :=
  (cylinderMappingFiberHomEquiv x y).injective (Subtype.ext h)

/-- The map of mapping spaces given by a map `m : A ⟶ B` which sends `x` to `x'` and `y` to `y'`. -/
noncomputable def mappingFiberMap (m : A ⟶ B) {x y : A _⦋0⦌} {x' y' : B _⦋0⦌}
    (hx : m.app _ x = x') (hy : m.app _ y = y') :
    cylinderMappingFiber x y ⟶ cylinderMappingFiber x' y' :=
  (cylinderMappingFiberHomEquiv _ _).symm
    ⟨(cylinderMappingFiberHomEquiv x y (𝟙 _)).val ≫ m, by
      rw [← Category.assoc, (cylinderMappingFiberHomEquiv x y (𝟙 _)).property.1, SSet.const_comp,
        hx], by
      rw [← Category.assoc, (cylinderMappingFiberHomEquiv x y (𝟙 _)).property.2, SSet.const_comp,
        hy]⟩

section

variable (m : A ⟶ B) {x y : A _⦋0⦌} {x' y' : B _⦋0⦌} (hx : m.app _ x = x') (hy : m.app _ y = y')

/-- The map `mappingFiberMap m` is given by composition with `m`. -/
theorem homEquiv_comp_mappingFiberMap (f : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv x' y' (f ≫ mappingFiberMap m hx hy)).val =
      (cylinderMappingFiberHomEquiv x y f).val ≫ m := by
  rw [cylinderMappingFiberHomEquiv_naturality, mappingFiberMap, Equiv.apply_symm_apply,
    ← Category.assoc, ← cylinderMappingFiberHomEquiv_naturality, Category.comp_id]

/-- With the images of the ends as ends this is the map `cylinderMappingFiberMap`. -/
theorem mappingFiberMap_rfl (x y : A _⦋0⦌) :
    mappingFiberMap m (x := x) (y := y) rfl rfl = cylinderMappingFiberMap m x y :=
  mappingFiber_hom_ext (by
    rw [← Category.id_comp (mappingFiberMap m rfl rfl), homEquiv_comp_mappingFiberMap,
      ← cylinderMappingFiberMap_homEquiv, Category.id_comp])

/-- The map of mapping spaces given by the identity. -/
theorem mappingFiberMap_id (x y : A _⦋0⦌) :
    mappingFiberMap (𝟙 A) (x := x) (y := y) (x' := x) (y' := y) rfl rfl = 𝟙 _ := by
  apply mappingFiber_hom_ext
  rw [← Category.id_comp (mappingFiberMap _ _ _), homEquiv_comp_mappingFiberMap, Category.comp_id]

/-- The map of mapping spaces given by a composite. -/
theorem mappingFiberMap_comp (n : B ⟶ D) {x'' y'' : D _⦋0⦌} (hx' : n.app _ x' = x'')
    (hy' : n.app _ y' = y'') (h : (m ≫ n).app _ x = x'') (h' : (m ≫ n).app _ y = y'') :
    mappingFiberMap (m ≫ n) h h' = mappingFiberMap m hx hy ≫ mappingFiberMap n hx' hy' :=
  mappingFiber_hom_ext (by
    rw [homEquiv_comp_mappingFiberMap, ← Category.id_comp (mappingFiberMap m hx hy),
      homEquiv_comp_mappingFiberMap, ← Category.id_comp (mappingFiberMap (m ≫ n) h h'),
      homEquiv_comp_mappingFiberMap, Category.assoc])

/-- The edge given by the image of a vertex of a mapping space. -/
theorem vertexEquiv_mappingFiberMap (v : (cylinderMappingFiber x y) _⦋0⦌) :
    (cylinderMappingFiberVertexEquiv x' y' ((mappingFiberMap m hx hy).app _ v)).edge =
      m.app _ (cylinderMappingFiberVertexEquiv x y v).edge := by
  subst hx hy
  rw [mappingFiberMap_rfl, cylinderMappingFiberVertexEquiv_naturality, SSet.Edge.map_edge]

end

/-! ### Families -/

section Family

variable {C : SSet.{u}} (K : SSet.{u})

/-- The constant diagram at `x`, as a vertex of the simplicial set of diagrams. -/
@[expose] noncomputable def constVertex (x : C _⦋0⦌) : ((ihom K).obj C) _⦋0⦌ :=
  SSet.functionSpaceVertexEquiv K C (SSet.const x)

/-- The constant map at the vertex given by `f` corresponds to the projection followed by `f`. -/
theorem uncurry_const (f : K ⟶ C) :
    uncurry (SSet.const (SSet.functionSpaceVertexEquiv K C f) : T ⟶ (ihom K).obj C) =
      CartesianMonoidalCategory.fst K T ≫ f := by
  have h : functionSpaceDiagramPoint f = SSet.const (SSet.functionSpaceVertexEquiv K C f) :=
    SSet.yonedaEquiv_symm_zero _
  simpa only [h, SSet.comp_const] using uncurry_functionSpaceDiagramPoint f T

/-- The exchange of the index of a family and the interval. -/
private noncomputable def exchange (T : SSet.{u}) :
    K ⊗ ((Δ[1] : SSet.{u}) ⊗ T) ≅ (Δ[1] : SSet.{u}) ⊗ (K ⊗ T) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) T ≪≫ α_ _ _ _

private theorem whiskerLeft_endpoint_exchange (i : Fin 2) :
    K ◁ leftCylinderEndpoint i T ≫ (exchange K T).hom = leftCylinderEndpoint i (K ⊗ T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [exchange, leftCylinderEndpoint, SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [exchange, leftCylinderEndpoint]

private theorem exchange_naturality_right {T' : SSet.{u}} (k : T' ⟶ T) :
    K ◁ ((Δ[1] : SSet.{u}) ◁ k) ≫ (exchange K T).hom =
      (exchange K T').hom ≫ (Δ[1] : SSet.{u}) ◁ (K ◁ k) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [exchange]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [exchange]

private theorem exchange_naturality_left {K' : SSet.{u}} (k : K' ⟶ K) :
    (k ▷ ((Δ[1] : SSet.{u}) ⊗ T)) ≫ (exchange K T).hom =
      (exchange K' T).hom ≫ (Δ[1] : SSet.{u}) ◁ (k ▷ T) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [exchange]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [exchange]

private theorem endpoint_curry (i : Fin 2) (x : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⊗ (K ⊗ T) ⟶ C) :
    leftCylinderEndpoint i T ≫ curry ((exchange K T).hom ≫ f) = SSet.const (constVertex K x) ↔
      leftCylinderEndpoint i (K ⊗ T) ≫ f = SSet.const x := by
  rw [← uncurry_injective.eq_iff, uncurry_natural_left, uncurry_curry, constVertex, uncurry_const,
    SSet.comp_const, ← Category.assoc, whiskerLeft_endpoint_exchange]

/-- Families of families of arrows, as maps to the mapping space of constant diagrams. -/
private noncomputable def familyEquiv (T : SSet.{u}) (x y : C _⦋0⦌) :
    (T ⟶ (ihom K).obj (cylinderMappingFiber x y)) ≃
      (T ⟶ cylinderMappingFiber (constVertex K x) (constVertex K y)) where
  toFun f := (cylinderMappingFiberHomEquiv _ _).symm
    ⟨curry ((exchange K T).hom ≫ (cylinderMappingFiberHomEquiv x y (uncurry f)).val),
      (endpoint_curry K 0 x _).2 (cylinderMappingFiberHomEquiv x y _).property.1,
      (endpoint_curry K 1 y _).2 (cylinderMappingFiberHomEquiv x y _).property.2⟩
  invFun g := curry ((cylinderMappingFiberHomEquiv x y).symm
    ⟨(exchange K T).inv ≫ uncurry (cylinderMappingFiberHomEquiv _ _ g).val, by
      constructor
      · rw [← endpoint_curry, Iso.hom_inv_id_assoc, curry_uncurry]
        exact (cylinderMappingFiberHomEquiv _ _ g).property.1
      · rw [← endpoint_curry, Iso.hom_inv_id_assoc, curry_uncurry]
        exact (cylinderMappingFiberHomEquiv _ _ g).property.2⟩)
  left_inv f := by
    apply uncurry_injective
    rw [uncurry_curry]
    apply mappingFiber_hom_ext
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (congrArg ((exchange K T).inv ≫ ·) (uncurry_curry _)).trans (Iso.inv_hom_id_assoc _ _)
  right_inv g := by
    apply mappingFiber_hom_ext
    rw [Equiv.apply_symm_apply]
    refine (congrArg (fun a => curry ((exchange K T).hom ≫ a)) ((congrArg _
      (congrArg _ (uncurry_curry _))).trans (congrArg Subtype.val
        (Equiv.apply_symm_apply _ _)))).trans ?_
    rw [Iso.hom_inv_id_assoc, curry_uncurry]

private theorem familyEquiv_val {x y : C _⦋0⦌} (f : T ⟶ (ihom K).obj (cylinderMappingFiber x y)) :
    (cylinderMappingFiberHomEquiv _ _ (familyEquiv K T x y f)).val =
      curry ((exchange K T).hom ≫ (cylinderMappingFiberHomEquiv x y (uncurry f)).val) :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem comp_familyEquiv {T' : SSet.{u}} (k : T' ⟶ T) {x y : C _⦋0⦌}
    (f : T ⟶ (ihom K).obj (cylinderMappingFiber x y)) :
    k ≫ familyEquiv K T x y f = familyEquiv K T' x y (k ≫ f) := by
  apply mappingFiber_hom_ext
  rw [cylinderMappingFiberHomEquiv_naturality, familyEquiv_val, familyEquiv_val,
    uncurry_natural_left, cylinderMappingFiberHomEquiv_naturality]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
    exchange_naturality_right, Category.assoc]

/-- A `K`-indexed family of arrows from `x` to `y` is an arrow between the constant `K`-diagrams at
`x` and `y`. -/
noncomputable def familyIso (x y : C _⦋0⦌) : (ihom K).obj (cylinderMappingFiber x y) ≅
    cylinderMappingFiber (constVertex K x) (constVertex K y) where
  hom := familyEquiv K _ x y (𝟙 _)
  inv := (familyEquiv K _ x y).symm (𝟙 _)
  hom_inv_id := by
    apply (familyEquiv K _ x y).injective
    rw [← comp_familyEquiv, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by rw [comp_familyEquiv, Category.comp_id, Equiv.apply_symm_apply]

private theorem comp_familyIso_hom {x y : C _⦋0⦌}
    (f : T ⟶ (ihom K).obj (cylinderMappingFiber x y)) :
    f ≫ (familyIso K x y).hom = familyEquiv K T x y f := by
  rw [familyIso, comp_familyEquiv, Category.comp_id]

variable {K}

/-- `constVertex` is natural in the target. -/
theorem ihom_map_app_constVertex (H : C ⟶ D) (x : C _⦋0⦌) :
    ((ihom K).map H).app _ (constVertex K x) = constVertex K (H.app _ x) := by
  rw [constVertex, constVertex, ← SSet.const_comp]
  exact SSet.functionSpaceVertexEquiv_post _ _

/-- `constVertex` is natural in the index. -/
theorem pre_app_constVertex {K' : SSet.{u}} (k : K' ⟶ K) (x : C _⦋0⦌) :
    ((pre k).app C).app _ (constVertex K x) = constVertex K' x :=
  (SSet.functionSpaceVertexEquiv_pre _ _).trans (by rw [SSet.comp_const, constVertex])

/-- The values of the constant diagram. -/
theorem evalAtVertex_app_constVertex (k : K _⦋0⦌) (x : C _⦋0⦌) :
    (evalAtVertex k C).app _ (constVertex K x) = x := by
  rw [constVertex, evalAtVertex_app_functionSpaceVertexEquiv]
  simp [SSet.const_app]

/-- The functor which sends a vertex to the constant diagram. -/
noncomputable def constDiagram (K C : SSet.{u}) : C ⟶ (ihom K).obj C :=
  curry (CartesianMonoidalCategory.snd _ _)

variable (K) in
/-- The value of the functor of constant diagrams at a vertex. -/
theorem constDiagram_app (x : C _⦋0⦌) : (constDiagram K C).app _ x = constVertex K x := by
  have h : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ constDiagram K C =
      SSet.const (constVertex K x) := by
    apply uncurry_injective
    rw [uncurry_natural_left, constDiagram, uncurry_curry, constVertex, uncurry_const,
      CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
  rw [SSet.const_comp] at h
  simpa [SSet.const_app] using
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The values of the constant diagrams. -/
theorem constDiagram_comp_evalAtVertex (k : K _⦋0⦌) :
    constDiagram K C ≫ evalAtVertex k C = 𝟙 C := by
  rw [comp_evalAtVertex, constDiagram, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- The restriction of constant diagrams along a map of index simplicial sets. -/
theorem constDiagram_comp_pre {K' : SSet.{u}} (k : K' ⟶ K) :
    constDiagram K C ≫ (pre k).app C = constDiagram K' C := by
  apply uncurry_injective
  rw [uncurry_pre_app, constDiagram, constDiagram, uncurry_curry, uncurry_curry,
    CartesianMonoidalCategory.whiskerRight_snd]

/-- The functor of constant diagrams is natural. -/
theorem constDiagram_comp_ihom_map (H : C ⟶ D) :
    constDiagram K C ≫ (ihom K).map H = H ≫ constDiagram K D := by
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_natural_left, constDiagram, constDiagram, uncurry_curry,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]

/-- `familyIso` is natural in the simplicial set of the arrows. -/
theorem familyIso_hom_comp_map (H : C ⟶ D) {x y : C _⦋0⦌} {x' y' : D _⦋0⦌}
    (hx : H.app _ x = x') (hy : H.app _ y = y')
    (hx' : ((ihom K).map H).app _ (constVertex K x) = constVertex K x')
    (hy' : ((ihom K).map H).app _ (constVertex K y) = constVertex K y') :
    (familyIso K x y).hom ≫ mappingFiberMap ((ihom K).map H) hx' hy' =
      (ihom K).map (mappingFiberMap H hx hy) ≫ (familyIso K x' y').hom := by
  apply mappingFiber_hom_ext
  rw [homEquiv_comp_mappingFiberMap, familyIso, familyEquiv_val, comp_familyIso_hom,
    familyEquiv_val, uncurry_id_eq_ev, ← curry_natural_right, Category.assoc,
    ← homEquiv_comp_mappingFiberMap _ hx hy, ← Category.id_comp ((ihom K).map _),
    uncurry_natural_right, uncurry_id_eq_ev]

/-- `familyIso` is natural in the index. -/
theorem familyIso_hom_comp_pre {K' : SSet.{u}} (k : K' ⟶ K) (x y : C _⦋0⦌) :
    (familyIso K x y).hom ≫
        mappingFiberMap ((pre k).app C) (pre_app_constVertex k x) (pre_app_constVertex k y) =
      (pre k).app _ ≫ (familyIso K' x y).hom := by
  apply mappingFiber_hom_ext
  rw [homEquiv_comp_mappingFiberMap, familyIso, familyEquiv_val, comp_familyIso_hom,
    familyEquiv_val, uncurry_id_eq_ev, uncurry_pre, cylinderMappingFiberHomEquiv_naturality]
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc,
    exchange_naturality_left]

/-- The values of the arrow of constant diagrams given by a family. -/
theorem familyIso_hom_comp_evalAtVertex (k : K _⦋0⦌) (x y : C _⦋0⦌) :
    (familyIso K x y).hom ≫ mappingFiberMap (evalAtVertex k C) (evalAtVertex_app_constVertex k x)
        (evalAtVertex_app_constVertex k y) = evalAtVertex k _ := by
  apply mappingFiber_hom_ext
  rw [homEquiv_comp_mappingFiberMap, familyIso, familyEquiv_val, comp_evalAtVertex, uncurry_curry,
    uncurry_id_eq_ev, evalAtVertex, PointwiseIsomorphisms.evaluation,
    cylinderMappingFiberHomEquiv_naturality, ← Category.assoc]
  congr 1

/-- The constant families correspond to the constant arrows. -/
theorem constDiagram_comp_familyIso_hom (x y : C _⦋0⦌) :
    constDiagram K (cylinderMappingFiber x y) ≫ (familyIso K x y).hom =
      mappingFiberMap (constDiagram K C) (constDiagram_app K x) (constDiagram_app K y) := by
  apply mappingFiber_hom_ext
  rw [comp_familyIso_hom, familyEquiv_val, ← Category.id_comp (mappingFiberMap _ _ _),
    homEquiv_comp_mappingFiberMap, constDiagram, uncurry_curry,
    ← Category.comp_id (CartesianMonoidalCategory.snd K (cylinderMappingFiber x y)),
    cylinderMappingFiberHomEquiv_naturality]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, constDiagram, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc]
  congr 1

/-- The edge between constant diagrams given by a family of arrows. -/
noncomputable def familyEdge {x y : C _⦋0⦌} (f : K ⟶ cylinderMappingFiber x y) :
    SSet.Edge (constVertex K x) (constVertex K y) :=
  cylinderMappingFiberVertexEquiv _ _
    ((familyIso K x y).hom.app _ (SSet.functionSpaceVertexEquiv _ _ f))

/-- Every edge between constant diagrams is given by a family of arrows. -/
theorem exists_familyEdge_eq {x y : C _⦋0⦌} (e : SSet.Edge (constVertex K x) (constVertex K y)) :
    ∃ f : K ⟶ cylinderMappingFiber x y, familyEdge f = e := by
  obtain ⟨v, rfl⟩ := (cylinderMappingFiberVertexEquiv _ _).surjective e
  refine ⟨(SSet.functionSpaceVertexEquiv _ _).symm ((familyIso K x y).inv.app _ v), ?_⟩
  rw [familyEdge, Equiv.apply_symm_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    Iso.inv_hom_id]
  rfl

/-- `familyEdge` is natural in the index. -/
theorem familyEdge_comp_left {K' : SSet.{u}} (k : K' ⟶ K) {x y : C _⦋0⦌}
    (f : K ⟶ cylinderMappingFiber x y) :
    (familyEdge (k ≫ f)).edge = ((pre k).app C).app _ (familyEdge f).edge := by
  rw [familyEdge, familyEdge, ← vertexEquiv_mappingFiberMap _ (pre_app_constVertex k x)
    (pre_app_constVertex k y), ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    familyIso_hom_comp_pre, ← SSet.functionSpaceVertexEquiv_pre]
  rfl

/-- `familyEdge` is natural in the simplicial set of the arrows. -/
theorem familyEdge_comp_mappingFiberMap (H : C ⟶ D) {x y : C _⦋0⦌} {x' y' : D _⦋0⦌}
    (hx : H.app _ x = x') (hy : H.app _ y = y') (f : K ⟶ cylinderMappingFiber x y) :
    (familyEdge (f ≫ mappingFiberMap H hx hy)).edge =
      ((ihom K).map H).app _ (familyEdge f).edge := by
  have hx' := (ihom_map_app_constVertex (K := K) H x).trans (congrArg _ hx)
  have hy' := (ihom_map_app_constVertex (K := K) H y).trans (congrArg _ hy)
  rw [familyEdge, familyEdge, ← vertexEquiv_mappingFiberMap _ hx' hy',
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, familyIso_hom_comp_map H hx hy hx' hy',
    ← SSet.functionSpaceVertexEquiv_post]
  rfl

/-- The edge of a constant family is a constant diagram of edges. -/
theorem familyEdge_const {x y : C _⦋0⦌} (v : (cylinderMappingFiber x y) _⦋0⦌) :
    (familyEdge (SSet.const v : K ⟶ _)).edge =
      (constDiagram K C).app _ (cylinderMappingFiberVertexEquiv x y v).edge := by
  rw [familyEdge, ← vertexEquiv_mappingFiberMap _ (constDiagram_app K x) (constDiagram_app K y),
    ← constDiagram_comp_familyIso_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    constDiagram_app]
  rfl

private theorem areHomotopic_iff_nonempty_edge [D.KanComplex] (f g : K ⟶ D) :
    AreHomotopic f g ↔ Nonempty (SSet.Edge (SSet.functionSpaceVertexEquiv K D f)
      (SSet.functionSpaceVertexEquiv K D g)) := by
  have := homotopyCategory_isGroupoid_of_kanComplex (X := (ihom K).obj D)
  rw [areHomotopic_iff_nonempty_iso]
  refine ⟨fun ⟨e⟩ => ⟨(exists_edge_of_homotopyCategory_hom e.hom).choose⟩, fun ⟨e⟩ => ?_⟩
  have : IsIso (SSet.HomotopyCategory.homMk e) := IsGroupoid.all_isIso _
  exact ⟨asIso (SSet.HomotopyCategory.homMk e)⟩

/-- Two families of arrows give the same morphism in the homotopy category of diagrams exactly when
they are homotopic. -/
theorem homMk_familyEdge_eq_iff [C.Quasicategory] {x y : C _⦋0⦌}
    (f g : K ⟶ cylinderMappingFiber x y) :
    SSet.HomotopyCategory.homMk (familyEdge f) = SSet.HomotopyCategory.homMk (familyEdge g) ↔
      AreHomotopic f g := by
  have := cylinderMappingFiber_kanComplex x y
  have := quasicategory_ihom K C
  rw [homMk_eq_iff_nonempty_cylinderMappingFiberEdge, areHomotopic_iff_nonempty_edge, familyEdge,
    familyEdge, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ⟨e.map _⟩⟩
  have h (v) : (familyIso K x y).inv.app (op ⦋0⦌) ((familyIso K x y).hom.app _ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (familyIso K x y).hom_inv_id (op ⦋0⦌)) v
  have e' := e.map (familyIso K x y).inv
  rw [h, h] at e'
  exact ⟨e'⟩

end Family

end HigherAlgebra.Quasicategories
