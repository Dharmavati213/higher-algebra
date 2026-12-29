module

public import HigherAlgebra.SimplicialSet.VertexSubcomplex
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.OrdinaryNerveRightMapping
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import LeanFormalizations.Quasicategories.MappingSpacesKan

/-!
# Mapping spaces over a morphism of an ordinary category

Let `p : X ⟶ N(C)` be a map from a simplicial set to the nerve of an ordinary category. For objects
`x`, `y` of `X` and a morphism `f` of `C`, the simplices of the right mapping space from `x` to `y`
whose vertices all lie over `f` form the simplicial subset `mappingSpaceOver p x y f`. The mapping
spaces of `N(C)` are discrete. Hence `mappingSpaceOver p x y f` is a union of components, and it is
a Kan complex when `X` is a quasicategory.

An edge `e : y ⟶ z` over `g` gives a map `mappingSpaceOverPostcompose` from the part over `f` to the
part over `f ≫ g`. These maps are compatible with triangles up to homotopy, and the map is a
homotopy equivalence when `e` is an invertible edge over an identity.

Two maps into `mappingSpaceOver p x y f` are homotopic as soon as they are homotopic as maps into
the whole mapping space. This reduces the proofs to known facts on postcomposition.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.SimplicialSet Limits Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} (p : X ⟶ nerve C)

/-! ### Edges over a morphism -/

/-- The edge `e` of `X` lies over the morphism `f`. -/
def EdgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : C} (f : M ⟶ N) : Prop :=
  p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f

variable {p}

/-- A morphism of a category is determined by the corresponding edge of the nerve. -/
theorem mk₁_injective {M N : C} {f g : M ⟶ N}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g :=
  (Arrow.mk_inj _ _).1 (ComposableArrows.arrowEquiv.symm.injective h)

/-- An edge between objects over `M` and `N` lies over some morphism from `M` to `N`. -/
theorem exists_edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : C}
    (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M)
    (hy : p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N) : ∃ f : M ⟶ N, EdgeOver p e f := by
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective
    (Edge.mk (p.app _ e.edge) ((e.map p).src_eq.trans hx) ((e.map p).tgt_eq.trans hy))
  exact ⟨f, (congrArg Edge.edge hf).symm⟩

namespace EdgeOver

variable {x y z : X _⦋0⦌} {L M N : C}

/-- An edge lies over at most one morphism with given source and target. -/
theorem unique {e : Edge x y} {f g : M ⟶ N} (hf : EdgeOver p e f) (hg : EdgeOver p e g) :
    f = g :=
  mk₁_injective (hf.symm.trans hg)

/-- The source of an edge over `f` lies over the source of `f`. -/
theorem source {e : Edge x y} {f : M ⟶ N} (h : EdgeOver p e f) :
    p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M := by
  have h₁ := SSet.δ_naturality_apply p 1 e.edge
  rw [e.src_eq, show p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f from h] at h₁
  exact h₁.trans (ComposableArrows.ext₀ rfl)

/-- The target of an edge over `f` lies over the target of `f`. -/
theorem target {e : Edge x y} {f : M ⟶ N} (h : EdgeOver p e f) :
    p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N := by
  have h₁ := SSet.δ_naturality_apply p 0 e.edge
  rw [e.tgt_eq, show p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f from h] at h₁
  exact h₁.trans (ComposableArrows.ext₀ rfl)

/-- The degenerate edge at an object over `M` lies over the identity of `M`. -/
theorem id (hx : p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M) : EdgeOver p (Edge.id x) (𝟙 M) := by
  rw [EdgeOver, Edge.id_edge, SSet.σ_naturality_apply, hx]
  exact nerve.σ₀_mk₀_eq M

/-- The long edge of a triangle lies over the composite of the morphisms under the short edges. -/
theorem comp {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
    (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) {f : L ⟶ M} {g : M ⟶ N} (hf : EdgeOver p e₀₁ f)
    (hg : EdgeOver p e₁₂ g) : EdgeOver p e₀₂ (f ≫ g) := by
  obtain ⟨k, hk⟩ := exists_edgeOver (p := p) e₀₂ hf.source hg.target
  have h (i : Fin 3) := SSet.δ_naturality_apply p i τ.simplex
  have hτ : Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk k) :=
    Edge.CompStruct.mk (p.app (op ⦋2⦌) τ.simplex)
      ((h 2).symm.trans ((congrArg _ τ.d₂).trans hf))
      ((h 0).symm.trans ((congrArg _ τ.d₀).trans hg))
      ((h 1).symm.trans ((congrArg _ τ.d₁).trans hk))
  rwa [(nerve.nonempty_compStruct_iff f g k).1 ⟨hτ⟩]

/-- The inverse of an edge over an identity lies over the same identity. -/
theorem inv {k : Edge x y} (I : k.InvStruct) (h : EdgeOver p k (𝟙 M)) :
    EdgeOver p I.inv (𝟙 M) := by
  obtain ⟨u, hu⟩ := exists_edgeOver (p := p) I.inv h.target h.source
  have h₁ := (h.comp I.homInvId hu).unique (EdgeOver.id h.source)
  rw [Category.id_comp] at h₁
  rwa [h₁] at hu

end EdgeOver

/-! ### Mapping spaces of nerves -/

/-- In a right mapping space of a nerve, two simplicial operators with the same source and target
agree. -/
theorem rightMappingSpace_nerve_map_eq {a b : (nerve C) _⦋0⦌} {m n : SimplexCategoryᵒᵖ}
    (f g : m ⟶ n) (s : (rightMappingSpace a b).obj m) :
    (rightMappingSpace a b).map f s = (rightMappingSpace a b).map g s := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  let i := (HigherToposTheory.rightMappingSpaceIso (X := nerve C) (nerveEquiv.symm a)
    (nerveEquiv.symm b)).symm ≪≫ HigherToposTheory.ordinaryNerveRightMappingIso a b
  have h (k : m ⟶ n) : i.hom.app n ((rightMappingSpace _ _).map k s) = i.hom.app m s :=
    ConcreteCategory.congr_hom (i.hom.naturality k) s
  exact (ConcreteCategory.bijective_of_isIso (i.hom.app n)).1 ((h f).trans (h g).symm)

/-- In a right mapping space of a nerve, a simplex is determined by any one of its vertices. -/
theorem rightMappingSpace_nerve_map_injective {a b : (nerve C) _⦋0⦌} {n : SimplexCategory}
    (v : ⦋0⦌ ⟶ n) : Function.Injective ((rightMappingSpace a b).map v.op) := by
  intro s t h
  have key (s : (rightMappingSpace a b).obj (op n)) : (rightMappingSpace a b).map
      (SimplexCategory.const n ⦋0⦌ 0).op ((rightMappingSpace a b).map v.op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact (rightMappingSpace_nerve_map_eq _ (𝟙 _) s).trans (by simp)
  rw [← key s, h, key t]

/-- The edge corresponding to the image of a vertex of a right mapping space is the image of the
edge corresponding to the vertex. -/
theorem rightMappingSpaceVertexEquiv_map_edge {X Y : SSet.{u}} (p : X ⟶ Y) (x y : X _⦋0⦌)
    (s : (rightMappingSpace x y) _⦋0⦌) :
    (rightMappingSpaceVertexEquiv _ _ ((rightMappingSpaceMap p x y).app _ s)).edge =
      p.app _ (rightMappingSpaceVertexEquiv x y s).edge := by
  have h₁ := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val (p.app _ x)
    (p.app _ y) ((rightMappingSpaceMap p x y).app _ s)
  rw [← SSet.yonedaEquiv_symm_comp,
    LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv,
    LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val, Category.assoc] at h₁
  have h₂ := (cancel_epi
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom).1 h₁
  rw [SSet.yonedaEquiv_symm_comp] at h₂
  exact (SSet.yonedaEquiv.symm.injective h₂).symm

/-! ### The part of a mapping space over a morphism -/

variable (p) in
/-- The part of the right mapping space from `x` to `y` over the morphism `f`: the simplices whose
vertices are edges over `f`. -/
noncomputable abbrev mappingSpaceOver (x y : X _⦋0⦌) {M N : C} (f : M ⟶ N) :
    (rightMappingSpace x y).Subcomplex :=
  vertexSubcomplex fun s ↦ EdgeOver p (rightMappingSpaceVertexEquiv x y s) f

variable {x y z : X _⦋0⦌} {L M N : C}

/-- Two vertices of a mapping space that are joined by an edge lie over the same morphisms. -/
theorem edgeOver_iff_of_edge {f : M ⟶ N} {s t : (rightMappingSpace x y) _⦋0⦌} (e : Edge s t) :
    EdgeOver p (rightMappingSpaceVertexEquiv x y s) f ↔
      EdgeOver p (rightMappingSpaceVertexEquiv x y t) f := by
  have h : (rightMappingSpaceMap p x y).app _ s = (rightMappingSpaceMap p x y).app _ t :=
    (e.map (rightMappingSpaceMap p x y)).src_eq.symm.trans
      ((rightMappingSpace_nerve_map_eq _ _ _).trans (e.map (rightMappingSpaceMap p x y)).tgt_eq)
  rw [EdgeOver, EdgeOver, ← rightMappingSpaceVertexEquiv_map_edge,
    ← rightMappingSpaceVertexEquiv_map_edge, h]

variable [X.Quasicategory]

instance kanComplex_mappingSpaceOver (x y : X _⦋0⦌) (f : M ⟶ N) :
    (mappingSpaceOver p x y f : SSet.{u}).KanComplex :=
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  kanComplex_vertexSubcomplex fun _ _ ↦ edgeOver_iff_of_edge

/-! ### Postcomposition -/

/-- Postcomposition with the two short edges of a triangle is homotopic to postcomposition with the
long edge. -/
theorem nonempty_homotopy_postcompose_comp (x : X _⦋0⦌) {a b c : X _⦋0⦌} {e₀₁ : Edge a b}
    {e₁₂ : Edge b c} {e₀₂ : Edge a c} (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    Nonempty (SSet.Homotopy
      (rightMappingSpacePostcompose x e₀₁ ≫ rightMappingSpacePostcompose x e₁₂)
      (rightMappingSpacePostcompose x e₀₂)) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x c
  rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp]
  exact HigherToposTheory.rightMappingSpacePostcompose_comp_in_homotopyCategory x τ

/-- Postcomposition with an edge followed by postcomposition with a one-sided inverse is homotopic
to the identity. -/
theorem nonempty_homotopy_postcompose_inv (x : X _⦋0⦌) {a b : X _⦋0⦌} {k : Edge a b}
    {k' : Edge b a} (τ : Edge.CompStruct k k' (Edge.id a)) :
    Nonempty (SSet.Homotopy
      (rightMappingSpacePostcompose x k ≫ rightMappingSpacePostcompose x k') (𝟙 _)) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x a
  rw [← HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy, Functor.map_comp,
    CategoryTheory.Functor.map_id,
    HigherToposTheory.rightMappingSpacePostcompose_comp_in_homotopyCategory x τ]
  exact HigherToposTheory.rightMappingSpacePostcompose_id_in_homotopyCategory x a

/-- Postcomposition with an edge over `g` sends edges over `f` to edges over `f ≫ g`. -/
theorem EdgeOver.postcompose {f : L ⟶ M} {g : M ⟶ N} {e : Edge y z} (he : EdgeOver p e g)
    {s : (rightMappingSpace x y) _⦋0⦌} (hs : EdgeOver p (rightMappingSpaceVertexEquiv x y s) f) :
    EdgeOver p (rightMappingSpaceVertexEquiv x z ((rightMappingSpacePostcompose x e).app _ s))
      (f ≫ g) :=
  hs.comp (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose_triangle x e s) he

/-- Postcomposition with an edge over `g`, as a map from the part of the mapping space over `f` to
the part over `h`, where `h` is the composite of `f` and `g`. -/
noncomputable def mappingSpaceOverPostcompose (x : X _⦋0⦌) {f : L ⟶ M} {g : M ⟶ N} {h : L ⟶ N}
    (e : Edge y z) (he : EdgeOver p e g) (w : f ≫ g = h) :
    (mappingSpaceOver p x y f : SSet.{u}) ⟶ (mappingSpaceOver p x z h : SSet.{u}) :=
  Subcomplex.lift ((mappingSpaceOver p x y f).ι ≫ rightMappingSpacePostcompose x e)
    (range_le_vertexSubcomplex _ fun s ↦
      w ▸ he.postcompose (mem_vertexSubcomplex_zero.1 s.property))

/-- The map `mappingSpaceOverPostcompose` is the restriction of postcomposition. -/
@[reassoc (attr := simp)]
theorem mappingSpaceOverPostcompose_ι (x : X _⦋0⦌) {f : L ⟶ M} {g : M ⟶ N} {h : L ⟶ N}
    (e : Edge y z) (he : EdgeOver p e g) (w : f ≫ g = h) :
    mappingSpaceOverPostcompose x e he w ≫ (mappingSpaceOver p x z h).ι =
      (mappingSpaceOver p x y f).ι ≫ rightMappingSpacePostcompose x e :=
  Subcomplex.lift_ι _ _

/-- On the parts over given morphisms, postcomposition with the two short edges of a triangle is
homotopic to postcomposition with the long edge. -/
theorem nonempty_homotopy_mappingSpaceOverPostcompose_comp (x : X _⦋0⦌) {a b c : X _⦋0⦌}
    {e₀₁ : Edge a b} {e₁₂ : Edge b c} {e₀₂ : Edge a c} (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂)
    {K₀ K₁ K₂ K₃ : C} {f : K₀ ⟶ K₁} {g₀₁ : K₁ ⟶ K₂} {g₁₂ : K₂ ⟶ K₃} {g₀₂ : K₁ ⟶ K₃}
    {h : K₀ ⟶ K₂} {k : K₀ ⟶ K₃} (h₀₁ : EdgeOver p e₀₁ g₀₁) (h₁₂ : EdgeOver p e₁₂ g₁₂)
    (h₀₂ : EdgeOver p e₀₂ g₀₂) (w : f ≫ g₀₁ = h) (w' : h ≫ g₁₂ = k) (w'' : f ≫ g₀₂ = k) :
    Nonempty (SSet.Homotopy
      (mappingSpaceOverPostcompose x e₀₁ h₀₁ w ≫ mappingSpaceOverPostcompose x e₁₂ h₁₂ w')
      (mappingSpaceOverPostcompose x e₀₂ h₀₂ w'')) := by
  apply nonempty_homotopy_of_comp_ι
  rw [Category.assoc, mappingSpaceOverPostcompose_ι, mappingSpaceOverPostcompose_ι_assoc,
    mappingSpaceOverPostcompose_ι]
  exact LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp _
    (nonempty_homotopy_postcompose_comp x τ).some

private theorem nonempty_homotopy_mappingSpaceOverPostcompose_inv (x : X _⦋0⦌) {a b : X _⦋0⦌}
    {k : Edge a b} {k' : Edge b a} (τ : Edge.CompStruct k k' (Edge.id a)) {f : M ⟶ N}
    (hk : EdgeOver p k (𝟙 N)) (hk' : EdgeOver p k' (𝟙 N)) :
    Nonempty (SSet.Homotopy (mappingSpaceOverPostcompose x k hk (Category.comp_id f) ≫
      mappingSpaceOverPostcompose x k' hk' (Category.comp_id f)) (𝟙 _)) := by
  apply nonempty_homotopy_of_comp_ι
  rw [Category.assoc, mappingSpaceOverPostcompose_ι, mappingSpaceOverPostcompose_ι_assoc,
    Category.id_comp, ← Category.comp_id (mappingSpaceOver p x a f).ι]
  exact LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp _
    (nonempty_homotopy_postcompose_inv x τ).some

/-- Postcomposition with an invertible edge over an identity is a homotopy equivalence on each part
of the mapping space. -/
theorem hasSimplicialHomotopyInverse_mappingSpaceOverPostcompose (x : X _⦋0⦌) {a b : X _⦋0⦌}
    {k : Edge a b} (I : k.InvStruct) (f : M ⟶ N) (hk : EdgeOver p k (𝟙 N)) :
    HasSimplicialHomotopyInverse
      (mappingSpaceOverPostcompose x k hk (Category.comp_id f)) :=
  ⟨mappingSpaceOverPostcompose x I.inv (hk.inv I) (Category.comp_id f),
    nonempty_homotopy_mappingSpaceOverPostcompose_inv x I.homInvId hk (hk.inv I),
    nonempty_homotopy_mappingSpaceOverPostcompose_inv x I.invHomId (hk.inv I) hk⟩

end HigherAlgebra.Quasicategory
