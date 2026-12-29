module

public import HigherAlgebra.Operad.TensorChoices
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import HigherAlgebra.Monoidal.PointedFamilies
import HigherAlgebra.Quasicategory.CocartesianEdgeLifts
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.HomotopyCocartesianEdges
import HigherAlgebra.Quasicategory.MappingSpaceComponents
import HigherToposTheory.Chapter6.AdjunctionCounits

/-!
# The homotopy category of a symmetric monoidal ∞-category

Let `p : X ⟶ N(Fin∗)` be a coCartesian fibration that is an ∞-operad, that is, a symmetric monoidal
∞-category. Let `C` be its fiber over `⟨1⟩`. Choose a unit `e` and a tensor product
`T : C ⊗ C ⟶ C` as in `IsTensorChoice`. We prove that the homotopy category of `C` has a symmetric
monoidal structure with unit `e` and with the tensor product induced by `T`
(`exists_symmetricCategory_homotopyCategory`). The structure isomorphisms are described by equations
in the homotopy category of `X`.

For the proof we consider the homotopy category of `X` as a category over finite pointed sets. A
coCartesian edge gives a coCartesian morphism of this category, and the decomposition of mapping
spaces of an ∞-operad gives a decomposition of its sets of morphisms. So the category satisfies the
conditions of `PointedFamily.IsSymmetricMonoidal`, and
`PointedFamily.TensorData.exists_symmetricCategory` applies.
-/

open CategoryTheory HigherAlgebra.Quasicategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd fst)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

open FinitePointed (DisjointSupport toOne wedgeLift ρ)

variable {X : SSet.{u}} [X.Quasicategory] {p : X ⟶ FinitePointed.nerve.{u}}

/-! ### The homotopy category as a category over finite pointed sets -/

variable (p) in
/-- The objects of `X` over a finite pointed set. -/
def Objects (N : FinitePointed.{u}) : Type u :=
  {v : X _⦋0⦌ // p.app (op ⦋0⦌) v = ComposableArrows.mk₀ N}

/-- Morphisms between objects over finite pointed sets are morphisms of the homotopy category. -/
instance : Category.{u} (PointedFamily.Total (Objects p)) where
  Hom A B := HomotopyCategory.mk A.fiber.1 ⟶ HomotopyCategory.mk B.fiber.1
  id A := 𝟙 (HomotopyCategory.mk A.fiber.1)
  comp f g := f ≫ g
  id_comp f := Category.id_comp (obj := X.HomotopyCategory) f
  comp_id f := Category.comp_id (obj := X.HomotopyCategory) f
  assoc f g h := Category.assoc (obj := X.HomotopyCategory) f g h

/-- The class of an edge. -/
def cls {A B : PointedFamily.Total (Objects p)} (e : Edge A.fiber.1 B.fiber.1) : A ⟶ B := homMk e

/-- Every morphism is the class of an edge. -/
theorem exists_cls_eq {A B : PointedFamily.Total (Objects p)} (m : A ⟶ B) :
    ∃ e : Edge A.fiber.1 B.fiber.1, cls e = m :=
  exists_edge_of_homotopyCategory_hom m

/-- Every morphism is the class of an edge over some morphism of finite pointed sets. -/
theorem exists_edgeOver_cls {A B : PointedFamily.Total (Objects p)} (m : A ⟶ B) :
    ∃ (f : A.base ⟶ B.base) (e : Edge A.fiber.1 B.fiber.1), cls e = m ∧ EdgeOver p e f := by
  obtain ⟨e, he⟩ := exists_cls_eq m
  obtain ⟨f, hf⟩ := exists_edgeOver e A.fiber.2 B.fiber.2
  exact ⟨f, e, he, hf⟩

/-- Edges with the same class lie over the same morphism. -/
theorem edgeOver_unique {a b : X _⦋0⦌} {M N : FinitePointed.{u}} {e e' : Edge a b} {f f' : M ⟶ N}
    (h : homMk e = homMk e') (hf : EdgeOver p e f) (hf' : EdgeOver p e' f') : f = f' := by
  obtain ⟨τ⟩ : Nonempty (Edge.CompStruct e (Edge.id b) e') := by
    rw [nonempty_compStruct_iff, homMk_id, Category.comp_id, h]
  exact (Category.comp_id f).symm.trans ((hf.comp τ (.id hf.target)).unique hf')

/-- The morphism of finite pointed sets under a morphism of the homotopy category. -/
noncomputable def base {A B : PointedFamily.Total (Objects p)} (m : A ⟶ B) : A.base ⟶ B.base :=
  (exists_edgeOver_cls m).choose

/-- The morphism under the class of an edge over `f` is `f`. -/
theorem base_cls {A B : PointedFamily.Total (Objects p)} {e : Edge A.fiber.1 B.fiber.1}
    {f : A.base ⟶ B.base} (h : EdgeOver p e f) : base (cls e : A ⟶ B) = f := by
  obtain ⟨e', he', hf'⟩ := (exists_edgeOver_cls (cls e : A ⟶ B)).choose_spec
  exact edgeOver_unique he' hf' h

/-- An edge lies over the morphism under its class. -/
theorem edgeOver_base {A B : PointedFamily.Total (Objects p)} (e : Edge A.fiber.1 B.fiber.1) :
    EdgeOver p e (base (cls e : A ⟶ B)) := by
  obtain ⟨f, hf⟩ := exists_edgeOver e A.fiber.2 B.fiber.2
  rwa [base_cls hf]

noncomputable instance : PointedFamily.{u, u} (Objects p) where
  proj := base
  proj_id A := (congrArg base (homMk_id A.fiber.1).symm).trans (base_cls (.id A.fiber.2))
  proj_comp f g := by
    obtain ⟨a, rfl⟩ := exists_cls_eq f
    obtain ⟨b, rfl⟩ := exists_cls_eq g
    obtain ⟨c, ⟨τ⟩⟩ := exists_compStruct a b
    exact (congrArg base (homMk_comp_homMk τ)).trans
      (base_cls ((edgeOver_base a).comp τ (edgeOver_base b)))

/-- The projection of the class of an edge over `f` is `f`. -/
theorem proj_cls {A B : PointedFamily.Total (Objects p)} {e : Edge A.fiber.1 B.fiber.1}
    {f : A.base ⟶ B.base} (h : EdgeOver p e f) : PointedFamily.proj (cls e : A ⟶ B) = f :=
  base_cls h

/-- An edge lies over the projection of its class. -/
theorem edgeOver_proj {A B : PointedFamily.Total (Objects p)} (e : Edge A.fiber.1 B.fiber.1) :
    EdgeOver p e (PointedFamily.proj (cls e : A ⟶ B)) := edgeOver_base e

/-- The class of a coCartesian edge is a coCartesian morphism. -/
theorem isCocartesian_cls {A B : PointedFamily.Total (Objects p)} {e : Edge A.fiber.1 B.fiber.1}
    (h : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)) :
    PointedFamily.IsCocartesian (cls e : A ⟶ B) := by
  intro D g ψ hψ
  obtain ⟨w, rfl⟩ := exists_cls_eq ψ
  have hw : EdgeOver p w (PointedFamily.proj (cls e : A ⟶ B) ≫ g) := hψ ▸ edgeOver_proj w
  obtain ⟨v, hv, ⟨τ⟩⟩ := exists_edge_of_compStruct h w
    (e' := nerve.edgeMk (PointedFamily.proj (cls e : A ⟶ B))) (f := nerve.edgeMk g)
    (h' := nerve.edgeMk (PointedFamily.proj (cls e : A ⟶ B) ≫ g))
    (Edge.CompStruct.mk (ComposableArrows.mk₂ (PointedFamily.proj (cls e : A ⟶ B)) g)
      (nerve.δ₂_two _) (nerve.δ₂_zero _) (nerve.δ₁_mk₂_eq _ _)) (edgeOver_proj e) hw
  refine ⟨cls v, ⟨proj_cls hv, homMk_comp_homMk τ⟩, ?_⟩
  rintro χ ⟨h₁, h₂⟩
  obtain ⟨v', rfl⟩ := exists_cls_eq χ
  have h₃ : EdgeOver p v' g := h₁ ▸ edgeOver_proj (A := B) (B := D) v'
  exact homMk_eq_of_isCocartesianEdge h (h₃.trans hv.symm) (h₂.trans (homMk_comp_homMk τ).symm)

/-- The homotopy category of a symmetric monoidal ∞-category is a symmetric monoidal category over
finite pointed sets. -/
theorem isSymmetricMonoidal_objects (hp : IsCocartesianFibration p) (h : IsInfinityOperad p) :
    PointedFamily.IsSymmetricMonoidal (Objects p) := by
  have exists_lift (A : PointedFamily.Total (Objects p)) (N : FinitePointed.{u}) (f : A.base ⟶ N) :
      ∃ (y : Objects p N) (e : Edge A.fiber.1 y.1), IsCocartesianLift p e f := by
    obtain ⟨y, e, he, hc⟩ := exists_cocartesian_edge hp (nerve.edgeMk f) A.fiber.2
    exact ⟨⟨y, EdgeOver.target he⟩, e, he, hc⟩
  refine ⟨fun A N f ↦ ?_, fun N z ↦ ?_, fun N y ↦ ?_⟩
  · obtain ⟨y, e, he⟩ := exists_lift A N f
    exact ⟨y, cls (B := ⟨N, y⟩) e, proj_cls he.1, isCocartesian_cls he.2⟩
  · obtain ⟨y, e, hy, he⟩ := h.2.2 N (fun i ↦ (z i).1) fun i ↦ (z i).2
    exact ⟨⟨y, hy⟩, fun i ↦ cls (A := ⟨N, ⟨y, hy⟩⟩) (B := ⟨_, z i⟩) (e i),
      fun i ↦ ⟨proj_cls (he i).1, isCocartesian_cls (he i).2⟩⟩
  · choose z e he using fun i ↦ exists_lift ⟨N, y⟩ (FinitePointed.obj 1) (ρ N i)
    refine ⟨z, fun i ↦ cls (A := ⟨N, y⟩) (B := ⟨_, z i⟩) (e i),
      fun i ↦ ⟨proj_cls (he i).1, isCocartesian_cls (he i).2⟩, fun A f ↦ ?_⟩
    have hc := h.2.1 A.base N f A.fiber.1 y.1 A.fiber.2 y.2 (fun i ↦ (z i).1) e he
    refine ⟨fun g g' hg hg' h ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := exists_cls_eq g
      obtain ⟨g', rfl⟩ := exists_cls_eq g'
      exact hc.homMk_eq (hg ▸ edgeOver_proj g) (hg' ▸ edgeOver_proj g') h
    · choose w hw using fun i ↦ exists_cls_eq (k i)
      obtain ⟨a, ha, ha'⟩ := hc.exists_edge w fun i ↦ by
        rw [← hk, ← hw]; exact edgeOver_proj (w i)
      exact ⟨cls (B := ⟨N, y⟩) a, proj_cls ha,
        fun i ↦ (homMk_comp_homMk (ha' i).some).trans (hw i)⟩

/-! ### The fiber over `⟨1⟩` -/

/-- An object of the fiber over `⟨1⟩`, as an object over a finite pointed set. -/
noncomputable def ofFiber (c : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌) :
    PointedFamily.Total (Objects p) :=
  ⟨FinitePointed.obj 1, ⟨(nerveFiberι p _).app (op ⦋0⦌) c, nerveFiber_over c⟩⟩

variable (p) in
/-- The functor from the homotopy category of the fiber over `⟨1⟩`. -/
noncomputable def fiberFunctor : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory ⥤
    PointedFamily.Total (Objects p) where
  obj c := ofFiber (HomotopyCategory.objEquiv c)
  map m := (mapHomotopyCategory (nerveFiberι p _)).map m
  map_id c := (mapHomotopyCategory (nerveFiberι p _)).map_id c
  map_comp f g := (mapHomotopyCategory (nerveFiberι p _)).map_comp f g

/-- The morphisms from the fiber over `⟨1⟩` lie over active morphisms. -/
theorem active_fiberFunctor {x y : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory}
    (m : x ⟶ y) :
    (PointedFamily.proj ((fiberFunctor p).map m)).toFun ⁻¹' {none} = {none} := by
  obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom m
  exact FinitePointed.preimage_none_of_eq_id (proj_cls (A := ofFiber _) (B := ofFiber _)
    (edgeOver_map_nerveFiberι k))

instance : (fiberFunctor p).Faithful where
  map_injective {x y} m m' h := by
    obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom m
    obtain ⟨k', rfl⟩ := exists_edge_of_homotopyCategory_hom m'
    exact homMk_eq_of_nerveFiberι h

/-- Every morphism over an active morphism `⟨1⟩ ⟶ ⟨1⟩` comes from the fiber. -/
theorem exists_fiberFunctor_map_eq {x y : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory}
    (g : (fiberFunctor p).obj x ⟶ (fiberFunctor p).obj y)
    (hg : (PointedFamily.proj g).toFun ⁻¹' {none} = {none}) :
    ∃ m, (fiberFunctor p).map m = g := by
  obtain ⟨k, rfl⟩ := exists_cls_eq g
  have hk : EdgeOver p k (𝟙 (FinitePointed.obj 1)) := by
    have := edgeOver_proj (p := p) (A := (fiberFunctor p).obj x) (B := (fiberFunctor p).obj y) k
    rwa [(FinitePointed.eq_toOne hg).trans
      (FinitePointed.eq_toOne (FinitePointed.preimage_none_of_eq_id rfl)).symm] at this
  obtain ⟨l, hl⟩ := exists_nerveFiber_edge (a := HomotopyCategory.objEquiv x)
    (b := HomotopyCategory.objEquiv y) k hk
  exact ⟨homMk l, congrArg homMk (Edge.ext hl : l.map (nerveFiberι p _) = k)⟩

/-! ### The tensor product -/

omit [X.Quasicategory] in
/-- The edges of a family of coCartesian edges. -/
theorem exists_isCocartesianLift
    {A : SSet.{u}} {M N : FinitePointed.{u}} {f : M ⟶ N} {K : A ⊗ Δ[1] ⟶ X}
    (hK : IsCocartesianFamily p (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)) K) {g₀ g₁ : A ⟶ X}
    (h₀ : ι₀ ≫ K = g₀) (h₁ : ι₁ ≫ K = g₁) (c : A _⦋0⦌) :
    ∃ d : Edge (g₀.app (op ⦋0⦌) c) (g₁.app (op ⦋0⦌) c),
      SSet.yonedaEquiv.symm d.edge = lift (SSet.const c) (𝟙 _) ≫ K ∧ IsCocartesianLift p d f := by
  obtain ⟨d, hd⟩ := exists_edge_of_cylinder K h₀ h₁ c
  exact ⟨d, hd, edgeOver_of_cylinder hK.comp_eq hd, by rw [hd]; exact hK.isCocartesianEdge c⟩

open HigherToposTheory.SliceClassification (homEdge homEdge_naturality homEdge_yoneda) in
omit [X.Quasicategory] in
/-- The edges of a homotopy `K` from `g₀` to `g₁` form commutative squares in the homotopy
category. The edges `d` and `d'` are given by equations. -/
theorem homMk_map_comp_homMk_of_cylinder {A : SSet.{u}} (K : A ⊗ Δ[1] ⟶ X) {g₀ g₁ : A ⟶ X}
    (h₀ : ι₀ ≫ K = g₀) (h₁ : ι₁ ≫ K = g₁) {a a' : A _⦋0⦌} (h : Edge a a')
    {d : Edge (g₀.app (op ⦋0⦌) a) (g₁.app (op ⦋0⦌) a)}
    {d' : Edge (g₀.app (op ⦋0⦌) a') (g₁.app (op ⦋0⦌) a')}
    (hd : SSet.yonedaEquiv.symm d.edge = lift (SSet.const a) (𝟙 _) ≫ K)
    (hd' : SSet.yonedaEquiv.symm d'.edge = lift (SSet.const a') (𝟙 _) ≫ K) :
    homMk (h.map g₀) ≫ homMk d' = homMk d ≫ homMk (h.map g₁) := by
  let H : SSet.Homotopy g₀ g₁ :=
    { h := K
      h₀ := h₀
      h₁ := h₁
      rel := ((SSet.Subcomplex.isInitialBot (X := A)).isInitialObj
        (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  obtain rfl : d = homEdge H a :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hd.trans (homEdge_yoneda H a).symm))
  obtain rfl : d' = homEdge H a' :=
    Edge.ext (SSet.yonedaEquiv.symm.injective (hd'.trans (homEdge_yoneda H a').symm))
  exact homEdge_naturality H h

/-- The morphism `f` of the homotopy category is the class of the edge that the homotopy `G` gives
at the object `a`. -/
@[expose] public def IsComponent {A : SSet.{u}} (G : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌)
    {v w : X.HomotopyCategory} (f : v ⟶ w) : Prop :=
  ∃ d : Edge (HomotopyCategory.objEquiv v) (HomotopyCategory.objEquiv w),
    SSet.yonedaEquiv.symm d.edge = lift (SSet.const a) (𝟙 _) ≫ G ∧ homMk d = f

omit [X.Quasicategory] in
/-- A component does not change if the target is replaced by an equal object. -/
theorem IsComponent.of_heq {A : SSet.{u}} {G : A ⊗ Δ[1] ⟶ X} {a : A _⦋0⦌} {v : X.HomotopyCategory}
    {o o' : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory} (h : o' = o)
    {f : v ⟶ (mapHomotopyCategory (nerveFiberι p _)).obj o}
    {f' : v ⟶ (mapHomotopyCategory (nerveFiberι p _)).obj o'} (hf : f' ≍ f)
    (H : IsComponent G a f) : IsComponent G a f' := by
  subst h
  cases hf
  exact H

/-- Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category and `C` its fiber over `⟨1⟩`. Let `e`
be an object of `C` and `T : C ⊗ C ⟶ C` a functor that are computed by coCartesian edges as the
tensor product of no factors and of two factors. Then the homotopy category of `C` has a symmetric
monoidal structure with unit `e` whose tensor product is induced by `T`.

The structure isomorphisms are given by equations in the homotopy category of `X`. The object
`v x y` over `⟨2⟩` stands for the list of `x` and `y`, with the morphisms `k₁` and `k₂` to its
entries and the morphism `m` to the tensor product. The object `z` over `⟨0⟩` stands for the empty
list, with the morphism `n` to the unit. These morphisms are the classes of the given coCartesian
edges. -/
public theorem exists_symmetricCategory_homotopyCategory (hp : IsCocartesianFibration p)
    (h : IsInfinityOperad p) {e : (Δ[0] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1)}
    {T : nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1) ⟶
      nerveFiber p (FinitePointed.obj 1)}
    {x₀ : ULift.{u} (Fin 0) → ((Δ[0] : SSet.{u}) ⟶ nerveFiber p (FinitePointed.obj 1))}
    {K₀ : ULift.{u} (Fin 0) → ((Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X)} {H₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h₀ : IsTensorChoice p (FinitePointed.obj 0) x₀ K₀ H₀) (he : ι₁ ≫ H₀ = e ≫ nerveFiberι p _)
    {K : ULift.{u} (Fin 2) → ((nerveFiber p (FinitePointed.obj 1) ⊗
      nerveFiber p (FinitePointed.obj 1)) ⊗ Δ[1] ⟶ X)}
    {H : (nerveFiber p (FinitePointed.obj 1) ⊗ nerveFiber p (FinitePointed.obj 1)) ⊗ Δ[1] ⟶ X}
    (h₂ : IsTensorChoice p (FinitePointed.obj 2) (fun i ↦ ![fst _ _, snd _ _] i.down) K H)
    (hT : ι₁ ≫ H = T ≫ nerveFiberι p _) :
    ∃ (_ : MonoidalCategory (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory)
      (_ : SymmetricCategory (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory),
        𝟙_ _ = HomotopyCategory.mk (SSet.yonedaEquiv e) ∧
        tensor (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory =
          Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙ mapHomotopyCategory T ∧
        let ι : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory ⥤ X.HomotopyCategory :=
          mapHomotopyCategory (nerveFiberι p _)
        ∃ (z : X.HomotopyCategory) (n : z ⟶ ι.obj (𝟙_ _))
          (v : (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory →
            (nerveFiber p (FinitePointed.obj 1)).HomotopyCategory → X.HomotopyCategory)
          (k₁ : ∀ x y, v x y ⟶ ι.obj x) (k₂ : ∀ x y, v x y ⟶ ι.obj y)
          (m : ∀ x y, v x y ⟶ ι.obj (x ⊗ y)),
          IsComponent H₀ (SSet.yonedaEquiv (𝟙 _)) n ∧
          (∀ x y : (nerveFiber p (FinitePointed.obj 1)) _⦋0⦌,
            IsComponent (K ⟨0⟩) (x, y) (k₁ (.mk x) (.mk y)) ∧
            IsComponent (K ⟨1⟩) (x, y) (k₂ (.mk x) (.mk y)) ∧
            IsComponent H (x, y) (m (.mk x) (.mk y))) ∧
          (∀ x y (s : v x y ⟶ v y x), s ≫ k₁ y x = k₂ x y → s ≫ k₂ y x = k₁ x y →
            m x y ≫ ι.map (β_ x y).hom = s ≫ m y x) ∧
          (∀ x (t : ι.obj x ⟶ z) (s : ι.obj x ⟶ v (𝟙_ _) x), s ≫ k₁ _ x = t ≫ n →
            s ≫ k₂ _ x = 𝟙 _ → s ≫ m _ x ≫ ι.map (λ_ x).hom = 𝟙 _) ∧
          (∀ x (t : ι.obj x ⟶ z) (s : ι.obj x ⟶ v x (𝟙_ _)), s ≫ k₁ x _ = 𝟙 _ →
            s ≫ k₂ x _ = t ≫ n → s ≫ m x _ ≫ ι.map (ρ_ x).hom = 𝟙 _) ∧
          ∀ x y z w (a : w ⟶ v x y) (b : w ⟶ v (x ⊗ y) z) (c : w ⟶ v y z) (d : w ⟶ v x (y ⊗ z)),
            b ≫ k₁ _ z = a ≫ m x y → d ≫ k₂ x _ = c ≫ m y z → d ≫ k₁ x _ = a ≫ k₁ x y →
            c ≫ k₁ y z = a ≫ k₂ x y → c ≫ k₂ y z = b ≫ k₂ _ z →
              b ≫ m _ z ≫ ι.map (α_ x y z).hom = d ≫ m x _ := by
  let C := nerveFiber p (FinitePointed.obj 1)
  have h₁' : ι₁ ≫ K ⟨0⟩ = fst C C ≫ nerveFiberι p _ := h₂.ι₁_comp ⟨0⟩
  have h₂' : ι₁ ≫ K ⟨1⟩ = snd C C ≫ nerveFiberι p _ := h₂.ι₁_comp ⟨1⟩
  choose d₁ e₁ c₁ using exists_isCocartesianLift (h₂.isCocartesianFamily_ρ ⟨0⟩) (h₂.ι₀_comp ⟨0⟩) h₁'
  choose d₂ e₂ c₂ using exists_isCocartesianLift (h₂.isCocartesianFamily_ρ ⟨1⟩) (h₂.ι₀_comp ⟨1⟩) h₂'
  choose d e₀ c using exists_isCocartesianLift h₂.isCocartesianFamily rfl hT
  let v (x y : C.HomotopyCategory) : (C ⊗ C) _⦋0⦌ :=
    (HomotopyCategory.objEquiv x, HomotopyCategory.objEquiv y)
  let E (x y : C.HomotopyCategory) : PointedFamily.Total (Objects p) :=
    ⟨FinitePointed.obj 2, ⟨(ι₀ ≫ H).app (op ⦋0⦌) (v x y), (c (v x y)).1.source⟩⟩
  obtain ⟨n, en, cn⟩ := exists_isCocartesianLift h₀.isCocartesianFamily rfl he
    (SSet.yonedaEquiv (𝟙 _))
  have hen : e.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)) = SSet.yonedaEquiv e := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  let z : PointedFamily.Total (Objects p) := ⟨FinitePointed.obj 0, ⟨_, cn.1.source⟩⟩
  obtain ⟨n', hn', hn''⟩ :
      ∃ n : z ⟶ (fiberFunctor p).obj (HomotopyCategory.mk (SSet.yonedaEquiv e)),
        PointedFamily.IsCocartesian n ∧ IsComponent H₀ (SSet.yonedaEquiv (𝟙 _)) (X := X)
          (v := HomotopyCategory.mk z.fiber.1) (w := (mapHomotopyCategory (nerveFiberι p _)).obj
            (HomotopyCategory.mk (SSet.yonedaEquiv e))) n := by
    rw [← hen]
    exact ⟨cls (A := z) (B := ofFiber _) n, isCocartesian_cls cn.2, n, en, rfl⟩
  have q₁ (x y) : PointedFamily.proj (cls (A := E x y) (B := ofFiber _) (d₁ (v x y))) =
      ρ (FinitePointed.obj 2) ⟨0⟩ := proj_cls (c₁ (v x y)).1
  have q₂ (x y) : PointedFamily.proj (cls (A := E x y) (B := ofFiber _) (d₂ (v x y))) =
      ρ (FinitePointed.obj 2) ⟨1⟩ := proj_cls (c₂ (v x y)).1
  have q (x y) : PointedFamily.proj (cls (A := E x y) (B := ofFiber _) (d (v x y))) =
      toOne (FinitePointed.obj 2) := proj_cls (c (v x y)).1
  let t : PointedFamily.TensorData (fiberFunctor p)
      (Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙ mapHomotopyCategory T)
      (HomotopyCategory.mk (SSet.yonedaEquiv e)) :=
    { obj := E
      fst := fun x y ↦ cls (A := E x y) (B := ofFiber _) (d₁ (v x y))
      snd := fun x y ↦ cls (A := E x y) (B := ofFiber _) (d₂ (v x y))
      mul := fun x y ↦ cls (A := E x y) (B := ofFiber _) (d (v x y))
      isCocartesian_fst := fun x y ↦ isCocartesian_cls (c₁ _).2
      isCocartesian_snd := fun x y ↦ isCocartesian_cls (c₂ _).2
      isCocartesian_mul := fun x y ↦ isCocartesian_cls (c _).2
      active_mul := fun x y ↦ by
        exact (congrArg (fun f : FinitePointed.obj 2 ⟶ FinitePointed.obj 1 ↦
          f.toFun ⁻¹' {none} = {none}) (q x y)).mpr (FinitePointed.toOne_preimage_none _)
      disjointSupport := fun x y ↦ by
        exact (congrArg₂ DisjointSupport (q₁ x y) (q₂ x y)).mpr FinitePointed.disjointSupport_ρ
      isIso_wedgeLift := fun x y ↦ by
        exact (congrArg₂ (fun f g ↦ IsIso (wedgeLift f g)) (q₁ x y) (q₂ x y)).mpr
          FinitePointed.isIso_wedgeLift_ρ
      natural := fun {x y x' y'} f g ↦ by
        obtain ⟨κ, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        obtain ⟨μ, rfl⟩ := exists_edge_of_homotopyCategory_hom g
        let l : Edge (X := C ⊗ C) (v x y) (v x' y') := κ.tensor μ
        refine ⟨cls (A := E x y) (B := E x' y') (l.map (ι₀ ≫ H)), ?_, ?_, ?_⟩
        · exact homMk_map_comp_homMk_of_cylinder (K ⟨0⟩) (h₂.ι₀_comp ⟨0⟩) h₁' l (e₁ _) (e₁ _)
        · exact homMk_map_comp_homMk_of_cylinder (K ⟨1⟩) (h₂.ι₀_comp ⟨1⟩) h₂' l (e₂ _) (e₂ _)
        · refine Eq.trans (homMk_map_comp_homMk_of_cylinder H rfl hT l (e₀ _) (e₀ _)) ?_
          refine congrArg (homMk (d (v x y)) ≫ ·) ?_
          exact (congrArg (fun m ↦ (mapHomotopyCategory (nerveFiberι p _)).map
            ((mapHomotopyCategory T).map m))
              (Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_homMk
                κ.toTruncated μ.toTruncated)).symm
      empty := z.fiber
      one := n'
      isCocartesian_one := hn' }
  obtain ⟨mo, sy, hu, hT', n₁, m₁, hn₁, hm₁, l₁, l₂, l₃, l₄⟩ :=
    PointedFamily.TensorData.exists_symmetricCategory (isSymmetricMonoidal_objects hp h)
      (fun _ ↦ rfl) active_fiberFunctor exists_fiberFunctor_map_eq t
  refine ⟨mo, sy, hu, hT', HomotopyCategory.mk z.fiber.1, n₁,
    fun x y ↦ HomotopyCategory.mk ((ι₀ ≫ H).app (op ⦋0⦌) (v x y)), fun x y ↦ homMk (d₁ (v x y)),
    fun x y ↦ homMk (d₂ (v x y)), m₁, .of_heq hu hn₁ hn'', fun x y ↦ ⟨⟨_, e₁ _, rfl⟩,
      ⟨_, e₂ _, rfl⟩, .of_heq ?_ (hm₁ _ _) ⟨_, e₀ (x, y), rfl⟩⟩, l₁, l₂, l₃,
    fun x y z' w a b c' d' h₁ h₂ h₃ h₄ h₅ ↦ ?_⟩
  · exact congrArg (fun G : C.HomotopyCategory × C.HomotopyCategory ⥤ C.HomotopyCategory ↦
      G.obj (HomotopyCategory.mk x, HomotopyCategory.mk y)) hT'
  · obtain ⟨N, hN⟩ : ∃ N : FinitePointed.{u},
        p.app (op ⦋0⦌) (HomotopyCategory.objEquiv w) = ComposableArrows.mk₀ N :=
      ⟨(p.app (op ⦋0⦌) (HomotopyCategory.objEquiv w)).obj 0, ComposableArrows.ext₀ rfl⟩
    exact l₄ x y z' ⟨N, ⟨HomotopyCategory.objEquiv w, hN⟩⟩ a b c' d' h₁ h₂ h₃ h₄ h₅

end HigherAlgebra.Operad
