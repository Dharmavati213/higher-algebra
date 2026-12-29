module

public import HigherAlgebra.SimplicialCategory.NerveCocartesian
import HigherAlgebra.SimplicialCategory.NerveMappingSpaces
import HigherAlgebra.SimplicialSet.FullSubcomplexEquivalence
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

/-!
# Mapping spaces of the nerve of a simplicial category that are products

Let `C` be a simplicial category whose mapping spaces are Kan complexes, and let `P` be a simplicial
functor from `C` to an ordinary category `E`. Let `m j` be vertices of the mapping spaces from `B`
to `D j`. The predicate `IsDegreewiseProduct P m` says that, in each degree, a simplex of the
mapping space from `A` to `B` over a morphism `f` is the same as a family of simplices of the
mapping spaces from `A` to `D j` over the composites of `f` with the morphisms under `m j`.

Then the parts of the mapping spaces of the nerve decompose in the same way along the edges given by
`m j` (`isMappingSpaceProduct_toNerve`). By assumption the part of the mapping space of `C` over `f`
is isomorphic to the product of the parts for the objects `D j`. The map `homToMappingSpace`
compares these parts with those of the nerve. It is a homotopy equivalence on each part, and it is
compatible with composition up to homotopy.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory Limits MonoidalCategory Opposite SSet
open HigherAlgebra.Quasicategory HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpacePostcompose
  rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace CoherentNerve

variable {C : SmallSimplicialCategory.{u}} {E : Type u} [SmallCategory E]
  (P : C ⟶ discreteSimplicialCategory (Cat.of E))

/-- In each degree, a simplex of the mapping space from `A` to `B` over `f` is the same as a family
of simplices of the mapping spaces from `A` to `D j` over the composites of `f` with the morphisms
under `m j`. -/
def IsDegreewiseProduct {B : C} {J : Type u} {D : J → C}
    (m : ∀ j, (B ⟶[SSet.{u}] D j) _⦋0⦌) : Prop :=
  ∀ (A : C) (n : SimplexCategoryᵒᵖ) (f : baseObj P A ⟶ baseObj P B)
    (g : ∀ j, (A ⟶[SSet.{u}] D j).obj n), (∀ j, baseMap P (g j) = f ≫ baseMap P (m j)) →
      ∃! s : (A ⟶[SSet.{u}] B).obj n,
        baseMap P s = f ∧ ∀ j, comp s (constSimplex (m j) n) = g j

/-! ### The part of a mapping space over a morphism -/

/-- The part of the mapping space from `A` to `B` over the morphism `f`. -/
private noncomputable abbrev homOver (A B : C) {M N : E} (f : M ⟶ N) :
    (A ⟶[SSet.{u}] B).Subcomplex :=
  fullSubcategory (A ⟶[SSet.{u}] B) fun s ↦
    ComposableArrows.mk₁ (baseMap P (SSet.HomotopyCategory.objEquiv s)) = ComposableArrows.mk₁ f

variable {P}

private theorem mem_homOver {A B : C} {M N : E} {f : M ⟶ N} {n : SimplexCategoryᵒᵖ}
    {s : (A ⟶[SSet.{u}] B).obj n} : s ∈ (homOver P A B f).obj n ↔
      ComposableArrows.mk₁ (baseMap P s) = ComposableArrows.mk₁ f := by
  have h (v : ⦋0⦌ ⟶ n.unop) := baseMap_map P v.op s
  constructor
  · intro hs
    exact (congrArg _ (h (SimplexCategory.const _ _ 0)).symm).trans
      (hs (SimplexCategory.const _ _ 0))
  · exact fun hs v ↦ (congrArg _ (h v)).trans hs

private theorem homOver_edge {A B : C} {M N : E} {f : M ⟶ N} {s t : (A ⟶[SSet.{u}] B) _⦋0⦌}
    (e : Edge s t) : ComposableArrows.mk₁ (baseMap P s) = ComposableArrows.mk₁ f ↔
      ComposableArrows.mk₁ (baseMap P t) = ComposableArrows.mk₁ f := by
  have hs := baseMap_map P (SimplexCategory.δ 1).op e.edge
  have ht := baseMap_map P (SimplexCategory.δ 0).op e.edge
  have hs' : (A ⟶[SSet.{u}] B).map (SimplexCategory.δ 1).op e.edge = s := e.src_eq
  have ht' : (A ⟶[SSet.{u}] B).map (SimplexCategory.δ 0).op e.edge = t := e.tgt_eq
  rw [hs'] at hs
  rw [ht'] at ht
  rw [hs, ht]

private theorem postcompose_app {A B D : C} (m : (B ⟶[SSet.{u}] D) _⦋0⦌) (n : SimplexCategoryᵒᵖ)
    (g : (A ⟶[SSet.{u}] B).obj n) :
    (enrichedHomPostcompose A ((B ⟶[SSet.{u}] D).unitHomEquiv.symm m)).app n g =
      comp g (constSimplex m n) :=
  (congrArg (fun k : (A ⟶[SSet.{u}] B) ⟶ (A ⟶[SSet.{u}] D) ↦ k.app n g)
    (enrichedHomPostcompose_formula A ((B ⟶[SSet.{u}] D).unitHomEquiv.symm m))).trans rfl

private theorem baseMap_comp {A B D : C} {n : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{u}] B).obj n)
    (g : (B ⟶[SSet.{u}] D).obj n) : baseMap P (comp f g) = baseMap P f ≫ baseMap P g :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_comp A B D) n)
    ((f, g) : ((A ⟶[SSet.{u}] B) ⊗ (B ⟶[SSet.{u}] D)).obj n)

private theorem mk₁_comp_congr {K L N N' : E} (f : K ⟶ L) {g : L ⟶ N}
    {g' : L ⟶ N'} (h : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g') :
    ComposableArrows.mk₁ (f ≫ g) = ComposableArrows.mk₁ (f ≫ g') := by
  obtain rfl : N = N' := congrArg (fun c : ComposableArrows E 1 ↦ c.obj 1) h
  rw [mk₁_injective h]

section

variable {A B D : C} (m : (B ⟶[SSet.{u}] D) _⦋0⦌) {R : E} {r : baseObj P B ⟶ R}
  (hm : ComposableArrows.mk₁ (baseMap P m) = ComposableArrows.mk₁ r)
  (f : baseObj P A ⟶ baseObj P B)

/-- Composition with `m`, as a map from the part over `f` to the part over `f ≫ r`. -/
private noncomputable def homOverPostcompose :
    (homOver P A B f : SSet.{u}) ⟶ (homOver P A D (f ≫ r) : SSet.{u}) :=
  Subcomplex.lift ((homOver P A B f).ι ≫
      enrichedHomPostcompose A ((B ⟶[SSet.{u}] D).unitHomEquiv.symm m)) (by
    rintro n _ ⟨s, rfl⟩
    refine mem_homOver.2 ?_
    have h := mk₁_injective (mem_homOver.1 s.property)
    refine (congrArg (fun k ↦ ComposableArrows.mk₁ (baseMap P k))
      (postcompose_app m n s.val)).trans ?_
    rw [baseMap_comp, h, baseMap_map]
    exact mk₁_comp_congr f hm)

private theorem homOverPostcompose_ι : homOverPostcompose m hm f ≫ (homOver P A D (f ≫ r)).ι =
    (homOver P A B f).ι ≫ enrichedHomPostcompose A ((B ⟶[SSet.{u}] D).unitHomEquiv.symm m) :=
  Subcomplex.lift_ι _ _

private theorem homOverPostcompose_app {n : SimplexCategoryᵒᵖ}
    (s : (homOver P A B f : SSet.{u}).obj n) :
    ((homOverPostcompose m hm f).app n s).val = comp s.val (constSimplex m n) :=
  postcompose_app m n s.val

end

/-- The assumption `IsDegreewiseProduct` gives an isomorphism on the parts over a morphism. -/
private theorem isIso_piLift_homOverPostcompose {A B : C} {J : Type u} {D : J → C}
    {m : ∀ j, (B ⟶[SSet.{u}] D j) _⦋0⦌} (h : IsDegreewiseProduct P m) {R : J → E}
    {r : ∀ j, baseObj P B ⟶ R j}
    (hm : ∀ j, ComposableArrows.mk₁ (baseMap P (m j)) = ComposableArrows.mk₁ (r j))
    (f : baseObj P A ⟶ baseObj P B) :
    IsIso (Pi.lift fun j ↦ homOverPostcompose (m j) (hm j) f) := by
  refine isIso_piLift _ fun n b ↦ ?_
  have hb (j) : baseMap P (b j).val = f ≫ baseMap P (m j) :=
    mk₁_injective ((mem_homOver.1 (b j).property).trans (mk₁_comp_congr f (hm j)).symm)
  obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := h A n f (fun j ↦ (b j).val) hb
  refine ⟨⟨s, mem_homOver.2 (congrArg _ hs)⟩, fun j ↦ Subtype.ext ?_, fun t ht ↦ Subtype.ext ?_⟩
  · exact (homOverPostcompose_app _ _ f _).trans (hs' j)
  · refine hu t.val ⟨mk₁_injective (mem_homOver.1 t.property), fun j ↦ ?_⟩
    exact (homOverPostcompose_app _ (hm j) f t).symm.trans (congrArg Subtype.val (ht j))

/-! ### Comparison with the nerve -/

variable (P) in
/-- The comparison of mapping spaces restricts to a homotopy equivalence between the parts over a
morphism. -/
private theorem exists_homOver_mappingSpaceOver (hC : ∀ A B : C, (A ⟶[SSet.{u}] B).KanComplex)
    [(simplicialNerveFunctor.obj C).Quasicategory] (x y : (simplicialNerveFunctor.obj C) _⦋0⦌)
    {M N : E} (f : M ⟶ N) :
    ∃ φ : (homOver P (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y) f : SSet.{u}) ⟶
        (mappingSpaceOver (toNerve P) x y f : SSet.{u}),
      φ ≫ (mappingSpaceOver (toNerve P) x y f).ι =
        (homOver P (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y) f).ι ≫
          homToMappingSpace x y ∧ HasSimplicialHomotopyInverse φ := by
  have := hC (coherentNerveVertexEquiv C x) (coherentNerveVertexEquiv C y)
  refine exists_fullSubcategory_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_homToMappingSpace x y) (fun _ _ ↦ edgeOver_iff_of_edge) fun s ↦ ?_
  obtain ⟨e, rfl⟩ := exists_coherentNerveEdgeEquiv_eq s
  refine (edgeOver_toNerve_iff P e f).symm.trans ?_
  exact iff_of_eq (congrArg (fun k ↦ EdgeOver (toNerve P) k f)
    (rightMappingSpaceVertexEquiv_homToMappingSpace e).symm)

/-- Let the mapping spaces of `C` be Kan complexes, and let `e j` be edges of the nerve from `y` to
`z j` over morphisms `r j`. If the vertices of the mapping spaces given by `e j` have the property
`IsDegreewiseProduct`, then the mapping spaces of the nerve into `y` decompose along the edges
`e j`. -/
theorem isMappingSpaceProduct_toNerve (hC : ∀ A B : C, (A ⟶[SSet.{u}] B).KanComplex)
    [(simplicialNerveFunctor.obj C).Quasicategory] {x y : (simplicialNerveFunctor.obj C) _⦋0⦌}
    {J : Type u} {z : J → (simplicialNerveFunctor.obj C) _⦋0⦌} {e : ∀ j, Edge y (z j)} {R : J → E}
    {r : ∀ j, baseObj P (coherentNerveVertexEquiv C y) ⟶ R j}
    (he : ∀ j, EdgeOver (toNerve P) (e j) (r j)) (h : IsDegreewiseProduct P fun j ↦ edgeMap (e j))
    (f : baseObj P (coherentNerveVertexEquiv C x) ⟶ baseObj P (coherentNerveVertexEquiv C y)) :
    IsMappingSpaceProduct (toNerve P) r f x y z e := by
  let A := coherentNerveVertexEquiv C x
  let B := coherentNerveVertexEquiv C y
  let D (j) := coherentNerveVertexEquiv C (z j)
  have hm (j) := (edgeOver_toNerve_iff P (e j) (r j)).1 (he j)
  have kan (A B : C) {M N : E} (f : M ⟶ N) : (homOver P A B f : SSet.{u}).KanComplex :=
    have := hC A B
    kanComplex_fullSubcategory fun _ _ ↦ homOver_edge
  have := kan A B f
  have : (∏ᶜ fun j ↦ (homOver P A (D j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ kan _ _ _
  have : (∏ᶜ fun j ↦ (mappingSpaceOver (toNerve P) x (z j) (f ≫ r j) : SSet.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pi _ fun _ ↦ inferInstance
  obtain ⟨a, ha, ha'⟩ := exists_homOver_mappingSpaceOver P hC x y f
  choose b hb hb' using fun j ↦ exists_homOver_mappingSpaceOver P hC x (z j) (f ≫ r j)
  have := isIso_piLift_homOverPostcompose h hm f
  rw [isMappingSpaceProduct_iff he]
  refine hasSimplicialHomotopyInverse_of_square ha'
    (hasSimplicialHomotopyInverse_of_isIso (Pi.lift fun j ↦ homOverPostcompose _ (hm j) f))
    (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap b hb')
    (nonempty_homotopy_pi fun j ↦ nonempty_homotopy_of_comp_ι ?_)
  have := hC A B
  have := hC A (D j)
  obtain ⟨H⟩ := nonempty_homotopy_homToMappingSpace_postcompose x (e j)
  have H' := LeanFormalizations.Quasicategories.KanHomotopyCategory.homotopy_precomp
    (homOver P A B f).ι H
  rw [coherentNerveEdgePoint_eq] at H'
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Limits.Pi.map_π_assoc,
    Limits.Pi.lift_comp_π_assoc, Limits.Pi.lift_comp_π_assoc, mappingSpaceOverPostcompose_ι,
    reassoc_of% ha, hb, ← Category.assoc (homOverPostcompose _ (hm j) f),
    homOverPostcompose_ι, Category.assoc]
  exact H'

end CoherentNerve

end HigherAlgebra
