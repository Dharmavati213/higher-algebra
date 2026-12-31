module

public import HigherAlgebra.AdjointableDiagrams.CylinderMappingSpaces
public import HigherAlgebra.AdjointableDiagrams.SimplicialRightAdjoints
import HigherAlgebra.AdjointableDiagrams.StrictArrowsComparison
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# The Cartesian cylinder as a right adjoint

The simplicial functor `cylinderFunctor` sends an arrow of ∞-categories to its Cartesian cylinder,
as an object over the interval. It is right adjoint to the functor that sends an ∞-category over the
interval to the inclusion of its fiber over `1`.
-/

public section

open CategoryTheory HigherAlgebra.MarkedOver HigherAlgebra.SimplicialCategory Limits
open MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open HigherToposTheory (SmallQuasicategory catInfinity catInfinitySimplicial
  IsQuasicategoryLeftAdjoint simplicialNerveFunctor)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherAlgebra.AdjointableDiagrams

noncomputable section

private abbrev L : SSet.{u} ⥤ SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}

private instance : PreservesLimitsOfShape WalkingCospan L.{u} := by
  unfold L SSet.uliftFunctor; infer_instance

private theorem functorHom_injective {C D : SmallQuasicategory.{u}} {f g : C.1 ⟶ D.1}
    (h : functorHom f = functorHom g) : f = g :=
  (catInfinity.homPointEquiv C D).injective ((eHomEquiv_functorHom f).symm.trans
    ((congrArg (eHomEquiv SSet.{u + 1}) h).trans (eHomEquiv_functorHom g)))

namespace FibrantArrow

/-- The source of a categorical fibration between small ∞-categories is an ∞-category. -/
instance (G : FibrantArrow catInfinitySimplicial.{u}) :
    (show SmallQuasicategory.{u} from G.src).1.Quasicategory :=
  (show SmallQuasicategory.{u} from G.src).2

/-- The target of a categorical fibration between small ∞-categories is an ∞-category. -/
instance (G : FibrantArrow catInfinitySimplicial.{u}) :
    (show SmallQuasicategory.{u} from G.tgt).1.Quasicategory :=
  (show SmallQuasicategory.{u} from G.tgt).2

/-- The functor of ∞-categories that belongs to an arrow. -/
def toFunctor (G : FibrantArrow catInfinitySimplicial.{u}) :
    (show SmallQuasicategory.{u} from G.src).1 ⟶ (show SmallQuasicategory.{u} from G.tgt).1 :=
  (functorHom_surjective (C := G.src) (D := G.tgt) G.hom).choose

/-- The morphism of the functor `G.toFunctor` is `G.hom`. -/
theorem functorHom_toFunctor (G : FibrantArrow catInfinitySimplicial.{u}) :
    functorHom (C := G.src) (D := G.tgt) G.toFunctor = G.hom :=
  (functorHom_surjective (C := G.src) (D := G.tgt) G.hom).choose_spec

/-- The functor `G.toFunctor` is the only functor whose morphism is `G.hom`. -/
theorem toFunctor_eq {G : FibrantArrow catInfinitySimplicial.{u}}
    {g : (show SmallQuasicategory.{u} from G.src).1 ⟶ (show SmallQuasicategory.{u} from G.tgt).1}
    (h : functorHom (C := G.src) (D := G.tgt) g = G.hom) : G.toFunctor = g :=
  functorHom_injective (C := G.src) (D := G.tgt) (G.functorHom_toFunctor.trans h.symm)

end FibrantArrow

namespace MarkedFibration

/-- The Cartesian cylinder of an arrow of ∞-categories. -/
abbrev cylinderObj (G : FibrantArrow catInfinitySimplicial.{u}) :
    MarkedFibration degenerateEdges.{u} :=
  CartesianCylinder.markedCylinder G.toFunctor

/-- The fiber over `1` of an ∞-category over the interval. -/
abbrev fiberOne (K : MarkedFibration degenerateEdges.{u}) : SmallQuasicategory.{u} :=
  (fiber _ const_mem_degenerateEdges (stdSimplex.obj₀Equiv.symm 1)).obj K

/-- The total space of an ∞-category over the interval. -/
abbrev totalObj (K : MarkedFibration degenerateEdges.{u}) : SmallQuasicategory.{u} :=
  (total _ const_mem_degenerateEdges).obj K

/-- The inclusion of the fiber over `1`. -/
abbrev fiberOneι (K : MarkedFibration degenerateEdges.{u}) : (fiberOne K).1 ⟶ (totalObj K).1 :=
  fiberι _ K.1

/-- The square from the inclusion of the fiber of the cylinder to the arrow. -/
def cylinderCounitHom (G : FibrantArrow catInfinitySimplicial.{u}) :
    @Quiver.Hom (ForgetEnrichment SSet.{u + 1} (FibrantArrow.category catInfinitySimplicial.{u})) _
      (fiberInclusion.obj (cylinderObj G)) G :=
  FibrantArrow.homMk
    (functorHom (C := fiberOne (cylinderObj G)) (D := G.src)
      (CartesianCylinder.toLabel G.toFunctor))
    (functorHom (C := totalObj (cylinderObj G)) (D := G.tgt) (CartesianCylinder.toBase G.toFunctor))
    (by
      refine (congrArg (_ ≫ ·) G.functorHom_toFunctor.symm).trans ?_
      refine (functorHom_comp (C := fiberOne (cylinderObj G)) (D := G.src) (E := G.tgt)
        _ _).symm.trans
        (Eq.trans ?_ (functorHom_comp (C := fiberOne (cylinderObj G))
          (D := totalObj (cylinderObj G)) (E := G.tgt) _ _))
      exact congrArg (functorHom (C := fiberOne (cylinderObj G)) (D := G.tgt))
        (CartesianCylinder.toLabel_comp G.toFunctor))

/-- The square from the inclusion of the fiber of the cylinder to the arrow, as a point of the
mapping space. -/
def cylinderCounit (G : FibrantArrow.category catInfinitySimplicial.{u}) :
    𝟙_ SSet.{u + 1} ⟶ (fiberInclusion.obj (cylinderObj G) ⟶[SSet.{u + 1}] G) :=
  eHomEquiv SSet.{u + 1} (cylinderCounitHom G)

/-- The component of the counit on the sources. -/
theorem cylinderCounit_src (G : FibrantArrow catInfinitySimplicial.{u}) :
    cylinderCounit G ≫ (FibrantArrow.srcFunctor catInfinitySimplicial.{u}).map
        (fiberInclusion.obj (cylinderObj G)) G =
      catInfinity.homPointEquiv (fiberOne (cylinderObj G)) G.src
        (CartesianCylinder.toLabel G.toFunctor) :=
  have h : cylinderCounit G ≫ (FibrantArrow.srcFunctor _).map _ _ = eHomEquiv SSet.{u + 1}
      (functorHom (C := fiberOne (cylinderObj G)) (D := G.src)
        (CartesianCylinder.toLabel G.toFunctor)) :=
    (congrArg (· ≫ _) (FibrantArrow.eHomEquiv_homMk _ _ _)).trans (pullback.lift_fst _ _ _)
  h.trans (eHomEquiv_functorHom _)

/-- The component of the counit on the targets. -/
theorem cylinderCounit_tgt (G : FibrantArrow catInfinitySimplicial.{u}) :
    cylinderCounit G ≫ (FibrantArrow.tgtFunctor catInfinitySimplicial.{u}).map
        (fiberInclusion.obj (cylinderObj G)) G =
      catInfinity.homPointEquiv (totalObj (cylinderObj G)) G.tgt
        (CartesianCylinder.toBase G.toFunctor) :=
  have h : cylinderCounit G ≫ (FibrantArrow.tgtFunctor _).map _ _ = eHomEquiv SSet.{u + 1}
      (functorHom (C := totalObj (cylinderObj G)) (D := G.tgt)
        (CartesianCylinder.toBase G.toFunctor)) :=
    (congrArg (· ≫ _) (FibrantArrow.eHomEquiv_homMk _ _ _)).trans (pullback.lift_snd _ _ _)
  h.trans (eHomEquiv_functorHom _)

private theorem isPullback_lift {A₁ A C D : SmallQuasicategory.{u}} {g : C.1 ⟶ D.1} {i : A₁.1 ⟶ A.1}
    {k : quasicategoryObj C ⟶ quasicategoryObj D} (hk : functorHom g = k)
    {P : SSet.{u}} {a : P ⟶ (equivalenceCore ((ihom A₁.1).obj C.1) : SSet.{u})}
    {b : P ⟶ (equivalenceCore ((ihom A.1).obj D.1) : SSet.{u})}
    (h : IsPullback a b (equivalenceCoreMap ((ihom A₁.1).map g))
      (equivalenceCoreMap ((pre i).app D.1))) :
    IsPullback (L.map a ≫ (catInfinity.homIsoULiftEquivalenceCore A₁ C).inv)
      (L.map b ≫ (catInfinity.homIsoULiftEquivalenceCore A D).inv)
      (eHomWhiskerLeft SSet.{u + 1} (quasicategoryObj A₁) k)
      (eHomWhiskerRight SSet.{u + 1} (functorHom i) (quasicategoryObj D)) := by
  subst hk
  refine (h.map L).of_iso (Iso.refl _) (catInfinity.homIsoULiftEquivalenceCore A₁ C).symm
    (catInfinity.homIsoULiftEquivalenceCore A D).symm
    (catInfinity.homIsoULiftEquivalenceCore A₁ D).symm (Category.id_comp _).symm
    (Category.id_comp _).symm ?_ ?_
  · exact (Iso.eq_inv_comp _).2 (eHomWhiskerLeft_functorHom_eq A₁ g).symm
  · exact (Iso.eq_inv_comp _).2 (eHomWhiskerRight_functorHom_eq i D).symm

private theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (hY : Y.KanComplex) :
    X.KanComplex :=
  isFibrant_of_fibration e.hom

private theorem lift_postcomp {A C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) {M : SSet.{u}}
    {N : SSet.{u + 1}} {m : L.obj M ⟶ N}
    {s : N ⟶ ((A : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] C)}
    (κ : M ⟶ (equivalenceCore ((ihom A.1).obj C.1) : SSet.{u}))
    (h : m ≫ s = L.map κ ≫ (catInfinity.homIsoULiftEquivalenceCore A C).inv)
    {p : 𝟙_ SSet.{u + 1} ⟶ ((C : catInfinitySimplicial.{u}) ⟶[SSet.{u + 1}] D)}
    (hp : p = catInfinity.homPointEquiv C D f) :
    m ≫ s ≫ UniversalCounit.postcomp p A =
      L.map (κ ≫ equivalenceCoreMap ((ihom A.1).map f)) ≫
        (catInfinity.homIsoULiftEquivalenceCore A D).inv := by
  rw [← Category.assoc, h, hp]
  refine (congrArg (_ ≫ ·) (eHomWhiskerLeft_functorHom_eq A f)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).trans ?_)
  rw [Functor.map_comp, Category.assoc]
  rfl

private theorem comparison_homSrc (K' : MarkedFibration degenerateEdges.{u})
    (G' : FibrantArrow catInfinitySimplicial.{u})
    (κ₁ : (K'.1 ⟶[SSet.{u}] (cylinderObj G').1) ⟶
      (equivalenceCore ((ihom (fiberOne K').1).obj (fiberOne (cylinderObj G')).1) : SSet.{u}))
    (e : (fiber _ const_mem_degenerateEdges (stdSimplex.obj₀Equiv.symm 1)).map K' (cylinderObj G') =
      L.map κ₁ ≫
      (catInfinity.homIsoULiftEquivalenceCore (fiberOne K') (fiberOne (cylinderObj G'))).inv) :
    UniversalCounit.comparison fiberInclusion cylinderObj cylinderCounit K' G' ≫
        FibrantArrow.homSrc (fiberInclusion.obj K') G' =
      L.map (κ₁ ≫ equivalenceCoreMap
        ((ihom (fiberOne K').1).map (CartesianCylinder.toLabel G'.toFunctor))) ≫
        (catInfinity.homIsoULiftEquivalenceCore (fiberOne K') G'.src).inv := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (UniversalCounit.postcomp_map
    (FibrantArrow.srcFunctor _) (cylinderCounit G') (fiberInclusion.obj K'))).trans ?_)
  have h₃ : fiberInclusion.map K' (cylinderObj G') ≫ (FibrantArrow.srcFunctor _).map _ _ =
      L.map κ₁ ≫
        (catInfinity.homIsoULiftEquivalenceCore (fiberOne K') (fiberOne (cylinderObj G'))).inv :=
    (pullback.lift_fst _ _ _).trans e
  exact lift_postcomp (A := fiberOne K') (C := fiberOne (cylinderObj G')) (D := G'.src)
    (CartesianCylinder.toLabel G'.toFunctor) κ₁ h₃ (cylinderCounit_src G')

private theorem comparison_homTgt (K' : MarkedFibration degenerateEdges.{u})
    (G' : FibrantArrow catInfinitySimplicial.{u})
    (κ₀ : (K'.1 ⟶[SSet.{u}] (cylinderObj G').1) ⟶
      (equivalenceCore ((ihom (totalObj K').1).obj (totalObj (cylinderObj G')).1) : SSet.{u}))
    (e : (total _ const_mem_degenerateEdges).map K' (cylinderObj G') = L.map κ₀ ≫
      (catInfinity.homIsoULiftEquivalenceCore (totalObj K') (totalObj (cylinderObj G'))).inv) :
    UniversalCounit.comparison fiberInclusion cylinderObj cylinderCounit K' G' ≫
        FibrantArrow.homTgt (fiberInclusion.obj K') G' =
      L.map (κ₀ ≫ equivalenceCoreMap
        ((ihom (totalObj K').1).map (CartesianCylinder.toBase G'.toFunctor))) ≫
        (catInfinity.homIsoULiftEquivalenceCore (totalObj K') G'.tgt).inv := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (UniversalCounit.postcomp_map
    (FibrantArrow.tgtFunctor _) (cylinderCounit G') (fiberInclusion.obj K'))).trans ?_)
  have h₃ : fiberInclusion.map K' (cylinderObj G') ≫ (FibrantArrow.tgtFunctor _).map _ _ =
      L.map κ₀ ≫ (catInfinity.homIsoULiftEquivalenceCore (totalObj K')
        (totalObj (cylinderObj G'))).inv :=
    (pullback.lift_snd _ _ _).trans e
  exact lift_postcomp (A := totalObj K') (C := totalObj (cylinderObj G')) (D := G'.tgt)
    (CartesianCylinder.toBase G'.toFunctor) κ₀ h₃ (cylinderCounit_tgt G')

/-- Maps to the Cartesian cylinder of an arrow are the same as squares to the arrow. -/
theorem isIso_comparison (K : simplicialCategory degenerateEdges.{u})
    (G : FibrantArrow.category catInfinitySimplicial.{u}) :
    IsIso (UniversalCounit.comparison fiberInclusion cylinderObj cylinderCounit K G) := by
  let K' : MarkedFibration degenerateEdges.{u} := K
  let G' : FibrantArrow catInfinitySimplicial.{u} := G
  let C : SmallQuasicategory.{u} := G'.src
  let D : SmallQuasicategory.{u} := G'.tgt
  have := C.2
  have := D.2
  let g : C.1 ⟶ D.1 := G'.toFunctor
  have hg : functorHom g = G'.hom := G'.functorHom_toFunctor
  have hP : (pullback (equivalenceCoreMap ((ihom (fiberOne K').1).map g))
      (equivalenceCoreMap ((pre (fiberOneι K')).app D.1))).KanComplex :=
    (kanComplex_ulift_iff.{u, u + 1} _).1 (kanComplex_of_iso
      (isPullback_lift (A₁ := fiberOne K') (A := totalObj K') hg
        (IsPullback.of_hasPullback _ _)).isoPullback
      (FibrantArrow.kanComplex_hom catInfinity.kanComplex_hom (fiberInclusion.obj K') G'))
  obtain ⟨κ₁, h₁, e₁⟩ := (fiber _ const_mem_degenerateEdges
    (stdSimplex.obj₀Equiv.symm 1)).exists_map_eq K' (cylinderObj G')
  obtain ⟨κ₀, h₀, e₀⟩ := (total _ const_mem_degenerateEdges).exists_map_eq K' (cylinderObj G')
  have h₀' : κ₀ ≫ (equivalenceCore _).ι = homInclusion K'.1 (cylinderObj G').1 := by
    refine Eq.trans ?_ (h₀.trans ?_)
    · exact ((congrArg (_ ≫ _ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
        (congrArg (_ ≫ ·) (Category.comp_id _))).symm
    · exact (congrArg (_ ≫ ·) (pre_id_app _ _)).trans (Category.comp_id _)
  have sq := isPullback_lift (A₁ := fiberOne K') (A := totalObj K') hg
    (isPullback_mappingSpace_cylinder (g := g) K' hP κ₀ h₀' κ₁ h₁)
  let c := UniversalCounit.comparison fiberInclusion cylinderObj cylinderCounit K G
  have hc₁ := comparison_homSrc K' G' κ₁ e₁
  have hc₀ := comparison_homTgt K' G' κ₀ e₀
  have hc : c = sq.isoPullback.hom :=
    pullback.hom_ext (hc₁.trans sq.isoPullback_hom_fst.symm) (hc₀.trans sq.isoPullback_hom_snd.symm)
  have h : IsIso sq.isoPullback.hom := Iso.isIso_hom _
  exact (congrArg (fun t ↦ IsIso t) hc).mpr h

/-- The simplicial functor that sends an arrow to its Cartesian cylinder. -/
@[expose]
def cylinderFunctor : FibrantArrow.category catInfinitySimplicial.{u} ⟶
    simplicialCategory degenerateEdges.{u} :=
  have := isIso_comparison.{u}
  UniversalCounit.rightAdjoint fiberInclusion cylinderObj cylinderCounit

/-- The coherent nerve of `cylinderFunctor` has a left adjoint. -/
theorem exists_isQuasicategoryLeftAdjoint_cylinderFunctor :
    ∃ F, IsQuasicategoryLeftAdjoint F (simplicialNerveFunctor.map cylinderFunctor.{u}) :=
  have := isIso_comparison.{u}
  UniversalCounit.exists_isQuasicategoryLeftAdjoint
    (kanComplex_hom const_mem_degenerateEdges)
    (FibrantArrow.kanComplex_hom catInfinity.kanComplex_hom) fiberInclusion cylinderObj
      cylinderCounit

end MarkedFibration

end

end HigherAlgebra.AdjointableDiagrams
