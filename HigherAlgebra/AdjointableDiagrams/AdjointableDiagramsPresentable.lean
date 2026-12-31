module

public import HigherAlgebra.AdjointableDiagrams.PresentableDiagrams
import HigherAlgebra.AdjointableDiagrams.AdjointableArrows
import HigherAlgebra.AdjointableDiagrams.AdjointableArrowsPresentable
import HigherAlgebra.AdjointableDiagrams.CatInfinityArrows
import HigherAlgebra.AdjointableDiagrams.CatInfinityOppositeSquares
import HigherAlgebra.AdjointableDiagrams.CatInfinityStrictSquares
import HigherAlgebra.Quasicategories.OppositeAdjointableSquares
import HigherAlgebra.SimplicialCategory.StrictArrowsComparison
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Presentability of the ∞-categories of adjointable diagrams

For a small simplicial set `S`, the diagrams `S ⟶ Cat∞` whose edges have left adjoints, together
with the transformations whose squares are left adjointable, form a presentable subcategory of
`Fun(S, Cat∞)` whose inclusion has a left adjoint. The same holds for right adjoints.

It is enough to consider a single arrow. Under the equivalence of `Fun(Δ¹, Cat∞)` that is induced
by the opposite functor of `Cat∞`, the right adjointable arrows are the preimage of the left
adjointable arrows. To see this, we replace an edge of `Fun(Δ¹, Cat∞)` by a strictly commutative
square, for which the opposite functor is known up to homotopy.
-/

public section

open CategoryTheory HigherAlgebra.SimplicialCategory HigherToposTheory Limits Opposite SSet
open HigherAlgebra.Quasicategories (LeftAdjointable RightAdjointable)
open LeanFormalizations.Quasicategories MonoidalCategory
open MonoidalClosed (curry uncurry)
open HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

attribute [local instance] quasicategory_coe

/-- If the inclusion of a subcomplex is a categorical fibration, then the subcomplex contains with
an edge all edges that are homotopic to it as functors. -/
private theorem mem_of_areHomotopic {X : SSet.{u}} [X.Quasicategory] {A : X.Subcomplex}
    (hA : categoricalFibrations A.ι) {f g : (Δ[1] : SSet.{u}) ⟶ X} (h : AreHomotopic f g)
    (hf : SSet.yonedaEquiv f ∈ A.obj (op ⦋1⦌)) : SSet.yonedaEquiv g ∈ A.obj (op ⦋1⦌) := by
  have : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let f' : (Δ[1] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm ⟨_, hf⟩
  have hf' : f' ≫ A.ι = f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hp : quasicategoryIsofibrations ((ihom (Δ[1] : SSet.{u})).map A.ι) :=
    quasicategoryIsofibrations_leibnizCotensor
      ((categoricalFibrations_iff_quasicategoryIsofibrations A.ι).1 hA)
      (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to _) A.ι
        initialIsInitial)
  obtain ⟨i⟩ := (areHomotopic_iff_nonempty_iso _ _).1 h
  obtain ⟨b, hb₀, hb₁, -⟩ := exists_coherentIso_representing_iso i
  have hv (k : (Δ[1] : SSet.{u}) ⟶ A) : ((ihom (Δ[1] : SSet.{u})).map A.ι).app _
      (functionSpaceVertexEquiv _ _ k) = functionSpaceVertexEquiv _ _ (k ≫ A.ι) :=
    functionSpaceVertexEquiv_post _ _
  have sq : CommSq (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ f'))
      coherentIso.sourceInclusion ((ihom (Δ[1] : SSet.{u})).map A.ι) b := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hv, hf', SSet.yonedaEquiv_comp,
      coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, hb₀]⟩
  have := ((quasicategoryIsofibrations_iff _).1 hp).2.sq_hasLift sq
  obtain ⟨g', hg'⟩ := (functionSpaceVertexEquiv _ _).surjective
    (sq.lift.app (op ⦋0⦌) coherentIso.x₁)
  have hg : g' ≫ A.ι = g := (functionSpaceVertexEquiv _ _).injective (by
    rw [← hv, hg', ← hb₁]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) coherentIso.x₁)
  rw [← hg, SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv g').2

/-- The left adjointable arrows and squares. -/
private abbrev leftArrows : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).Subcomplex :=
  admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
    (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β)

/-- The right adjointable arrows and squares. -/
private abbrev rightArrows : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).Subcomplex :=
  admissibleArrows.{u} (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F)
    (fun _ _ _ _ _ _ _ _ β ↦ RightAdjointable β)

/-- The functor on `Fun(Δ¹, Cat∞)` that is induced by the opposite functor of `Cat∞`. -/
private noncomputable abbrev oppositeArrows : (ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u} ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u} :=
  (ihom (Δ[1] : SSet.{u + 1})).map catInfinityOpposite

/-- An edge of `Fun(Δ¹, Cat∞)` is right adjointable if and only if its opposite is left
adjointable. -/
private theorem mem_rightArrows_iff (σ : (Δ[1] : SSet.{u + 1}) ⟶
    (ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) :
    SSet.yonedaEquiv σ ∈ rightArrows.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv (σ ≫ oppositeArrows) ∈ leftArrows.obj (op ⦋1⦌) := by
  have hL := quasicategory_and_categoricalFibrations_leftAdjointableArrows.{u}.2
  have hR := quasicategory_and_categoricalFibrations_rightAdjointableArrows.{u}.2
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (simplicialNerveFunctor.obj
      (FibrantArrow.category catInfinitySimplicial.{u})).Quasicategory :=
    FibrantArrow.quasicategory_nerve catInfinity.kanComplex_hom
  obtain ⟨Θ', -, h⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    categoricalEquivalences_toArrows_catInfinity.{u}
  let Θ := FibrantArrow.toArrows catInfinitySimplicial.{u}
  let s := SSet.yonedaEquiv (σ ≫ Θ')
  have hs : AreHomotopic (SSet.yonedaEquiv.symm s ≫ Θ) σ := by
    have := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h).comp_left σ
    rw [Equiv.symm_apply_apply]
    simpa only [Category.assoc, Category.comp_id] using this
  obtain ⟨C, D, C', D', G, U, V, G', w, w', σ', H, H', hσ'⟩ := exists_opposite_square
    (uncurry (SSet.yonedaEquiv.symm s ≫ Θ)) (isStrictTriangle_toArrows s 1 0)
    (isStrictTriangle_toArrows s 0 1)
  have hs' : AreHomotopic (σ ≫ oppositeArrows) (curry σ') := by
    refine (hs.symm.comp_right oppositeArrows).trans ?_
    have := (areHomotopic_curry_iff _ _).2 hσ'
    rwa [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry] at this
  have h₁ : SSet.yonedaEquiv σ ∈ rightArrows.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ Θ) ∈ rightArrows.obj (op ⦋1⦌) :=
    ⟨mem_of_areHomotopic hR hs.symm, mem_of_areHomotopic hR hs⟩
  have h₂ : SSet.yonedaEquiv (σ ≫ oppositeArrows) ∈ leftArrows.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv (curry σ') ∈ leftArrows.obj (op ⦋1⦌) :=
    ⟨mem_of_areHomotopic hL hs', mem_of_areHomotopic hL hs'.symm⟩
  rw [h₁, h₂]
  refine (Represents.mem_rightAdjointableArrows_iff
    (α := eqToIso (congrArg functorHomotopyObj w)) ?_).trans
    ((rightAdjointable_iff_leftAdjointable_opFunctor w w').trans
      (Represents.mem_leftAdjointableArrows_iff (C := oppositeQuasicategory C)
        (D := oppositeQuasicategory D) (C' := oppositeQuasicategory C')
        (D' := oppositeQuasicategory D') ?_).symm)
  · rwa [Equiv.symm_apply_apply]
  · rwa [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]

/-- The right adjointable arrows are the preimage of the left adjointable arrows under the opposite
functor. -/
private theorem rightArrows_eq_preimage :
    rightArrows.{u} = leftArrows.{u}.preimage oppositeArrows := by
  have hedge {n : ℕ} (σ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋n⦌)
      (θ : ⦋1⦌ ⟶ ⦋n⦌) :
      ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op σ ∈
          rightArrows.obj (op ⦋1⦌) ↔
        ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op (oppositeArrows.app _ σ) ∈
          leftArrows.obj (op ⦋1⦌) := by
    have h := mem_rightArrows_iff (SSet.yonedaEquiv.symm
      (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op σ))
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.naturality_apply] at h
  have hmem {E : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} {Q : SquareCondition.{u}}
      {n : ℕ} (σ : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}) _⦋n⦌) :
      σ ∈ (admissibleArrows E Q).obj (op ⦋n⦌) ↔ ∀ θ : ⦋1⦌ ⟶ ⦋n⦌,
        ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op σ ∈
          (admissibleArrows E Q).obj (op ⦋1⦌) := by
    refine ⟨fun h θ ↦ (admissibleArrows E Q).map θ.op h, fun h θ ↦ ?_⟩
    have := h θ (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  ext ⟨⟨n⟩⟩ σ
  exact (hmem σ).trans ((forall_congr' (hedge σ)).trans (hmem (oppositeArrows.app _ σ)).symm)

/-- The arrows with a right adjoint and the right adjointable squares form a presentable
∞-category, and its inclusion into `Fun(Δ¹, Cat∞)` has a left adjoint. -/
theorem isPresentableQuasicategory_rightAdjointableArrows :
    IsPresentableQuasicategory.{u, u + 1} (admissibleArrows.{u}
        (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F)
        (fun _ _ _ _ _ _ _ _ β ↦ RightAdjointable β) : SSet.{u + 1}) ∧
      ∃ L, IsQuasicategoryLeftAdjoint L (admissibleArrows.{u}
        (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F)
        (fun _ _ _ _ _ _ _ _ β ↦ RightAdjointable β)).ι := by
  obtain ⟨_, hL⟩ := quasicategory_and_categoricalFibrations_leftAdjointableArrows.{u}
  obtain ⟨_, hR⟩ := quasicategory_and_categoricalFibrations_rightAdjointableArrows.{u}
  obtain ⟨h₁, L, h₂⟩ := isPresentableQuasicategory_leftAdjointableArrows.{u}
  let X := (ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}
  have : X.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hO : categoricalEquivalences oppositeArrows.{u} :=
    catInfinityOpposite_equivalence.ihom_map _
  obtain ⟨e, w, sq⟩ : ∃ e, ∃ _ : e ≫ leftArrows.ι = rightArrows.ι ≫ oppositeArrows,
      IsPullback e rightArrows.{u}.ι leftArrows.{u}.ι oppositeArrows := by
    rw [rightArrows_eq_preimage]
    have := Subcomplex.isPullback_fromPreimage leftArrows.{u} oppositeArrows
    exact ⟨_, this.w, this⟩
  have he : categoricalEquivalences e :=
    categoricalEquivalences_of_pullbackMap (r := oppositeArrows) (p := 𝟙 X) (q := 𝟙 _) sq.flip
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (g := 𝟙 X)
        ⟨(Category.id_comp leftArrows.ι).trans (Category.comp_id _).symm⟩).flip
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 hL)
      ((categoricalFibrations_iff_quasicategoryIsofibrations _).1 hL) rfl (by simp) hO
      (MorphismProperty.id_mem _ _) (MorphismProperty.id_mem _ _) w (Category.comp_id _)
  obtain ⟨e', h₃, h₄⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  refine ⟨(isPresentableQuasicategory_iff_of_categoricalEquivalences he).2 h₁,
    oppositeArrows ≫ L ≫ e', h₂.of_categoricalEquivalences hO he ?_ (w ▸ .refl _)⟩
  have h := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₄).comp_left (oppositeArrows ≫ L)
  simpa only [Category.assoc, Category.comp_id] using h

/-- Let `S` be a small simplicial set. The diagrams `S ⟶ Cat∞` whose edges have left adjoints and
the transformations whose squares are left adjointable form a presentable subcategory of
`Fun(S, Cat∞)`. Its inclusion has a left adjoint. -/
theorem isPresentableReflective_leftAdjointableDiagrams (S : SSet.{u + 1})
    [FunctorToTypes.Small.{u} S] : IsPresentableReflective (leftAdjointableDiagrams S) := by
  obtain ⟨_, hι⟩ := quasicategory_and_categoricalFibrations_leftAdjointableArrows.{u}
  obtain ⟨h₁, h₂⟩ := isPresentableQuasicategory_leftAdjointableArrows.{u}
  exact isPresentableReflective_admissibleDiagrams _ _ h₁ hι h₂ S

/-- Let `S` be a small simplicial set. The diagrams `S ⟶ Cat∞` whose edges have right adjoints and
the transformations whose squares are right adjointable form a presentable subcategory of
`Fun(S, Cat∞)`. Its inclusion has a left adjoint. -/
theorem isPresentableReflective_rightAdjointableDiagrams (S : SSet.{u + 1})
    [FunctorToTypes.Small.{u} S] : IsPresentableReflective (rightAdjointableDiagrams S) := by
  obtain ⟨_, hι⟩ := quasicategory_and_categoricalFibrations_rightAdjointableArrows.{u}
  obtain ⟨h₁, h₂⟩ := isPresentableQuasicategory_rightAdjointableArrows.{u}
  exact isPresentableReflective_admissibleDiagrams _ _ h₁ hι h₂ S

end HigherAlgebra.AdjointableDiagrams
