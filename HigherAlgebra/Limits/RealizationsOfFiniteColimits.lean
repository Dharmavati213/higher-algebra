module

public import HigherAlgebra.Limits.LowDegreeCofinality
public import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter4.FiniteNonsingularCofinalPoset
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter5.RightExactColimits
import HigherToposTheory.Chapter6.SemiSimplexCofinality

/-!
# Geometric realizations from finite colimits

Let `C` be a quasicategory with the right lifting property against the boundary inclusions of
dimension greater than `N`, for example an `n`-category with `n + 1 ≤ N`. If `C` has finite
colimits, then it has geometric realizations
(`hasColimitsOfShape_simplicialObjectShape_of_finite`). A functor between two such quasicategories
that preserves finite colimits preserves geometric realizations
(`preservesColimitsOfShape_simplicialObjectShape_of_finite`).

The proof uses a finite simplicial set with a low cofinal map to the shape of simplicial objects.
Take the full subcategory of the opposite semisimplex category on the objects of dimension at most
`N`, and then the skeleton of dimension `N` of its nerve. The map is a composite of three maps.

* The inclusion of the skeleton only attaches cells of high dimension.
* The inclusion of the truncated category is low cofinal by Quillen's Theorem A in low degrees. The
  comma category of an object of dimension `k` is the opposite poset of nonempty faces of `Δ[k]` of
  dimension at most `N`. Its nerve has the weak homotopy type of a skeleton of `Δ[k]`.
* The functor from the opposite semisimplex category to the opposite simplex category is cofinal.
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet HigherToposTheory
open HigherAlgebra.SimplicialSet
open LeanFormalizations.Quasicategories (IsWeaklyContractible joinExtensionsProjection)
open HigherToposTheory.RealizationConnectivity (boundaryAbove)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherAlgebra.Limits

/-! ### Skeleta of a simplex -/

theorem isLowContractible_iff_of_geometric {N : ℕ} {A B : SSet.{u}} (i : A ⟶ B)
    (hi : simplicialGeometricWeakEquivalences i) :
    IsLowContractible N A ↔ IsLowContractible N B :=
  isLowContractible_iff_of_isIso i
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map i).1 hi)

/-- The skeleton of dimension `N` of the simplex of dimension `k`. -/
abbrev simplexSkeleton (N k : ℕ) : SSet.{u} := ((Δ[k] : SSet.{u}).skeleton (N + 1) : SSet.{u})

theorem isLowContractible_nerve_faces (N k : ℕ) :
    IsLowContractible N (nerve (simplexSkeleton.{u} N k).Nᵒᵖ) := by
  have h : simplicialGeometricWeakEquivalences
      (opFunctor.map (nonsingularFaceLastVertex (simplexSkeleton.{u} N k))) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2
      (simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_nonsingularFaceLastVertex _))
  refine (isLowContractible_iff_of_isIso (nerveOpIso (simplexSkeleton.{u} N k).N).hom
    inferInstance).2 ((isLowContractible_iff_of_geometric _ h).2 ?_)
  have hl := AttachesHighCells.skeleton N (Δ[k] : SSet.{u})
  have hl' : AttachesHighCells N (opFunctor.map ((Δ[k] : SSet.{u}).skeleton (N + 1)).ι) :=
    { mono := (opEquivalence.{u}.functor.map_mono _ : _)
      surjective := fun e he x ↦ hl.surjective e he x }
  refine IsLowContractible.of_attachesHighCells hl' (.of_isWeaklyContractible ?_)
  rw [← isWeaklyContractible_iff_shared]
  exact (isWeaklyContractible_op_iff _).2 (isWeaklyContractible_stdSimplex _)

/-! ### The truncated semisimplex category -/

/-- A map of the semisimplex category is a monomorphism of the simplex category. -/
theorem mono_toSimplexCategory_map {a b : SemiSimplexCategory} (f : a ⟶ b) :
    Mono (Y := ⦋b.len⦌) (X := ⦋a.len⦌) (SemiSimplexCategory.toSimplexCategory.map f) :=
  inferInstanceAs (Mono (SemiSimplexCategory.toSimplexCategory.map f))

/-- A monomorphism of the simplex category as a map of the semisimplex category. -/
def semiOfMono {a b : SemiSimplexCategory} (f : ⦋a.len⦌ ⟶ ⦋b.len⦌) (hf : Mono f) : a ⟶ b :=
  @SemiSimplexCategory.homOfMono a b f hf

theorem toSimplexCategory_map_semiOfMono {a b : SemiSimplexCategory} (f : ⦋a.len⦌ ⟶ ⦋b.len⦌)
    (hf : Mono f) : SemiSimplexCategory.toSimplexCategory.map (semiOfMono f hf) = f :=
  @SemiSimplexCategory.toSimplexCategory_map_homOfMono a b f hf

/-- The opposite semisimplex category, in the universe `u`. -/
abbrev SemiOp := AsSmall.{u} SemiSimplexCategoryᵒᵖ

abbrev SemiOp.unop (y : SemiOp.{u}) : SemiSimplexCategory := (AsSmall.down.obj y).unop

/-- The objects of dimension at most `N`. -/
def lenLE (N : ℕ) : ObjectProperty SemiOp.{u} := fun y ↦ (SemiOp.unop y).len ≤ N

abbrev TruncatedSemiOp (N : ℕ) := (lenLE.{u} N).FullSubcategory

abbrev truncatedInclusion (N : ℕ) : TruncatedSemiOp.{u} N ⥤ SemiOp.{u} := (lenLE.{u} N).ι

section
variable {N : ℕ} {x : SemiOp.{u}}

abbrev faceMap (y : StructuredArrow x (truncatedInclusion.{u} N)) :
    ⦋(SemiOp.unop y.right.obj).len⦌ ⟶ ⦋(SemiOp.unop x).len⦌ :=
  SemiSimplexCategory.toSimplexCategory.map (AsSmall.down.map y.hom).unop

theorem faceMap_mem_nonDegenerate (y : StructuredArrow x (truncatedInclusion.{u} N)) :
    stdSimplex.objEquiv.{u}.symm (faceMap y) ∈
      (Δ[(SemiOp.unop x).len] : SSet.{u}).nonDegenerate (SemiOp.unop y.right.obj).len := by
  rw [stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono]
  exact mono_toSimplexCategory_map _

/-- An object of the comma category gives a face of dimension at most `N`. -/
def face (y : StructuredArrow x (truncatedInclusion.{u} N)) :
    (simplexSkeleton.{u} N (SemiOp.unop x).len).N :=
  SSet.N.mk ⟨stdSimplex.objEquiv.{u}.symm (faceMap y),
      SSet.mem_skeleton _ _ (Nat.lt_succ_of_le y.right.property)⟩
    ((Subcomplex.mem_nonDegenerate_iff _ _).2 (faceMap_mem_nonDegenerate y))

theorem face_le_iff (y z : StructuredArrow x (truncatedInclusion.{u} N)) :
    face z ≤ face y ↔ Nonempty (y ⟶ z) := by
  rw [SSet.N.le_iff_exists_mono]
  constructor
  · rintro ⟨f, hf, h⟩
    have h' : f ≫ faceMap y = faceMap z :=
      stdSimplex.objEquiv.{u}.symm.injective (congrArg Subtype.val h)
    let g : SemiOp.unop z.right.obj ⟶ SemiOp.unop y.right.obj := semiOfMono f hf
    refine ⟨StructuredArrow.homMk ⟨ULift.up g.op⟩ ?_⟩
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    exact (SemiSimplexCategory.toSimplexCategory.map_comp g (AsSmall.down.map y.hom).unop).trans
      ((congrArg (· ≫ faceMap y) (toSimplexCategory_map_semiOfMono f hf)).trans h')
  · rintro ⟨g⟩
    let k : SemiOp.unop z.right.obj ⟶ SemiOp.unop y.right.obj :=
      (AsSmall.down.map g.right.hom).unop
    refine ⟨SemiSimplexCategory.toSimplexCategory.map k, mono_toSimplexCategory_map k, ?_⟩
    apply Subtype.ext
    apply congrArg stdSimplex.objEquiv.{u}.symm
    refine (SemiSimplexCategory.toSimplexCategory.map_comp k
      (AsSmall.down.map y.hom).unop).symm.trans ?_
    apply congrArg SemiSimplexCategory.toSimplexCategory.map
    exact congrArg (fun t ↦ (AsSmall.down.map t).unop) (StructuredArrow.w g)

/-- The comma category of `x` is equivalent to the opposite poset of faces. -/
def faceFunctor : StructuredArrow x (truncatedInclusion.{u} N) ⥤
    (simplexSkeleton.{u} N (SemiOp.unop x).len).Nᵒᵖ where
  obj y := op (face y)
  map f := (homOfLE ((face_le_iff _ _).2 ⟨f⟩)).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

instance : (faceFunctor (N := N) (x := x)).Faithful where
  map_injective {y z f g} _ := by
    apply StructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply (cancel_mono (AsSmall.down.map y.hom).unop).1
    exact congrArg (fun t ↦ (AsSmall.down.map t).unop)
      ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)

instance : (faceFunctor (N := N) (x := x)).Full where
  map_surjective f := by
    obtain ⟨g⟩ := (face_le_iff _ _).1 (leOfHom f.unop)
    exact ⟨g, Subsingleton.elim _ _⟩

instance : (faceFunctor (N := N) (x := x)).EssSurj where
  mem_essImage s := by
    obtain ⟨s⟩ := s
    obtain ⟨n, ⟨⟨t, ht⟩, hs⟩, rfl⟩ := s.mk_surjective
    have hn := (Subcomplex.mem_nonDegenerate_iff _ _).1 hs
    have hd : n < N + 1 := (SSet.mem_skeleton_obj_iff_of_nonDegenerate _ ⟨t, hn⟩ _).1 ht
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.{u}.symm.surjective t
    have hf : Mono f := (stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono f).1 hn
    let a : SemiSimplexCategory := .mk n
    let g : a ⟶ SemiOp.unop x := semiOfMono f hf
    let b : TruncatedSemiOp.{u} N := ⟨AsSmall.up.obj (op a), Nat.le_of_lt_succ hd⟩
    let q : x ⟶ (truncatedInclusion.{u} N).obj b := ULift.up g.op
    let y : StructuredArrow x (truncatedInclusion.{u} N) := StructuredArrow.mk q
    refine ⟨y, ⟨eqToIso (congrArg op ?_)⟩⟩
    have hy : faceMap y = f := toSimplexCategory_map_semiOfMono f hf
    apply le_antisymm
    · rw [SSet.N.le_iff_exists_mono]
      refine ⟨𝟙 _, (inferInstance : Mono (𝟙 ⦋n⦌)), Subtype.ext ?_⟩
      refine Eq.trans ?_ (congrArg stdSimplex.objEquiv.{u}.symm hy.symm)
      exact congrArg stdSimplex.objEquiv.{u}.symm (Category.id_comp f)
    · rw [SSet.N.le_iff_exists_mono]
      refine ⟨𝟙 _, (inferInstance : Mono (𝟙 ⦋n⦌)), Subtype.ext ?_⟩
      refine Eq.trans ?_ (congrArg stdSimplex.objEquiv.{u}.symm hy)
      exact congrArg stdSimplex.objEquiv.{u}.symm (Category.id_comp (faceMap y))

end

theorem isLowContractible_nerve_structuredArrow (N : ℕ) (x : SemiOp.{u}) :
    IsLowContractible N (nerve (StructuredArrow x (truncatedInclusion.{u} N))) := by
  have : (faceFunctor (N := N) (x := x)).IsEquivalence := {}
  exact (isLowContractible_iff_of_geometric _
    (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence
      (faceFunctor (N := N) (x := x)))).2 (isLowContractible_nerve_faces N _)

theorem isLowCofinal_truncatedInclusion (N : ℕ) :
    IsLowCofinal N (nerveMap (truncatedInclusion.{u} N)) := by
  apply isLowCofinal_of_isLowContractible
  intro d
  obtain ⟨x, rfl⟩ := nerveVertex_surjective d
  have h := (isLowContractible_iff_of_isIso
    (nerveStructuredArrowIso (truncatedInclusion.{u} N) x).hom inferInstance).1
    (isLowContractible_nerve_structuredArrow N x)
  let e := simplicialUndercategoryIsoShared (SSet.const (nerveVertex x) : Δ[0] ⟶ nerve SemiOp.{u})
  have he := simplicialUndercategoryIsoShared_projection
    (SSet.const (nerveVertex x) : Δ[0] ⟶ nerve SemiOp.{u})
  let m : pullback (nerveMap (truncatedInclusion.{u} N))
      (simplicialUndercategoryProjection
        (SSet.const (nerveVertex x) : Δ[0] ⟶ nerve SemiOp.{u})) ⟶
      pullback (nerveMap (truncatedInclusion.{u} N))
        (joinExtensionsProjection (SSet.const (nerveVertex x) : Δ[0] ⟶ nerve SemiOp.{u})) :=
    pullback.map _ _ _ _ (𝟙 _) e.hom (𝟙 _) (by simp) (by simpa [e] using he.symm)
  exact (isLowContractible_iff_of_isIso m inferInstance).1 h

/-! ### The finite shape -/

/-- A finite simplicial set that replaces the shape of simplicial objects in low degrees. -/
def finiteShape (N : ℕ) : SSet.{u} := ((nerve (TruncatedSemiOp.{u} N)).skeleton (N + 1) : SSet.{u})

theorem hasDimensionLT_skeleton (K : SSet.{u}) (m : ℕ) :
    (K.skeleton m : SSet.{u}).HasDimensionLT m where
  degenerate_eq_top n hn := by
    by_contra h
    obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
    have hx' : x ∈ (K.skeleton m : SSet.{u}).nonDegenerate n := hx
    have := (SSet.mem_skeleton_obj_iff_of_nonDegenerate _
      ⟨x.1, (Subcomplex.mem_nonDegenerate_iff _ _).1 hx'⟩ m).1 x.2
    omega

instance (N : ℕ) (a b : TruncatedSemiOp.{u} N) : Finite (a ⟶ b) := by
  let f : (a ⟶ b) →
      (Fin ((SemiOp.unop b.obj).len + 1) ↪o Fin ((SemiOp.unop a.obj).len + 1)) :=
    fun g ↦ SemiSimplexCategory.homEquiv (AsSmall.down.map g.hom).unop
  refine Finite.of_injective f fun g h e ↦ ?_
  apply ObjectProperty.hom_ext
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  exact SemiSimplexCategory.homEquiv.injective e

instance (N : ℕ) : Finite (TruncatedSemiOp.{u} N) := by
  let f : TruncatedSemiOp.{u} N → Fin (N + 1) :=
    fun a ↦ ⟨(SemiOp.unop a.obj).len, Nat.lt_succ_of_le a.property⟩
  refine Finite.of_injective f fun a b e ↦ ?_
  have h : (SemiOp.unop a.obj).len = (SemiOp.unop b.obj).len := congrArg Fin.val e
  apply ObjectProperty.FullSubcategory.ext
  apply ULift.ext
  apply Opposite.unop_injective
  exact SemiSimplexCategory.ext h

theorem finite_composableArrows (A : Type u) [SmallCategory A] [Finite A]
    [∀ a b : A, Finite (a ⟶ b)] (n : ℕ) : Finite (ComposableArrows A n) := by
  let f : ComposableArrows A n →
      Σ o : Fin (n + 1) → A, (∀ i j : Fin (n + 1), (i ⟶ j) → (o i ⟶ o j)) :=
    fun F ↦ ⟨F.obj, fun _ _ ↦ F.map⟩
  have (i j : Fin (n + 1)) : Finite (i ⟶ j) := inferInstance
  refine Finite.of_injective f fun F G h ↦ ?_
  rcases F with ⟨o, m, _, _⟩
  rcases G with ⟨o', m', _, _⟩
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : @m = @m' := by
    funext i j g
    exact congrFun (congrFun (congrFun (eq_of_heq h2) i) j) g
  rfl

instance (N : ℕ) : (finiteShape.{u} N).Finite := by
  have : (finiteShape.{u} N).HasDimensionLT (N + 1) :=
    hasDimensionLT_skeleton (nerve (TruncatedSemiOp.{u} N)) (N + 1)
  refine SSet.finite_of_hasDimensionLT (finiteShape.{u} N) (N + 1) fun i _ ↦ ?_
  have : Finite ((nerve (TruncatedSemiOp.{u} N)) _⦋i⦌) := finite_composableArrows _ i
  exact Finite.of_injective (fun x : (finiteShape.{u} N).nonDegenerate i ↦ x.1.1)
    fun x y h ↦ Subtype.ext (Subtype.ext h)

/-- There is a finite simplicial set with a low cofinal map to the shape of simplicial objects. -/
public theorem exists_isLowCofinal_simplicialObjectShape (N : ℕ) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (v : K ⟶ simplicialObjectShape.{u}), IsLowCofinal N v :=
  ⟨finiteShape.{u} N, inferInstance, ((nerve (TruncatedSemiOp.{u} N)).skeleton (N + 1)).ι ≫
      nerveMap (truncatedInclusion.{u} N) ≫
      nerveMap (AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory.op ⋙ AsSmall.up),
    (isLowCofinal_of_llp (AttachesHighCells.skeleton N _).llp_highCells).comp
      ((isLowCofinal_truncatedInclusion N).comp
        (isLowCofinal_of_isCofinal isCofinal_nerveMap_asSmall_op_toSimplexCategory.{u}))⟩

/-! ### Geometric realizations -/

public section
variable {N : ℕ} {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

/-- Let `C` lift against the boundary inclusions of dimension greater than `N`. If `C` has finite
colimits, then it has geometric realizations. -/
theorem hasColimitsOfShape_simplicialObjectShape_of_finite
    (hC : (boundaryAbove N).rlp (terminal.from C))
    (h : ∀ (K : SSet.{u}) [K.Finite], HasColimitsOfShape K C) :
    HasColimitsOfShape simplicialObjectShape C := by
  obtain ⟨K, _, v, hv⟩ := exists_isLowCofinal_simplicialObjectShape.{u} N
  exact hv.hasColimitsOfShape hC (h K)

/-- Let `C` and `D` lift against the boundary inclusions of dimension greater than `N`. If a functor
`F : C ⟶ D` preserves finite colimits, then it preserves geometric realizations. -/
theorem preservesColimitsOfShape_simplicialObjectShape_of_finite
    (hC : (boundaryAbove N).rlp (terminal.from C)) (hD : (boundaryAbove N).rlp (terminal.from D))
    (F : C ⟶ D) (h : ∀ (K : SSet.{u}) [K.Finite], PreservesColimitsOfShape K F) :
    PreservesColimitsOfShape simplicialObjectShape F := by
  intro c hc
  obtain ⟨K, _, v, hv⟩ := exists_isLowCofinal_simplicialObjectShape.{u} N
  rw [hv.isColimitDiagram_iff hC] at hc
  rw [hv.isColimitDiagram_iff hD, ← Category.assoc]
  exact h K _ hc

end

/-- An `n`-category with finite colimits has geometric realizations. -/
public theorem _root_.HigherToposTheory.IsNCategory.hasColimitsOfShape_simplicialObjectShape {n : ℤ}
    {C : SSet.{u}} (hC : IsNCategory n C)
    (h : ∀ (K : SSet.{u}) [K.Finite], HasColimitsOfShape K C) :
    HasColimitsOfShape simplicialObjectShape C :=
  have := hC.quasicategory
  hasColimitsOfShape_simplicialObjectShape_of_finite
    (hC.boundaryAbove_rlp (Int.self_le_toNat _)) h

/-- A right exact functor out of a quasicategory with finite colimits preserves them. -/
public theorem _root_.HigherToposTheory.IsRightExact.preservesColimitsOfShape {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightExact F)
    (h : ∀ (K : SSet.{u}) [K.Finite], HasColimitsOfShape K C) (K : SSet.{u}) [K.Finite] :
    PreservesColimitsOfShape K F :=
  fun _ hc ↦ (isRightExact_iff_preservesFiniteColimits (isKappaClosed_aleph0 h) F).1 hF
    inferInstance hc

/-- Let `C` and `D` be `n`-categories, and let `C` have finite colimits. Then a right exact functor
`C ⟶ D` preserves geometric realizations. -/
public theorem _root_.HigherToposTheory.IsRightExact.preservesColimitsOfShape_simplicialObjectShape
    {n : ℤ} {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightExact F)
    (hC : IsNCategory n C) (hD : IsNCategory n D)
    (h : ∀ (K : SSet.{u}) [K.Finite], HasColimitsOfShape K C) :
    PreservesColimitsOfShape simplicialObjectShape F :=
  preservesColimitsOfShape_simplicialObjectShape_of_finite
    (hC.boundaryAbove_rlp (Int.self_le_toNat _)) (hD.boundaryAbove_rlp (Int.self_le_toNat _)) F
    fun K _ ↦ hF.preservesColimitsOfShape h K

end HigherAlgebra.Limits
