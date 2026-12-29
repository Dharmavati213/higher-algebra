module

public import HigherAlgebra.MarkedSimplicialSet.LeftMarkedAnodyne
public import HigherAlgebra.MarkedSimplicialSet.Tensor
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import HigherAlgebra.MarkedSimplicialSet.Cofibrations

/-!
# Left marked anodyne maps over a base with prescribed marked edges

Let `T` be a set of edges of `S` that contains the degenerate edges. A map in `MarkedOver T` is left
marked anodyne if its map of marked simplicial sets is left marked anodyne. The object
`MarkedOver.base hT`, which is `S` with the marked edges `T`, is terminal in `MarkedOver T`.

* `leftMarkedAnodyneOver_rlp_iff`: lifting for these maps is lifting for all left marked anodyne
  maps, because a map to an object of `MarkedOver T` puts its source into `MarkedOver T`.
* `exists_generators_leftMarkedAnodyneOver`: a set of left marked anodyne maps in `MarkedOver T`
  detects the right lifting property.
* `leftMarkedAnodyneOver_rlp_base_iff`: an object `Z` lifts against all left marked anodyne maps if
  and only if `Z ⟶ S` is an inner fibration, the marked edges of `Z` are the coCartesian edges over
  `T`, and all edges in `T` have coCartesian lifts with a given source.
* The pushout tensor of a left marked anodyne map with a monomorphism, and the pushout tensor of a
  cofibration with a left anodyne map, are left marked anodyne.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open HigherToposTheory (IsCocartesianEdge MarkedSSet MarkedSSetOver)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HigherAlgebra.MarkedOver

variable {S : SSet.{u}} {T : Set ((Δ[1] : SSet.{u}) ⟶ S)}

variable (T) in
/-- The functor that forgets the map to `S`. -/
abbrev forgetBase : MarkedOver T ⥤ MarkedSSet.{u} := (markedEdgesIn T).ι ⋙ Over.forget _

variable (T) in
/-- The maps in `MarkedOver T` whose map of marked simplicial sets is left marked anodyne. -/
def leftMarkedAnodyneOver : MorphismProperty (MarkedOver T) :=
  leftMarkedAnodyne.inverseImage (forgetBase T)

/-! ### Lifting -/

/-- A map in `MarkedOver T` lifts as soon as its map of marked simplicial sets lifts. -/
private theorem hasLiftingProperty_of_left {A B X Y : MarkedOver T} (i : A ⟶ B) (p : X ⟶ Y)
    (h : HasLiftingProperty i.hom.left p.hom.left) : HasLiftingProperty i p := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  have sq' : CommSq f.hom.left i.hom.left p.hom.left g.hom.left :=
    ⟨congrArg (fun k ↦ k.hom.left) sq.w⟩
  have hw : sq'.lift ≫ X.obj.hom = B.obj.hom := by
    rw [← Over.w p.hom, sq'.fac_right_assoc, Over.w g.hom]
  exact ⟨⟨⟨ObjectProperty.homMk (Over.homMk sq'.lift hw),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.fac_left),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq'.fac_right)⟩⟩⟩

/-- A marked simplicial set with a map to an object of `MarkedOver T`. -/
private def pull {B : MarkedSSet.{u}} (Y : MarkedOver T) (b : B ⟶ Y.obj.left) : MarkedOver T :=
  ⟨MarkedSSetOver.mk B (b ≫ Y.obj.hom).hom, fun _ he ↦ by
    have h := Y.property _ (b.map_mem he)
    rwa [Category.assoc] at h⟩

private def pullMap {A B : MarkedSSet.{u}} (Y : MarkedOver T) (i : A ⟶ B) (b : B ⟶ Y.obj.left) :
    pull Y (i ≫ b) ⟶ pull Y b :=
  ObjectProperty.homMk (Over.homMk i (MarkedSSet.hom_ext rfl))

private theorem inverseImage_rlp_iff (G : MorphismProperty MarkedSSet.{u}) {X Y : MarkedOver T}
    (p : X ⟶ Y) : (G.inverseImage (forgetBase T)).rlp p ↔ G.rlp p.hom.left := by
  refine ⟨fun h A B i hi ↦ ⟨fun {f g} sq ↦ ?_⟩, fun h A B i hi ↦
    hasLiftingProperty_of_left i p (h i.hom.left hi)⟩
  have := h (pullMap Y i g) hi
  have w : f ≫ X.obj.hom = (i ≫ g) ≫ Y.obj.hom := by
    rw [← Over.w p.hom, reassoc_of% sq.w, Category.assoc]
  have sq' : CommSq (ObjectProperty.homMk (Over.homMk f (MarkedSSet.hom_ext
      (congrArg MarkedSSet.Hom.hom w))) : pull Y (i ≫ g) ⟶ X) (pullMap Y i g) p
      (ObjectProperty.homMk (Over.homMk g (MarkedSSet.hom_ext rfl)) : pull Y g ⟶ Y) :=
    ⟨ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)⟩
  exact ⟨⟨⟨sq'.lift.hom.left, congrArg (fun k ↦ k.hom.left) sq'.fac_left,
    congrArg (fun k ↦ k.hom.left) sq'.fac_right⟩⟩⟩

/-- A map in `MarkedOver T` has the right lifting property for left marked anodyne maps in
`MarkedOver T` if and only if its map of marked simplicial sets has it for all left marked anodyne
maps. -/
theorem leftMarkedAnodyneOver_rlp_iff {X Y : MarkedOver T} (p : X ⟶ Y) :
    (leftMarkedAnodyneOver T).rlp p ↔ leftMarkedAnodyne.rlp p.hom.left :=
  inverseImage_rlp_iff _ p

private theorem isSmall_inverseImage (G : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} G] :
    IsSmall.{u} (G.inverseImage (forgetBase T)) := by
  let F (a : (G.inverseImage (forgetBase T)).toSet) :
      Σ g : G.toSet, (g.1.right.obj ⟶ S) :=
    ⟨⟨Arrow.mk a.1.hom.hom.left, a.2⟩, a.1.right.obj.hom.hom⟩
  refine ⟨small_of_injective (f := F) ?_⟩
  rintro ⟨⟨⟨⟨X, ⟨⟨⟩⟩, x⟩, hX⟩, ⟨⟨Y, ⟨⟨⟩⟩, y⟩, hY⟩, f⟩, hf⟩
    ⟨⟨⟨⟨X', ⟨⟨⟩⟩, x'⟩, hX'⟩, ⟨⟨Y', ⟨⟨⟩⟩, y'⟩, hY'⟩, f'⟩, hf'⟩ h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  have h₃ : (⟨X, Y, f.hom.left⟩ : Arrow MarkedSSet.{u}) = ⟨X', Y', f'.hom.left⟩ :=
    congrArg Subtype.val h₁
  obtain ⟨rfl, rfl, h₄⟩ := Comma.mk.inj h₃
  obtain rfl : y = y' := MarkedSSet.hom_ext (eq_of_heq h₂)
  have h₅ : f.hom.left = f'.hom.left := eq_of_heq h₄
  obtain rfl : x = x' := (Over.w f.hom).symm.trans ((congrArg (· ≫ y) h₅).trans (Over.w f'.hom))
  obtain rfl : f = f' := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₅)
  rfl

variable (T) in
/-- A set of left marked anodyne maps in `MarkedOver T` detects the right lifting property for all
left marked anodyne maps in `MarkedOver T`. -/
theorem exists_generators_leftMarkedAnodyneOver : ∃ (G : MorphismProperty (MarkedOver T))
    (_ : IsSmall.{u} G), G ≤ leftMarkedAnodyneOver T ∧ G.rlp = (leftMarkedAnodyneOver T).rlp := by
  obtain ⟨G, _, hG, h⟩ := exists_generators_leftMarkedAnodyne.{u}
  refine ⟨G.inverseImage (forgetBase T), isSmall_inverseImage G, fun _ _ _ hi ↦ hG _ hi, ?_⟩
  ext X Y p
  rw [inverseImage_rlp_iff, leftMarkedAnodyneOver_rlp_iff, h]

/-! ### The terminal object -/

variable (hT : ∀ s : S _⦋0⦌, SSet.const s ∈ T)

/-- The simplicial set `S` with the marked edges `T`, as an object of `MarkedOver T`. -/
def base : MarkedOver T :=
  ⟨MarkedSSetOver.mk ⟨S, T, hT⟩ (𝟙 S), fun _ he ↦ he⟩

/-- The object `base hT` is terminal in `MarkedOver T`. -/
def isTerminalBase : IsTerminal (base hT) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ObjectProperty.homMk (Over.homMk ⟨X.obj.hom.hom, fun he ↦ X.property _ he⟩
      (MarkedSSet.hom_ext (Category.comp_id _))))
    fun X m ↦ hom_ext ((Category.comp_id _).symm.trans
      (congrArg MarkedSSet.Hom.hom (Over.w m.hom) : m.hom.left.hom ≫ 𝟙 S = X.obj.hom.hom))

/-- The map of simplicial sets that underlies a map to `base hT` is the structure map. -/
theorem hom_base {X : MarkedOver T} (f : X ⟶ base hT) : f.hom.left.hom = X.obj.hom.hom :=
  (Category.comp_id _).symm.trans (congrArg MarkedSSet.Hom.hom (Over.w f.hom))

/-- An object `Z` of `MarkedOver T` has the right lifting property for left marked anodyne maps if
and only if the map `Z ⟶ S` is an inner fibration, the marked edges of `Z` are the coCartesian edges
over `T`, and every edge in `T` that starts at the image of a vertex `x` has a marked lift that
starts at `x`. -/
theorem leftMarkedAnodyneOver_rlp_base_iff {Z : MarkedOver T} (f : Z ⟶ base hT) :
    (leftMarkedAnodyneOver T).rlp f ↔ InnerFibration Z.obj.hom.hom ∧
      Z.obj.left.marked =
        {e | e ≫ Z.obj.hom.hom ∈ T ∧ IsCocartesianEdge Z.obj.hom.hom e} ∧
      ∀ (x : (Δ[0] : SSet.{u}) ⟶ Z.obj.left.obj), ∀ e ∈ T,
        stdSimplex.δ 1 ≫ e = x ≫ Z.obj.hom.hom →
          ∃ e' ∈ Z.obj.left.marked, stdSimplex.δ 1 ≫ e' = x ∧ e' ≫ Z.obj.hom.hom = e := by
  rw [leftMarkedAnodyneOver_rlp_iff, leftMarkedAnodyne_rlp_iff, hom_base hT f, Set.ext_iff]
  rfl

/-! ### Pushout tensors -/

section

variable {A B : MarkedOver T} {K L : SSet.{u}} {i : A ⟶ B} {j : K ⟶ L}

include hT in
private theorem isLeftAdjoint_forgetBase : (forgetBase T).IsLeftAdjoint := by
  have := (restrictMarkingAdjunction hT).isLeftAdjoint
  have := (Over.forgetAdjStar (sharp.obj S)).isLeftAdjoint
  infer_instance

/-- A pushout tensor in `MarkedOver T` is a pushout product of marked simplicial sets. -/
private def forgetPushout [(forgetBase T).IsLeftAdjoint] (P : (tensor T).PushoutObjObj i j) :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj i.hom.left (sharp.map j) where
  pt := (forgetBase T).obj P.pt
  inl := (forgetBase T).map P.inl
  inr := (forgetBase T).map P.inr
  isPushout := P.isPushout.map (forgetBase T)
  ι := (forgetBase T).map P.ι
  inl_ι := ((forgetBase T).map_comp _ _).symm.trans (congrArg (forgetBase T).map P.inl_ι)
  inr_ι := ((forgetBase T).map_comp _ _).symm.trans (congrArg (forgetBase T).map P.inr_ι)

include hT

/-- The pushout tensor of a left marked anodyne map and a monomorphism of simplicial sets is left
marked anodyne. -/
theorem leftMarkedAnodyneOver_pushoutObjObj (hi : leftMarkedAnodyneOver T i) [Mono j]
    (P : (tensor T).PushoutObjObj i j) : leftMarkedAnodyneOver T P.ι := by
  have := isLeftAdjoint_forgetBase hT
  exact leftMarkedAnodyne_pushoutObjObj hi ((cofibrations_iff _).2 ‹Mono j›) (forgetPushout P)

/-- The pushout tensor of a cofibration and a left anodyne map is left marked anodyne. -/
theorem leftMarkedAnodyneOver_pushoutObjObj' (hi : cofibrations T i)
    (hj : LeanFormalizations.Quasicategories.leftAnodyneExtensions j)
    (P : (tensor T).PushoutObjObj i j) : leftMarkedAnodyneOver T P.ι := by
  have := isLeftAdjoint_forgetBase hT
  exact leftMarkedAnodyne_pushoutObjObj' ((cofibrations_iff _).2 hi)
    (leftMarkedAnodyne_sharp_map j hj) (forgetPushout P)

end

/-- The tensor of a left marked anodyne map with a simplicial set is left marked anodyne. -/
theorem leftMarkedAnodyneOver_tensor {A B : MarkedOver T} {i : A ⟶ B}
    (hi : leftMarkedAnodyneOver T i) (K : SSet.{u}) :
    leftMarkedAnodyneOver T (((tensor T).map i).app K) :=
  leftMarkedAnodyne_whiskerRight hi (sharp.obj K)

/-- A left marked anodyne map in `MarkedOver T` is a cofibration. -/
theorem leftMarkedAnodyneOver_le_cofibrations : leftMarkedAnodyneOver T ≤ cofibrations T :=
  fun _ _ _ hi ↦ mono_hom_of_leftMarkedAnodyne hi

end HigherAlgebra.MarkedOver
