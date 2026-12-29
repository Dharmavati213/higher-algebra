module

public import HigherAlgebra.Quasicategory.MappingSpaceProduct
public import HigherAlgebra.Quasicategory.NerveFiber
import HigherAlgebra.Quasicategory.CocartesianFamilies
import HigherAlgebra.Quasicategory.CocartesianLifts
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter5.AccessibleProducts
import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
import HigherToposTheory.Chapter6.ProductConnectivity
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Comparing a fiber with a product of fibers

Let `p : X ⟶ N(C)` be a map from a quasicategory to the nerve of an ordinary category. A map
`F` from the fiber over `M` to the fiber over `N` is a transport along `f : M ⟶ N` if it is the end
of a homotopy over `f` that is a coCartesian edge at each object (`IsFiberTransport`).

Let `r j : N ⟶ R j` be a family of morphisms and `Φ` a map from the fiber over `N` to the product of
the fibers over the objects `R j` whose components are transports along the morphisms `r j`.

* If mapping spaces over the identity of `N` decompose along the morphisms `r j`, then `Φ` is a
  homotopy equivalence on mapping spaces.
* The map `Φ` is essentially surjective if and only if every family of objects over the objects
  `R j` consists of the targets of coCartesian lifts of the morphisms `r j` with a common source.
-/

@[expose] public section

open CategoryTheory HigherAlgebra.SimplicialSet HomotopicalAlgebra Limits MonoidalCategory
  Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (IsCocartesianEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse rightMappingSpace
  rightMappingSpaceMap rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {C : Type u} [SmallCategory C] {X : SSet.{u}}

/-- The mapping spaces of a product are the products of the mapping spaces of the factors. This
carries `rightMappingSpacePiIso` over to the model of mapping spaces used here. -/
private theorem isIso_lift_rightMappingSpaceMap_π {J : Type u} {Y : J → SSet.{u}}
    (x y : (∏ᶜ Y) _⦋0⦌) : IsIso (Pi.lift fun j ↦ rightMappingSpaceMap (Pi.π Y j) x y) := by
  have h : (Pi.lift fun j ↦ rightMappingSpaceMap (Pi.π Y j) x y) =
      (HigherToposTheory.rightMappingSpaceIso x y).inv ≫
        (HigherToposTheory.AccessibleProducts.rightMappingSpacePiIso x y).hom ≫
        Limits.Pi.map fun j ↦ (HigherToposTheory.rightMappingSpaceIso _ _).hom := by
    rw [Iso.eq_inv_comp]
    refine Pi.hom_ext _ _ fun j ↦ ?_
    simp [HigherToposTheory.AccessibleProducts.rightMappingSpacePiIso,
      HigherToposTheory.rightMappingSpaceIso_naturality]
  rw [h]
  infer_instance

/-- The map `F` between the fibers over `M` and `N` is a transport along `f`: there is a homotopy
over `f` from the inclusion of the first fiber to its composite with `F`, and it is a coCartesian
edge at each object. -/
def IsFiberTransport (p : X ⟶ nerve C) {M N : C} (f : M ⟶ N)
    (F : nerveFiber p M ⟶ nerveFiber p N) : Prop :=
  ∃ H : nerveFiber p M ⊗ Δ[1] ⟶ X,
    ι₀ ≫ H = nerveFiberι p M ∧ ι₁ ≫ H = F ≫ nerveFiberι p N ∧
    H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
    ∀ c : (nerveFiber p M) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)

variable {p : X ⟶ nerve C}

/-- A transport along `f` sends an object `y` to the target of a coCartesian lift of `f`. -/
theorem IsFiberTransport.exists_isCocartesianLift {M N : C} {f : M ⟶ N}
    {F : nerveFiber p M ⟶ nerveFiber p N} (h : IsFiberTransport p f F)
    (y : (nerveFiber p M) _⦋0⦌) :
    ∃ e : Edge ((nerveFiberι p M).app (op ⦋0⦌) y)
      ((nerveFiberι p N).app (op ⦋0⦌) (F.app (op ⦋0⦌) y)), IsCocartesianLift p e f := by
  obtain ⟨H, h₀, h₁, hp, hc⟩ := h
  obtain ⟨e, he⟩ := exists_edge_of_cylinder H h₀ h₁ y
  exact ⟨e, edgeOver_of_cylinder hp he, by rw [he]; exact hc y⟩

variable [X.Quasicategory]

variable {J : Type u} {N : C} {R : J → C} {r : ∀ j, N ⟶ R j}
  {Φ : nerveFiber p N ⟶ ∏ᶜ fun j ↦ nerveFiber p (R j)}

/-! ### Mapping spaces -/

/-- One factor of the comparison on mapping spaces. -/
private theorem exists_factor {M N : C} {f : M ⟶ N} {F : nerveFiber p M ⟶ nerveFiber p N}
    (h : IsFiberTransport p f F) (x y : (nerveFiber p M) _⦋0⦌) :
    ∃ e : Edge ((nerveFiberι p M).app (op ⦋0⦌) y)
        ((nerveFiberι p N).app (op ⦋0⦌) (F.app (op ⦋0⦌) y)), IsCocartesianLift p e f ∧
      ∃ g : rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y) ⟶
          (mappingSpaceOver p ((nerveFiberι p M).app (op ⦋0⦌) x)
            ((nerveFiberι p N).app (op ⦋0⦌) (F.app (op ⦋0⦌) y)) (𝟙 M ≫ f) : SSet.{u}),
        HasSimplicialHomotopyInverse g ∧ Nonempty (SSet.Homotopy
          (rightMappingSpaceMap F x y ≫ g ≫ (mappingSpaceOver p _ _ (𝟙 M ≫ f)).ι)
          (rightMappingSpaceMap (nerveFiberι p M) x y ≫ rightMappingSpacePostcompose _ e)) := by
  obtain ⟨H, h₀, h₁, hp, hc⟩ := h
  obtain ⟨e, he⟩ := exists_edge_of_cylinder H h₀ h₁ y
  exact ⟨e, ⟨edgeOver_of_cylinder hp he, by rw [he]; exact hc y⟩,
    exists_comparison_of_cocartesian_cylinder (IsPullback.of_hasPullback p _) F H h₀ h₁
      (by rw [Category.id_comp]; exact hp) hc x y e he⟩

/-- Let `D` identify `B` with a product and `l` identify `A` with `E`. A map `u` from `A` to `B` is
a homotopy equivalence if its components, followed by homotopy equivalences `g j`, are homotopic to
the components of a homotopy equivalence on `E`. -/
private theorem hasSimplicialHomotopyInverse_of_components {A B E : SSet.{u}}
    {Y Z : J → SSet.{u}} [A.KanComplex] [B.KanComplex] [E.KanComplex]
    (hY : ∀ j, (Y j).KanComplex) (hZ : ∀ j, (Z j).KanComplex)
    (u : A ⟶ B) (D : B ⟶ ∏ᶜ Y) [IsIso D] {g : ∀ j, Y j ⟶ Z j}
    (hg : ∀ j, HasSimplicialHomotopyInverse (g j)) (l : A ⟶ E) [IsIso l] {φ : E ⟶ ∏ᶜ Z}
    (hφ : HasSimplicialHomotopyInverse φ)
    (H : ∀ j, Nonempty (SSet.Homotopy ((u ≫ D ≫ Pi.π Y j) ≫ g j) ((l ≫ φ) ≫ Pi.π Z j))) :
    HasSimplicialHomotopyInverse u := by
  have := LeanFormalizations.Quasicategories.kanComplex_pi Y hY
  have := LeanFormalizations.Quasicategories.kanComplex_pi Z hZ
  have hG := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap g hg
  have K : Nonempty (SSet.Homotopy (u ≫ D ≫ Limits.Pi.map g) (l ≫ φ)) :=
    nonempty_homotopy_pi fun j ↦ by
      simpa only [Category.assoc, Limits.Pi.map_π] using H j
  have K' := (HigherToposTheory.toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 K
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan] at hφ hG ⊢
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at K'
  have : IsIso (toKanHomotopyCategory.map u ≫
      toKanHomotopyCategory.map D ≫
      toKanHomotopyCategory.map (Limits.Pi.map g)) :=
    K' ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map D
    ≫ toKanHomotopyCategory.map (Limits.Pi.map g))

/-- Let the components of `Φ` be transports along the morphisms `r j`. If mapping spaces over the
identity of `N` decompose along the morphisms `r j`, then `Φ` is a homotopy equivalence on mapping
spaces. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceMap_of_isFiberTransport
    (h₂ : ∀ x y : X _⦋0⦌, p.app (op ⦋0⦌) x = ComposableArrows.mk₀ N →
      p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N → ∀ (z : J → X _⦋0⦌) (e : ∀ j, Edge y (z j)),
        (∀ j, IsCocartesianLift p (e j) (r j)) → IsMappingSpaceProduct p r (𝟙 N) x y z e)
    (h : ∀ j, IsFiberTransport p (r j) (Φ ≫ Pi.π _ j)) (x y : (nerveFiber p N) _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceMap Φ x y) := by
  have kan {Y : SSet.{u}} [Y.Quasicategory] (a b : Y _⦋0⦌) : (rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  have : (∏ᶜ fun j ↦ nerveFiber p (R j)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  choose e he g hg hgh using fun j ↦ exists_factor (h j) x y
  obtain ⟨φ, hφ, hφi⟩ := h₂ _ _ (nerveFiber_over x) (nerveFiber_over y) _ e he
  obtain ⟨l, hl, hli⟩ := exists_isIso_mappingSpaceOver_nerveFiber x y
  let D := Pi.lift fun j ↦ rightMappingSpaceMap (Pi.π (fun j ↦ nerveFiber p (R j)) j)
    (Φ.app (op ⦋0⦌) x) (Φ.app (op ⦋0⦌) y)
  have : IsIso D := isIso_lift_rightMappingSpaceMap_π _ _
  have hD (j) : rightMappingSpaceMap Φ x y ≫ D ≫ Pi.π _ j =
      rightMappingSpaceMap (Φ ≫ Pi.π (fun j ↦ nerveFiber p (R j)) j) x y := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact congrArg (_ ≫ ·) (Limits.Pi.lift_comp_π _ j)
  refine hasSimplicialHomotopyInverse_of_components (fun j ↦ kan _ _)
    (fun j ↦ kanComplex_mappingSpaceOver _ _ _) _ D (g := g) hg l hφi fun j ↦
      nonempty_homotopy_of_comp_ι ?_
  have hlφ : ((l ≫ φ) ≫ Pi.π _ j) ≫ (mappingSpaceOver p _ _ (𝟙 N ≫ r j)).ι =
      rightMappingSpaceMap (nerveFiberι p N) x y ≫ rightMappingSpacePostcompose _ (e j) := by
    rw [← hl]
    simp only [Category.assoc]
    exact congrArg (l ≫ ·) (hφ j)
  rw [hD j, hlφ, Category.assoc]
  exact hgh j

/-! ### Objects -/

/-- Let the components of `Φ` be transports along the morphisms `r j`. Then `Φ` is essentially
surjective if and only if every family of objects over the objects `R j` consists of the targets of
coCartesian lifts of the morphisms `r j` with a common source over `N`. -/
theorem essSurj_mapHomotopyCategory_iff_of_isFiberTransport
    (h : ∀ j, IsFiberTransport p (r j) (Φ ≫ Pi.π _ j)) :
    (mapHomotopyCategory Φ).EssSurj ↔ ∀ z : J → X _⦋0⦌,
      (∀ j, p.app (op ⦋0⦌) (z j) = ComposableArrows.mk₀ (R j)) →
      ∃ (y : X _⦋0⦌) (e : ∀ j, Edge y (z j)), p.app (op ⦋0⦌) y = ComposableArrows.mk₀ N ∧
        ∀ j, IsCocartesianLift p (e j) (r j) := by
  have ip : InnerFibration p := (HigherToposTheory.innerFibration_nerve_iff_quasicategory p).2 ‹_›
  have qP : (∏ᶜ fun j ↦ nerveFiber p (R j)).Quasicategory :=
    HigherToposTheory.quasicategory_pi_of_factors fun _ ↦ inferInstance
  constructor
  · intro hΦ z hz
    choose v hv using fun j ↦ exists_nerveFiber_vertex (hz j)
    obtain rfl : (fun j ↦ (nerveFiberι p (R j)).app (op ⦋0⦌) (v j)) = z := funext hv
    obtain ⟨w, hw⟩ := HigherToposTheory.exists_pi_simplex v
    obtain ⟨y, ⟨I⟩⟩ : ∃ y : (nerveFiber p N) _⦋0⦌,
        Nonempty (HomotopyCategory.mk (Φ.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk w) :=
      ⟨HomotopyCategory.objEquiv ((mapHomotopyCategory Φ).objPreimage (HomotopyCategory.mk w)),
        ⟨(mapHomotopyCategory Φ).objObjPreimageIso (HomotopyCategory.mk w)⟩⟩
    obtain ⟨E, hE⟩ : ∃ E : Edge (Φ.app (op ⦋0⦌) y) w, HomotopyCategory.homMk E = I.hom :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom I.hom
    have : IsIso (HomotopyCategory.homMk E) := hE.symm ▸ inferInstance
    obtain ⟨K⟩ := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct E).1 inferInstance
    have key (j) : ∃ e : Edge ((nerveFiberι p N).app (op ⦋0⦌) y)
        ((nerveFiberι p (R j)).app (op ⦋0⦌) (v j)), IsCocartesianLift p e (r j) := by
      obtain ⟨d, hd, hdc⟩ := (h j).exists_isCocartesianLift y
      rw [← hw j]
      let k := (E.map (Pi.π (fun j ↦ nerveFiber p (R j)) j)).map (nerveFiberι p (R j))
      have hk : EdgeOver p k (𝟙 _) := edgeOver_map_nerveFiberι _
      have hkc : IsCocartesianEdge p (SSet.yonedaEquiv.symm k.edge) :=
        (HigherToposTheory.isCocartesianEdge_iff_shared _ _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _
            ⟨((K.map _).map (nerveFiberι p (R j))).ofEq
              (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm⟩)
      obtain ⟨⟨c, hc⟩⟩ := Truncated.Quasicategory₂.fill21 d.toTruncated
        (Edge.toTruncated
          (x₀ := ((Φ ≫ Pi.π _ j) ≫ nerveFiberι p (R j)).app (op ⦋0⦌) y) k)
      let τ := Edge.CompStruct.ofTruncated hc
      exact ⟨Edge.ofTruncated c, Category.comp_id (r j) ▸ hd.comp τ hk,
        (isCocartesianEdge_iff_of_compStruct τ hdc).1 hkc⟩
    choose e he using key
    exact ⟨_, e, nerveFiber_over y, he⟩
  · refine fun h₃ ↦ ⟨fun V ↦ ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, HomotopyCategory.mk w = V := ⟨HomotopyCategory.objEquiv V, rfl⟩
    obtain ⟨y₀, e, hy, he⟩ := h₃ (fun j ↦ (nerveFiberι p (R j)).app (op ⦋0⦌)
      ((Pi.π (fun j ↦ nerveFiber p (R j)) j).app (op ⦋0⦌) w)) fun j ↦ nerveFiber_over _
    obtain ⟨y, rfl⟩ := exists_nerveFiber_vertex hy
    refine ⟨HomotopyCategory.mk y, ?_⟩
    refine HigherToposTheory.AccessibleProducts.homotopyCategory_pi_iso_of_factors
      (fun _ ↦ inferInstance) (x := Φ.app (op ⦋0⦌) y) (y := w) fun j ↦ ?_
    obtain ⟨d, hd⟩ := (h j).exists_isCocartesianLift y
    obtain ⟨k, -, ⟨τ⟩, hk⟩ := hd.exists_invStruct (he j)
    obtain ⟨l, hl⟩ := exists_nerveFiber_edge (a := (Pi.π (fun j ↦ nerveFiber p (R j)) j).app
      (op ⦋0⦌) (Φ.app (op ⦋0⦌) y)) k hk
    have := (HigherToposTheory.isIso_homMk_iff_nonempty_invStruct l).2
      (nonempty_invStruct_of_nerveFiber_edge l (by
        rw [hl]
        exact (isCocartesianEdge_iff_of_compStruct τ hd.2).2 (he j).2))
    exact ⟨asIso (HomotopyCategory.homMk l)⟩

end HigherAlgebra.Quasicategory
