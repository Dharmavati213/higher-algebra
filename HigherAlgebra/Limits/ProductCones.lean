module

public import HigherAlgebra.Quasicategory.DiscreteCone
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherAlgebra.Quasicategory.DiscreteRelativeLimit
import HigherAlgebra.Quasicategory.MappingSpaceProductComposition
import HigherAlgebra.Quasicategory.MappingSpaceProductSigma
import HigherAlgebra.Quasicategory.RelativeLimit
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Product cones and the homotopy category

Let `D` be a quasicategory. A family of edges `e j : x ⟶ z j` exhibits `x` as a product of the
objects `z j` if the cone on a discrete diagram with these edges as its legs is a limit diagram. We
show that this depends only on the morphisms of the homotopy category given by the edges, and
collect the usual rules: a product of products is a product, legs that are themselves products can
be cancelled, the index set can be changed along a bijection, and a family with one member exhibits
a product if and only if its member is an equivalence.

## Main definitions

* `IsProductCone x e`: the edges `e j` with source `x` are the legs of a product diagram.
* `ExhibitsProduct φ`: the morphisms `φ j : X ⟶ Z j` of the homotopy category are given by the
  legs of a product diagram.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory (AdmitsFiniteProducts IsProductDiagram PreservesFiniteProductDiagrams
  simplicialLeftCone simplicialLeftConeDiagram simplicialLeftConePoint)
open HigherToposTheory.PointwiseKanExtension (IsRelativeLimitDiagram)
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  HasSimplicialHomotopyInverse isIso_toKanHomotopyCategory_map_iff_of_kan kanComplex_pi
  toKanHomotopyCategory)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk mk objEquiv)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

variable {D : SSet.{u}} {J : Type u}

/-- The edges `e j`, whose sources are `x`, are the legs of a product diagram. -/
@[expose] def IsProductCone (x : D _⦋0⦌) (e : J → ((Δ[1] : SSet.{u}) ⟶ D)) : Prop :=
  ∃ g : simplicialLeftCone (nerve (Discrete J)) ⟶ D,
    simplicialLeftConePoint.app _ ≫ g = SSet.const x ∧ (∀ j, discreteConeLeg j ≫ g = e j) ∧
      IsProductDiagram g

/-- The morphisms `φ j : X ⟶ Z j` of the homotopy category are given by the legs of a product
diagram. -/
@[expose] def ExhibitsProduct {X : D.HomotopyCategory} {Z : J → D.HomotopyCategory}
    (φ : ∀ j, X ⟶ Z j) : Prop :=
  ∃ e : ∀ j, Edge (objEquiv X) (objEquiv (Z j)), (∀ j, homMk (e j) = φ j) ∧
    IsProductCone (objEquiv X) fun j ↦ SSet.yonedaEquiv.symm (e j).edge

/-! ### Comparison with mapping spaces -/

/-- The map to the nerve of the category with one object. -/
private noncomputable def toUnit (D : SSet.{u}) : D ⟶ nerve (Discrete PUnit.{u + 1}) :=
  SSet.const (ComposableArrows.mk₀ (Discrete.mk PUnit.unit))

private theorem eq_mk (s : (nerve (Discrete PUnit.{u + 1})) _⦋0⦌) :
    s = ComposableArrows.mk₀ (Discrete.mk PUnit.unit) :=
  ComposableArrows.ext₀ (Subsingleton.elim (α := Discrete PUnit) _ _)

private theorem hom_ext_unit {K : SSet.{u}} (f g : K ⟶ nerve (Discrete PUnit.{u + 1})) :
    f = g := by
  ext n x

private theorem edgeOver_unit {x y : D _⦋0⦌} (e : Edge x y) {M N : Discrete PUnit.{u + 1}}
    (f : M ⟶ N) : EdgeOver (toUnit D) e f :=
  CategoryTheory.Functor.ext fun _ ↦ Subsingleton.elim (α := Discrete PUnit) _ _

variable [D.Quasicategory]

private theorem isRelativeLimitDiagram_toUnit_iff {K : SSet.{u}}
    (c : simplicialLeftCone K ⟶ D) :
    IsRelativeLimitDiagram (toUnit D) c ↔ HigherToposTheory.IsLimitDiagram c := by
  rw [← HigherToposTheory.isRelativeLimitDiagram_terminal_iff]
  have hu : IsTerminal (nerve (Discrete PUnit.{u + 1})) :=
    IsTerminal.ofUniqueHom (fun X ↦ toUnit X) fun _ _ ↦ hom_ext_unit _ _
  let i : nerve (Discrete PUnit.{u + 1}) ≅ ⊤_ SSet.{u} := hu.uniqueUpToIso terminalIsTerminal
  have : InnerFibration (toUnit D) :=
    (HigherToposTheory.innerFibration_nerve_iff_quasicategory (toUnit D)).2 ‹_›
  have h₁ : IsPullback (𝟙 D) (toUnit D) (terminal.from D) i.hom :=
    IsPullback.of_horiz_isIso ⟨Subsingleton.elim _ _⟩
  have h₂ : IsPullback (𝟙 D) (terminal.from D) (toUnit D) i.inv :=
    IsPullback.of_horiz_isIso ⟨hom_ext_unit _ _⟩
  have : InnerFibration (terminal.from D) := inferInstance
  refine ⟨fun h ↦ isRelativeLimitDiagram_of_isPullback h₂ ?_,
    fun h ↦ isRelativeLimitDiagram_of_isPullback h₁ ?_⟩ <;> rwa [Category.comp_id]

/-- The decomposition of the mapping spaces of `D` along the edges `e j`. -/
private abbrev Decomposes {x : D _⦋0⦌} {z : J → D _⦋0⦌} (e : ∀ j, Edge x (z j)) : Prop :=
  ∀ w : D _⦋0⦌, IsMappingSpaceProduct (toUnit D) (fun _ : J ↦ 𝟙 (Discrete.mk PUnit.unit))
    (𝟙 (Discrete.mk PUnit.unit)) w x z e

private theorem isProductCone_iff {x : D _⦋0⦌} {z : J → D _⦋0⦌} (e : ∀ j, Edge x (z j)) :
    IsProductCone x (fun j ↦ SSet.yonedaEquiv.symm (e j).edge) ↔ Decomposes e := by
  have key {c : simplicialLeftCone (nerve (Discrete J)) ⟶ D}
      (hc : simplicialLeftConePoint.app (nerve (Discrete J)) ≫ c = SSet.const x)
      (he : ∀ j, discreteConeLeg j ≫ c = SSet.yonedaEquiv.symm (e j).edge) :
      IsProductDiagram c ↔ Decomposes e := by
    refine (isRelativeLimitDiagram_toUnit_iff c).symm.trans
      ((isRelativeLimitDiagram_iff_isMappingSpaceProduct hc he (fun j ↦ edgeOver_unit _ _)
        (eq_mk _)).trans ⟨fun h w ↦ h w _ _ (eq_mk _), fun h w M f _ ↦ ?_⟩)
    obtain rfl : M = Discrete.mk PUnit.unit := Subsingleton.elim (α := Discrete PUnit) _ _
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact h w
  constructor
  · rintro ⟨c, hc, he, h⟩
    exact (key hc he).1 h
  · intro h
    obtain ⟨c, ⟨hc, he⟩, -⟩ := existsUnique_discreteCone x
      (fun j ↦ SSet.yonedaEquiv.symm (e j).edge)
      fun j ↦ (e j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
    exact ⟨c, hc, he, (key hc he).2 h⟩

private theorem Decomposes.of_homMk_eq {x : D _⦋0⦌} {z : J → D _⦋0⦌} {e e' : ∀ j, Edge x (z j)}
    (h : Decomposes e) (he : ∀ j, homMk (e j) = homMk (e' j)) : Decomposes e' := fun w ↦
  (h w).of_invStruct (fun _ ↦ edgeOver_unit _ _) (fun _ ↦ edgeOver_unit _ _)
    (fun j ↦ Edge.InvStruct.invStructId (z j)) (fun _ ↦ edgeOver_unit _ _)
    fun j ↦ (compStruct_of_homMk_comp_eq
      (by rw [HomotopyCategory.homMk_id, Category.comp_id, he])).some

/-- The only object of the category with one object. -/
private abbrev pt : Discrete PUnit.{u + 1} := Discrete.mk PUnit.unit

private theorem Decomposes.of_mappingSpaces {x w : D _⦋0⦌} {z : J → D _⦋0⦌}
    {e : ∀ j, Edge x (z j)} (r : ∀ _ : J, pt.{u} ⟶ pt.{u}) (f : pt.{u} ⟶ pt.{u})
    (h : IsMappingSpaceProduct (toUnit D) r f w x z e) :
    IsMappingSpaceProduct (toUnit D) (fun _ ↦ 𝟙 pt) (𝟙 pt) w x z e := by
  obtain rfl : r = fun _ ↦ 𝟙 pt := funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : f = 𝟙 pt := Subsingleton.elim _ _
  exact h

private theorem Decomposes.mappingSpaces {x w : D _⦋0⦌} {z : J → D _⦋0⦌}
    {e : ∀ j, Edge x (z j)} (h : Decomposes e) (r : ∀ _ : J, pt.{u} ⟶ pt.{u})
    (f : pt.{u} ⟶ pt.{u}) : IsMappingSpaceProduct (toUnit D) r f w x z e := by
  obtain rfl : r = fun _ ↦ 𝟙 pt := funext fun _ ↦ Subsingleton.elim _ _
  obtain rfl : f = 𝟙 pt := Subsingleton.elim _ _
  exact h w

private theorem Decomposes.sigma {x : D _⦋0⦌} {z : J → D _⦋0⦌} {e : ∀ j, Edge x (z j)}
    {L : J → Type u} {w : ∀ j, L j → D _⦋0⦌} {d : ∀ j l, Edge (z j) (w j l)}
    {c : ∀ j l, Edge x (w j l)} (h : Decomposes e) (h' : ∀ j, Decomposes (d j))
    (τ : ∀ j l, Edge.CompStruct (e j) (d j l) (c j l)) :
    Decomposes fun s : Σ j, L j ↦ c s.1 s.2 := fun v ↦
  Decomposes.of_mappingSpaces _ _ (IsMappingSpaceProduct.sigma (r := fun _ ↦ 𝟙 pt)
    (t := fun _ _ ↦ 𝟙 pt) (f := 𝟙 pt)
    (h v) (fun j ↦ (h' j).mappingSpaces _ _) (fun _ ↦ edgeOver_unit _ _)
    (fun _ _ ↦ edgeOver_unit _ _) τ)

private theorem Decomposes.of_sigma {x : D _⦋0⦌} {z : J → D _⦋0⦌} {e : ∀ j, Edge x (z j)}
    {L : J → Type u} {w : ∀ j, L j → D _⦋0⦌} {d : ∀ j l, Edge (z j) (w j l)}
    {c : ∀ j l, Edge x (w j l)} (h : Decomposes fun s : Σ j, L j ↦ c s.1 s.2)
    (h' : ∀ j, Decomposes (d j)) (τ : ∀ j l, Edge.CompStruct (e j) (d j l) (c j l)) :
    Decomposes e := fun _ ↦
  IsMappingSpaceProduct.of_sigma (r := fun _ ↦ 𝟙 pt) (t := fun _ _ ↦ 𝟙 pt) (f := 𝟙 pt)
    (h.mappingSpaces _ _) (fun j ↦ (h' j).mappingSpaces _ _) (fun _ ↦ edgeOver_unit _ _)
    (fun _ _ ↦ edgeOver_unit _ _) τ

private theorem Decomposes.of_unique [Unique J] {x : D _⦋0⦌} {z : J → D _⦋0⦌}
    {e : ∀ j, Edge x (z j)} (he : (e default).InvStruct) : Decomposes e := by
  intro w
  rw [isMappingSpaceProduct_iff fun _ ↦ edgeOver_unit _ _]
  let A (j : J) : SSet.{u} := mappingSpaceOver (toUnit D) w (z j) (𝟙 pt ≫ 𝟙 pt)
  have hA (j) : (A j).KanComplex := kanComplex_mappingSpaceOver w (z j) _
  have : (∏ᶜ A).KanComplex := kanComplex_pi _ fun _ ↦ inferInstance
  have h := hasSimplicialHomotopyInverse_mappingSpaceOverPostcompose (p := toUnit D) w he
    (𝟙 pt) (edgeOver_unit _ _)
  let F : (mappingSpaceOver (toUnit D) w x (𝟙 pt) : SSet.{u}) ⟶ ∏ᶜ A :=
    Pi.lift fun j ↦ mappingSpaceOverPostcompose w (e j) (edgeOver_unit _ _) rfl
  have hF : F ≫ Pi.π A default =
      mappingSpaceOverPostcompose w (e default) (edgeOver_unit _ _) rfl := by
    simp [F]
  change HasSimplicialHomotopyInverse F
  have : IsIso (Pi.π A default) := by
    rw [← productUniqueIso_hom]
    infer_instance
  have h' : HasSimplicialHomotopyInverse (F ≫ Pi.π A default) := by
    rw [hF]
    exact h
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h' ⊢
  rw [Functor.map_comp] at h'
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map (Pi.π A default))

/-- A family of edges is a product cone if and only if its classes in the homotopy category exhibit
a product. In particular the property depends only on these classes. -/
theorem isProductCone_iff_exhibitsProduct {x : D _⦋0⦌} {z : J → D _⦋0⦌} (e : ∀ j, Edge x (z j)) :
    IsProductCone x (fun j ↦ SSet.yonedaEquiv.symm (e j).edge) ↔
      ExhibitsProduct fun j ↦ homMk (e j) := by
  refine ⟨fun h ↦ ⟨e, fun _ ↦ rfl, h⟩, fun ⟨e', he', h⟩ ↦ ?_⟩
  exact (isProductCone_iff e).2 (((isProductCone_iff e').1 h).of_homMk_eq he')

private theorem exhibitsProduct_iff {X : D.HomotopyCategory} {Z : J → D.HomotopyCategory}
    {φ : ∀ j, X ⟶ Z j} (e : ∀ j, Edge (objEquiv X) (objEquiv (Z j))) (he : ∀ j, homMk (e j) = φ j) :
    ExhibitsProduct φ ↔ Decomposes e := by
  obtain rfl : (fun j ↦ homMk (e j)) = φ := funext he
  exact (isProductCone_iff_exhibitsProduct e).symm.trans (isProductCone_iff e)

private theorem nonempty_compStruct {X Y Z : D.HomotopyCategory} {f : X ⟶ Y} {g : Y ⟶ Z}
    {e : Edge (objEquiv X) (objEquiv Y)} {d : Edge (objEquiv Y) (objEquiv Z)}
    {c : Edge (objEquiv X) (objEquiv Z)} (he : homMk e = f) (hd : homMk d = g)
    (hc : homMk c = f ≫ g) : Nonempty (Edge.CompStruct e d c) := by
  subst he hd
  exact compStruct_of_homMk_comp_eq hc.symm

/-! ### Rules for products -/

namespace ExhibitsProduct

variable {X Y : D.HomotopyCategory} {Z : J → D.HomotopyCategory} {φ : ∀ j, X ⟶ Z j}

/-- A product of products is a product. -/
theorem sigma (h : ExhibitsProduct φ) {L : J → Type u} {T : ∀ j, L j → D.HomotopyCategory}
    {ψ : ∀ j l, Z j ⟶ T j l} (h' : ∀ j, ExhibitsProduct (ψ j)) :
    ExhibitsProduct fun s : Σ j, L j ↦ φ s.1 ≫ ψ s.1 s.2 := by
  choose e he using fun j ↦ exists_edge_of_homotopyCategory_hom (φ j)
  choose d hd using fun j l ↦ exists_edge_of_homotopyCategory_hom (ψ j l)
  choose c hc using fun j l ↦ exists_edge_of_homotopyCategory_hom (φ j ≫ ψ j l)
  refine (exhibitsProduct_iff (fun s : Σ j, L j ↦ c s.1 s.2) fun s ↦ hc s.1 s.2).2 ?_
  have τ (j l) := (nonempty_compStruct (he j) (hd j l) (hc j l)).some
  exact ((exhibitsProduct_iff e he).1 h).sigma
    (fun j ↦ (exhibitsProduct_iff (d j) (hd j)).1 (h' j)) τ

/-- Suppose that each `Z j` is the product of objects `T j l`. If `X` is the product of all `T j l`
along the composites, then `X` is the product of the objects `Z j`. -/
theorem of_sigma {L : J → Type u} {T : ∀ j, L j → D.HomotopyCategory}
    {ψ : ∀ j l, Z j ⟶ T j l} (h' : ∀ j, ExhibitsProduct (ψ j))
    (h : ExhibitsProduct fun s : Σ j, L j ↦ φ s.1 ≫ ψ s.1 s.2) : ExhibitsProduct φ := by
  choose e he using fun j ↦ exists_edge_of_homotopyCategory_hom (φ j)
  choose d hd using fun j l ↦ exists_edge_of_homotopyCategory_hom (ψ j l)
  choose c hc using fun j l ↦ exists_edge_of_homotopyCategory_hom (φ j ≫ ψ j l)
  refine (exhibitsProduct_iff e he).2 ?_
  have τ (j l) := (nonempty_compStruct (he j) (hd j l) (hc j l)).some
  exact ((exhibitsProduct_iff (fun s : Σ j, L j ↦ c s.1 s.2) fun s ↦ hc s.1 s.2).1 h).of_sigma
    (fun j ↦ (exhibitsProduct_iff (d j) (hd j)).1 (h' j)) τ

/-- The index set of a product can be replaced along a bijection. -/
theorem equiv_comp_iff {J' : Type u} (ε : J' ≃ J) :
    ExhibitsProduct (fun j ↦ φ (ε j)) ↔ ExhibitsProduct φ := by
  have key {J J' : Type u} (ε : J' ≃ J) {Z : J → D.HomotopyCategory} {φ : ∀ j, X ⟶ Z j}
      (h : ExhibitsProduct fun j ↦ φ (ε j)) : ExhibitsProduct φ := by
    choose e he using fun j ↦ exists_edge_of_homotopyCategory_hom (φ j)
    exact (exhibitsProduct_iff e he).2 fun w ↦
      .of_equiv ε ((exhibitsProduct_iff (fun j ↦ e (ε j)) fun j ↦ he (ε j)).1 h w)
  refine ⟨key ε, fun h ↦ key ε.symm ?_⟩
  have h₁ {f : J → J} (hf : id = f) : ExhibitsProduct fun j ↦ φ (f j) := by
    subst hf
    exact h
  exact h₁ (funext fun j ↦ (ε.apply_symm_apply j).symm)

/-- An endomorphism of the interval which fixes both vertices is the identity. -/
private theorem eq_id_of_δ {f : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
    (h₁ : stdSimplex.δ 1 ≫ f = stdSimplex.δ 1) (h₀ : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0) :
    f = 𝟙 _ := by
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective f
  have h₁' : SimplexCategory.δ 1 ≫ g = SimplexCategory.δ 1 :=
    SSet.stdSimplex.map_injective ((Functor.map_comp _ _ _).trans h₁)
  have h₀' : SimplexCategory.δ 0 ≫ g = SimplexCategory.δ 0 :=
    SSet.stdSimplex.map_injective ((Functor.map_comp _ _ _).trans h₀)
  obtain rfl : g = 𝟙 _ := by
    ext i : 3
    fin_cases i
    · exact ConcreteCategory.congr_hom h₁' (0 : Fin 1)
    · exact ConcreteCategory.congr_hom h₀' (0 : Fin 1)
  exact CategoryTheory.Functor.map_id _ _

private theorem inv_eq_inv_of_comp_eq {K P Q : SSet.{u}} {l : P ⟶ K} {r : Q ⟶ K}
    (a b : K ≅ Δ[1]) {p : Δ[0] ⟶ P} {q : Δ[0] ⟶ Q}
    (h₁ : p ≫ l ≫ a.hom = stdSimplex.δ 1) (h₁' : p ≫ l ≫ b.hom = stdSimplex.δ 1)
    (h₀ : q ≫ r ≫ a.hom = stdSimplex.δ 0) (h₀' : q ≫ r ≫ b.hom = stdSimplex.δ 0) :
    a.inv = b.inv := by
  have h : a.inv ≫ b.hom = 𝟙 _ := by
    refine eq_id_of_δ ?_ ?_
    · nth_rw 1 [← h₁]
      simpa using h₁'
    · nth_rw 1 [← h₀]
      simpa using h₀'
  rw [← Category.comp_id a.inv, ← b.hom_inv_id, ← Category.assoc, h, Category.id_comp]

private theorem joinStdIso_inv_eq :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      (HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv := by
  have h₁ : SSet.stdSimplex.{u}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) = stdSimplex.δ 1 :=
    congrArg SSet.stdSimplex.map (by decide)
  have h₀ : SSet.stdSimplex.{u}.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) = stdSimplex.δ 0 :=
    congrArg SSet.stdSimplex.map (by decide)
  exact inv_eq_inv_of_comp_eq _ _
    ((Category.id_comp _).trans
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans h₁))
    ((Category.id_comp _).trans ((HigherToposTheory.simplicialJoinStdIso_inl 0 0).trans h₁))
    ((Category.id_comp _).trans
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans h₀))
    ((Category.id_comp _).trans ((HigherToposTheory.simplicialJoinStdIso_inr 0 0).trans h₀))

omit [D.Quasicategory] in
private theorem nonempty_isLimit_of_edge_eq {x x' : D _⦋0⦌} {z z' : J → D _⦋0⦌}
    {e : ∀ j, Edge x (z j)} {e' : ∀ j, Edge x' (z' j)} (hx : x = x')
    (h : ∀ j, (e j).edge = (e' j).edge)
    (H : Nonempty (IsLimit (Fan.mk (mk x') fun j ↦ homMk (e' j)))) :
    Nonempty (IsLimit (Fan.mk (mk x) fun j ↦ homMk (e j))) := by
  subst hx
  obtain rfl : z = z' := funext fun j ↦
    (e j).tgt_eq.symm.trans ((congrArg _ (h j)).trans (e' j).tgt_eq)
  obtain rfl : e = e' := funext fun j ↦ Edge.ext (h j)
  exact H

/-- A product in the sense of quasicategories is a product in the homotopy category. -/
theorem nonempty_isLimit (h : ExhibitsProduct φ) : Nonempty (IsLimit (Fan.mk X φ)) := by
  obtain ⟨e, he, g, hg, hl, h⟩ := h
  have H := HigherToposTheory.IsProductDiagram.nonempty_isLimit_fan h
  obtain rfl : (fun j ↦ homMk (e j)) = φ := funext he
  refine nonempty_isLimit_of_edge_eq (e := e) ?_ (fun j ↦ ?_) H
  · change _ = SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g)
    rw [hg, SSet.yonedaEquiv_const]
  · refine Eq.trans ?_ (HigherToposTheory.limitConeLeg_edge _ _).symm
    have h' : (e j).edge = SSet.yonedaEquiv (discreteConeLeg j ≫ g) := by
      rw [hl, Equiv.apply_symm_apply]
    refine h'.trans (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans ?_))
    exact congrArg (· ≫ _) joinStdIso_inv_eq

/-- A family with one member exhibits a product if and only if its member is an isomorphism of the
homotopy category. -/
theorem unique_iff [Unique J] : ExhibitsProduct φ ↔ IsIso (φ default) := by
  constructor
  · intro h
    obtain ⟨H⟩ := h.nonempty_isLimit
    refine ⟨H.lift (Fan.mk (Z default) fun j ↦ eqToHom (by rw [Unique.eq_default j])), ?_, ?_⟩
    · refine H.hom_ext fun ⟨j⟩ ↦ ?_
      obtain rfl := Unique.eq_default j
      exact (Category.assoc _ _ _).trans
        ((congrArg (φ default ≫ ·) ((H.fac _ ⟨default⟩).trans rfl)).trans (by simp))
    · exact (H.fac _ ⟨default⟩).trans (by simp)
  · intro h
    choose e he using fun j ↦ exists_edge_of_homotopyCategory_hom (φ j)
    refine (exhibitsProduct_iff e he).2 (Decomposes.of_unique ?_)
    refine ((HigherToposTheory.isIso_homMk_iff_nonempty_invStruct _).1 ?_).some
    rw [he]
    exact h

/-- Isomorphic objects with compatible legs are products of the same objects. -/
theorem of_iso (h : ExhibitsProduct φ) {Z' : J → D.HomotopyCategory} {φ' : ∀ j, Y ⟶ Z' j}
    (i : Y ≅ X) (k : ∀ j, Z j ≅ Z' j) (hk : ∀ j, φ' j = i.hom ≫ φ j ≫ (k j).hom) :
    ExhibitsProduct φ' := by
  have h₁ : ExhibitsProduct fun _ : PUnit.{u + 1} ↦ i.hom := unique_iff.2 inferInstance
  have h₂ := h₁.sigma fun _ ↦ h.sigma fun j ↦
    (unique_iff (J := PUnit.{u + 1}) (φ := fun _ ↦ (k j).hom)).2 inferInstance
  obtain rfl : (fun j ↦ i.hom ≫ φ j ≫ (k j).hom) = φ' := (funext hk).symm
  exact (equiv_comp_iff (φ := fun j ↦ i.hom ≫ φ j ≫ (k j).hom)
    ((Equiv.punitProd _).trans (Equiv.prodPUnit J) |> (Equiv.sigmaEquivProd _ _).trans |>
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.sigmaEquivProd _ _).trans)).1 h₂

omit [D.Quasicategory] in
/-- An empty family exhibits its source as a product if and only if the source is final. -/
theorem empty_iff [IsEmpty J] : ExhibitsProduct φ ↔ IsFinal D (objEquiv X) := by
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  have hK : IsInitial (nerve (Discrete J)) :=
    IsInitial.ofUniqueHom (fun Y ↦ H.desc (Cofan.mk Y fun j ↦ isEmptyElim j))
      fun _ _ ↦ H.hom_ext fun ⟨j⟩ ↦ isEmptyElim j
  constructor
  · rintro ⟨e, -, g, hg, -, h⟩
    have h' := (HigherToposTheory.isLimitDiagram_iff_isFinal_of_isInitial hK g).1 h
    change IsFinal D (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g)) at h'
    rwa [hg, SSet.yonedaEquiv_const] at h'
  · intro h
    obtain ⟨g, ⟨hg, -⟩, -⟩ := existsUnique_discreteCone (J := J) (objEquiv X)
      (fun j ↦ isEmptyElim j) fun j ↦ isEmptyElim j
    refine ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j, g, hg, fun j ↦ isEmptyElim j,
      (HigherToposTheory.isLimitDiagram_iff_isFinal_of_isInitial hK g).2 ?_⟩
    change IsFinal D (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g))
    rwa [hg, SSet.yonedaEquiv_const]

/-- Final factors of a product can be left out. The factors that remain are indexed by an injective
map `ε`. -/
theorem comp_iff_of_isFinal {J' : Type u} {ε : J' → J} (hε : Function.Injective ε)
    (h : ∀ j, j ∉ Set.range ε → IsFinal D (objEquiv (Z j))) :
    ExhibitsProduct (fun j ↦ φ (ε j)) ↔ ExhibitsProduct φ := by
  have h₁ (j : J) : ExhibitsProduct fun _ : {l // ε l = j} ↦ 𝟙 (Z j) := by
    by_cases hj : j ∈ Set.range ε
    · obtain ⟨l, hl⟩ := hj
      let : Unique {l // ε l = j} := ⟨⟨⟨l, hl⟩⟩, fun l' ↦ Subtype.ext (hε (l'.2.trans hl.symm))⟩
      exact unique_iff.2 inferInstance
    · have : IsEmpty {l // ε l = j} := ⟨fun l ↦ hj ⟨l.1, l.2⟩⟩
      exact empty_iff.2 (h j hj)
  have h₂ : ExhibitsProduct (fun j ↦ φ (ε j)) ↔
      ExhibitsProduct fun s : Σ j, {l // ε l = j} ↦ φ s.1 ≫ 𝟙 (Z s.1) := by
    refine Iff.trans ?_ (equiv_comp_iff (φ := fun s : Σ j, {l // ε l = j} ↦ φ s.1 ≫ 𝟙 (Z s.1))
      (Equiv.sigmaFiberEquiv ε).symm)
    exact iff_of_eq (congrArg ExhibitsProduct (funext fun j ↦ (Category.comp_id (φ (ε j))).symm))
  exact h₂.trans ⟨of_sigma h₁, fun h ↦ h.sigma h₁⟩

/-- Two products of the same objects are isomorphic, compatibly with their legs. -/
theorem exists_iso (h : ExhibitsProduct φ) {φ' : ∀ j, Y ⟶ Z j} (h' : ExhibitsProduct φ') :
    ∃ i : X ≅ Y, ∀ j, i.hom ≫ φ' j = φ j := by
  obtain ⟨h₁⟩ := h.nonempty_isLimit
  obtain ⟨h₂⟩ := h'.nonempty_isLimit
  exact ⟨h₁.conePointUniqueUpToIso h₂, fun j ↦ h₁.conePointUniqueUpToIso_hom_comp h₂ ⟨j⟩⟩

/-- A morphism between two products which is an isomorphism on all factors is an isomorphism. -/
theorem isIso_of_comp (h : ExhibitsProduct φ) {Z' : J → D.HomotopyCategory} {φ' : ∀ j, Y ⟶ Z' j}
    (h' : ExhibitsProduct φ') (f : X ⟶ Y) (k : ∀ j, Z j ⟶ Z' j) [∀ j, IsIso (k j)]
    (hf : ∀ j, f ≫ φ' j = φ j ≫ k j) : IsIso f := by
  obtain ⟨i, hi⟩ := (h.of_iso (φ' := fun j ↦ φ j ≫ k j) (Iso.refl _) (fun j ↦ asIso (k j))
    (by simp)).exists_iso h'
  obtain ⟨H⟩ := h'.nonempty_isLimit
  obtain rfl : i.hom = f := H.hom_ext fun ⟨j⟩ ↦ (hi j).trans (hf j).symm
  infer_instance

end ExhibitsProduct

omit [D.Quasicategory] in
/-- The legs of a cone on a discrete diagram, as edges with a common source. -/
theorem exists_edges_discreteCone (g : simplicialLeftCone (nerve (Discrete J)) ⟶ D) :
    ∃ (x : D _⦋0⦌) (z : J → D _⦋0⦌) (e : ∀ j, Edge x (z j)),
      simplicialLeftConePoint.app _ ≫ g = SSet.const x ∧
      (∀ j, discreteConeLeg j ≫ g = SSet.yonedaEquiv.symm (e j).edge) ∧
      ∀ j, discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ g =
        SSet.yonedaEquiv.symm (z j) := by
  refine ⟨SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ g),
    fun j ↦ SSet.yonedaEquiv (discreteVertex j ≫ simplicialLeftConeDiagram.app _ ≫ g),
    fun j ↦ Edge.mk (SSet.yonedaEquiv (discreteConeLeg j ≫ g)) ?_ ?_,
    ?_, fun j ↦ (Equiv.symm_apply_apply _ _).symm, fun j ↦ (Equiv.symm_apply_apply _ _).symm⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_discreteConeLeg]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_discreteConeLeg,
      Category.assoc]
    rfl
  · rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- A cone on a discrete diagram is a product diagram if and only if its legs exhibit a product. -/
theorem isProductDiagram_iff_exhibitsProduct {g : simplicialLeftCone (nerve (Discrete J)) ⟶ D}
    {x : D _⦋0⦌} {z : J → D _⦋0⦌} {e : ∀ j, Edge x (z j)}
    (hg : simplicialLeftConePoint.app _ ≫ g = SSet.const x)
    (he : ∀ j, discreteConeLeg j ≫ g = SSet.yonedaEquiv.symm (e j).edge) :
    IsProductDiagram g ↔ ExhibitsProduct fun j ↦ homMk (e j) := by
  rw [← isProductCone_iff_exhibitsProduct]
  refine ⟨fun h ↦ ⟨g, hg, he, h⟩, fun ⟨g', hg', he', h⟩ ↦ ?_⟩
  obtain rfl := (existsUnique_discreteCone x (fun j ↦ SSet.yonedaEquiv.symm (e j).edge)
    fun j ↦ (e j).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).unique
    ⟨hg, he⟩ ⟨hg', he'⟩
  exact h

/-- A quasicategory with finite products has a product of every finite family of objects. -/
theorem exists_exhibitsProduct (hD : AdmitsFiniteProducts D) [Finite J]
    (Z : J → D.HomotopyCategory) :
    ∃ (X : D.HomotopyCategory) (φ : ∀ j, X ⟶ Z j), ExhibitsProduct φ := by
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  let p : nerve (Discrete J) ⟶ D :=
    H.desc (Cofan.mk D fun j ↦ SSet.yonedaEquiv.symm (objEquiv (Z j)))
  have hp (j) : discreteVertex j ≫ p = SSet.yonedaEquiv.symm (objEquiv (Z j)) := H.fac _ ⟨j⟩
  obtain ⟨g, hgp, h⟩ := hD J p
  obtain ⟨x, z, e, hg, he, hz⟩ := exists_edges_discreteCone g
  obtain rfl : z = fun j ↦ objEquiv (Z j) := funext fun j ↦ SSet.yonedaEquiv.symm.injective
    ((hz j).symm.trans ((congrArg (discreteVertex j ≫ ·) hgp).trans (hp j)))
  exact ⟨mk x, fun j ↦ homMk (e j), (isProductDiagram_iff_exhibitsProduct hg he).1 h⟩

omit [D.Quasicategory] in
/-- A simplicial set has finite products if each finite family of objects has a product. -/
theorem admitsFiniteProducts_of_exists
    (h : ∀ (J : Type u) [Finite J] (Z : J → D.HomotopyCategory),
      ∃ (X : D.HomotopyCategory) (φ : ∀ j, X ⟶ Z j), ExhibitsProduct φ) :
    AdmitsFiniteProducts D := by
  intro J _ p
  obtain ⟨X, φ, e, -, g, hg, he, h⟩ := h J fun j ↦ mk (SSet.yonedaEquiv (discreteVertex j ≫ p))
  refine ⟨g, ?_, h⟩
  obtain ⟨H⟩ := nonempty_isColimit_discreteVertex J
  refine H.hom_ext fun ⟨j⟩ ↦ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
    (δ_zero_discreteConeLeg j)).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (stdSimplex.δ 0 ≫ ·) (he j)).trans ?_)))
  exact (e j).δ_zero_yonedaEquiv_symm.trans
    (Equiv.symm_apply_apply SSet.yonedaEquiv (discreteVertex j ≫ p))

omit [D.Quasicategory] in
/-- A functor which preserves finite products carries finite product cones to product cones. -/
theorem IsProductCone.map {E : SSet.{u}} {F : D ⟶ E} (hF : PreservesFiniteProductDiagrams F)
    [Finite J] {x : D _⦋0⦌} {e : J → ((Δ[1] : SSet.{u}) ⟶ D)} (h : IsProductCone x e) :
    IsProductCone (F.app (op ⦋0⦌) x) fun j ↦ e j ≫ F := by
  obtain ⟨g, hg, he, h⟩ := h
  exact ⟨g ≫ F, by rw [← Category.assoc, hg, SSet.const_comp], fun j ↦ by
    rw [← Category.assoc, he], hF _ g h⟩

omit [D.Quasicategory] in
/-- A functor which preserves finite products carries finite products to products. -/
theorem ExhibitsProduct.map {E : SSet.{u}} {F : D ⟶ E} (hF : PreservesFiniteProductDiagrams F)
    [Finite J] {X : D.HomotopyCategory} {Z : J → D.HomotopyCategory} {φ : ∀ j, X ⟶ Z j}
    (h : ExhibitsProduct φ) : ExhibitsProduct fun j ↦ (mapHomotopyCategory F).map (φ j) := by
  obtain ⟨e, he, h⟩ := h
  obtain rfl : (fun j ↦ homMk (e j)) = φ := funext he
  refine ⟨fun j ↦ (e j).map F, fun j ↦ rfl, ?_⟩
  have h' := h.map hF
  have (j : J) : SSet.yonedaEquiv.symm (e j).edge ≫ F = SSet.yonedaEquiv.symm ((e j).map F).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  exact cast (congrArg _ (funext this)) h'

/-- If every finite family of objects has a product which `F` carries to a product, then `F`
preserves finite products. -/
theorem preservesFiniteProductDiagrams_of_exists {E : SSet.{u}} [E.Quasicategory] {F : D ⟶ E}
    (h : ∀ (J : Type u) [Finite J] (Z : J → D.HomotopyCategory),
      ∃ (X : D.HomotopyCategory) (φ : ∀ j, X ⟶ Z j), ExhibitsProduct φ ∧
        ExhibitsProduct fun j ↦ (mapHomotopyCategory F).map (φ j)) :
    PreservesFiniteProductDiagrams F := by
  intro J _ g hgp
  obtain ⟨x, z, e, hg, he, -⟩ := exists_edges_discreteCone g
  obtain ⟨X, φ, hφ, hF⟩ := h J fun j ↦ mk (z j)
  obtain ⟨i, hi⟩ := ((isProductDiagram_iff_exhibitsProduct hg he).1 hgp).exists_iso hφ
  refine (isProductDiagram_iff_exhibitsProduct (x := F.app _ x) (e := fun j ↦ (e j).map F)
    ?_ fun j ↦ ?_).2 ?_
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hg).trans (SSet.const_comp _ _))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) (he j)).trans
      (SSet.yonedaEquiv_symm_comp _ _))
  · refine hF.of_iso ((mapHomotopyCategory F).mapIso i) (fun _ ↦ Iso.refl _) fun j ↦ ?_
    refine (congrArg (mapHomotopyCategory F).map (hi j)).symm.trans ?_
    exact ((mapHomotopyCategory F).map_comp _ _).trans (congrArg _ (Category.comp_id _).symm)

end HigherAlgebra.Quasicategory
