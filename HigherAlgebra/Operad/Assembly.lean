module

public import HigherAlgebra.Operad.AlgebraCategory
public import HigherAlgebra.Quasicategory.MapsOverSubcategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# Uniqueness of operad assemblies

It suffices to test the two algebra restriction functors against the two proposed
targets. We keep the isomorphisms in the homotopy categories of algebras until
we have proved the two inverse laws.
-/

open CategoryTheory HigherAlgebra.Quasicategory MonoidalClosed Opposite SSet
open HigherToposTheory (AreHomotopic areHomotopic_iff_functionSpaceIsoClass_eq)
open HigherToposTheory.SimplicialMap (IsCategoricalEquivalence
  isCategoricalEquivalence_iff_categoricalEquivalences)
open scoped Simplicial

universe u

namespace HigherAlgebra.Operad

variable {X Y Z : SSet.{u}} {p : X ⟶ FinitePointed.nerve.{u}}
  {q : Y ⟶ FinitePointed.nerve.{u}} {r : Z ⟶ FinitePointed.nerve.{u}}

noncomputable section

private abbrev incl (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u}) :=
  mapsOverInclusion p q (IsOperadMap p q)

private def IsomorphicAlgebras
    (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})
    (f g : X ⟶ Y) : Prop :=
  ∃ x y : (mapsOverSubcomplex p q (IsOperadMap p q) : SSet.{u}) _⦋0⦌,
    (incl p q).app (op ⦋0⦌) x = functionSpaceVertexEquiv X Y f ∧
    (incl p q).app (op ⦋0⦌) y = functionSpaceVertexEquiv X Y g ∧
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)

private theorem IsomorphicAlgebras.trans {f g h : X ⟶ Y}
    (a : IsomorphicAlgebras p q f g) (b : IsomorphicAlgebras p q g h) :
    IsomorphicAlgebras p q f h := by
  obtain ⟨x, y, hx, hy, ⟨i⟩⟩ := a
  obtain ⟨y', z, hy', hz, ⟨j⟩⟩ := b
  have eq : y = y' := (mono_iff_injective ((incl p q).app (op ⦋0⦌))).1
    inferInstance (hy.trans hy'.symm)
  subst y'
  exact ⟨x, z, hx, hz, ⟨i ≪≫ j⟩⟩

private theorem IsomorphicAlgebras.homotopic {f g : X ⟶ Y} (a : IsomorphicAlgebras p q f g) :
    AreHomotopic f g := by
  obtain ⟨x, y, hx, hy, ⟨i⟩⟩ := a
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  refine Quotient.sound ⟨?_⟩
  exact eqToIso (congrArg HomotopyCategory.mk hx.symm) ≪≫
    (mapHomotopyCategory (incl p q)).mapIso i ≪≫ eqToIso (congrArg HomotopyCategory.mk hy)

private theorem IsomorphicAlgebras.post {f g : X ⟶ Y} (a : IsomorphicAlgebras p q f g)
    {k : Y ⟶ Z} (hk : IsOperadMap q r k) : IsomorphicAlgebras p r (f ≫ k) (g ≫ k) := by
  obtain ⟨x, y, hx, hy, ⟨i⟩⟩ := a
  have w := hk.1
  subst q
  obtain ⟨π, hπ⟩ := exists_comp_mapsOverInclusion_eq_comp_map
    (Q := IsOperadMap p (k ≫ r)) (Q' := IsOperadMap p r) k r p (fun _ h ↦ h.comp hk)
  have hv (x) (f : X ⟶ Y)
      (h : (incl p (k ≫ r)).app (op ⦋0⦌) x = functionSpaceVertexEquiv X Y f) :
      (incl p r).app (op ⦋0⦌) (π.app (op ⦋0⦌) x) =
        functionSpaceVertexEquiv X Z (f ≫ k) :=
    (ConcreteCategory.congr_hom (congr_app hπ (op ⦋0⦌)) x).trans
      ((congrArg (((ihom X).map k).app (op ⦋0⦌)) h).trans (functionSpaceVertexEquiv_post f k))
  exact ⟨_, _, hv x f hx, hv y g hy, ⟨(mapHomotopyCategory π).mapIso i⟩⟩

private def RestrictionEquivalence
    (p : X ⟶ FinitePointed.nerve.{u}) (q : Y ⟶ FinitePointed.nerve.{u})
    (r : Z ⟶ FinitePointed.nerve.{u}) (γ : X ⟶ Y) : Prop :=
  ∃ θ : (mapsOverSubcomplex q r (IsOperadMap q r) : SSet.{u}) ⟶
      (mapsOverSubcomplex p r (IsOperadMap p r) : SSet.{u}),
    θ ≫ incl p r = incl q r ≫ (pre γ).app Z ∧ IsCategoricalEquivalence θ

private theorem exists_vertex_of_equivalence {θ : X ⟶ Y} (e : IsCategoricalEquivalence θ)
    (x : Y _⦋0⦌) : ∃ y : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk (θ.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x) := by
  have := e.isEquivalence_mapHomotopyCategory
  exact ⟨HomotopyCategory.objEquiv ((mapHomotopyCategory θ).objPreimage (HomotopyCategory.mk x)),
    ⟨(mapHomotopyCategory θ).objObjPreimageIso (HomotopyCategory.mk x)⟩⟩

private theorem restriction_vertex {A B : SSet.{u}} {γ : X ⟶ Y} {θ : A ⟶ B}
    {a : A ⟶ (ihom Y).obj Z} {b : B ⟶ (ihom X).obj Z}
    (hθ : θ ≫ b = a ≫ (pre γ).app Z) {u : A _⦋0⦌} {k : Y ⟶ Z}
    (hu : a.app (op ⦋0⦌) u = functionSpaceVertexEquiv Y Z k) :
    b.app (op ⦋0⦌) (θ.app (op ⦋0⦌) u) = functionSpaceVertexEquiv X Z (γ ≫ k) := by
  have h := ConcreteCategory.congr_hom (congr_app hθ (op ⦋0⦌)) u
  change b.app _ (θ.app _ u) = ((pre γ).app Z).app _ (a.app _ u) at h
  rwa [hu, functionSpaceVertexEquiv_pre] at h

/-- Essential surjectivity supplies the comparison map. -/
private theorem lift_algebra {γ : X ⟶ Y} (H : RestrictionEquivalence p q r γ)
    {f : X ⟶ Z} (hf : IsOperadMap p r f) :
    ∃ k : Y ⟶ Z, IsOperadMap q r k ∧ IsomorphicAlgebras p r (γ ≫ k) f := by
  obtain ⟨θ, hθ, e⟩ := H
  obtain ⟨x, hx, -⟩ := exists_mapsOverInclusion_app_eq (Q := IsOperadMap p r) f hf.1 hf
  obtain ⟨y, hyx⟩ := exists_vertex_of_equivalence e x
  let k := (functionSpaceVertexEquiv Y Z).symm ((incl q r).app (op ⦋0⦌) y)
  refine ⟨k, prop_of_mapsOverSubcomplex y, θ.app (op ⦋0⦌) y, x, ?_, hx, hyx⟩
  have hy : (incl q r).app (op ⦋0⦌) y = functionSpaceVertexEquiv Y Z k :=
    (Equiv.apply_symm_apply _ _).symm
  exact restriction_vertex hθ hy

/-- Full faithfulness lifts an isomorphism of restricted algebras. -/
private theorem cancel_restriction {γ : X ⟶ Y} (H : RestrictionEquivalence p q r γ)
    {f g : Y ⟶ Z} (hf : IsOperadMap q r f) (hg : IsOperadMap q r g)
    (a : IsomorphicAlgebras p r (γ ≫ f) (γ ≫ g)) : AreHomotopic f g := by
  obtain ⟨θ, hθ, e⟩ := H
  obtain ⟨x, y, hx, hy, ⟨i⟩⟩ := a
  obtain ⟨u, hu, -⟩ := exists_mapsOverInclusion_app_eq (Q := IsOperadMap q r) f hf.1 hf
  obtain ⟨v, hv, -⟩ := exists_mapsOverInclusion_app_eq (Q := IsOperadMap q r) g hg.1 hg
  have key (u x) (k : Y ⟶ Z) (hu : (incl q r).app (op ⦋0⦌) u = functionSpaceVertexEquiv Y Z k)
      (hx : (incl p r).app (op ⦋0⦌) x = functionSpaceVertexEquiv X Z (γ ≫ k)) :
      θ.app (op ⦋0⦌) u = x := by
    apply (mono_iff_injective ((incl p r).app (op ⦋0⦌))).1 inferInstance
    exact (restriction_vertex hθ hu).trans hx.symm
  have := e.isEquivalence_mapHomotopyCategory
  apply IsomorphicAlgebras.homotopic (p := q) (q := r)
  refine ⟨u, v, hu, hv, ⟨(mapHomotopyCategory θ).preimageIso ?_⟩⟩
  exact eqToIso (congrArg HomotopyCategory.mk (key u x f hu hx)) ≪≫ i ≪≫
    eqToIso (congrArg HomotopyCategory.mk (key v y g hv hy).symm)

private theorem inverse_law {γ : X ⟶ Y} {δ : X ⟶ Z} {f : Y ⟶ Z} {g : Z ⟶ Y}
    (H : RestrictionEquivalence p q q γ) (hf : IsOperadMap q r f) (hg : IsOperadMap r q g)
    (a : IsomorphicAlgebras p r (γ ≫ f) δ) (b : IsomorphicAlgebras p q (δ ≫ g) γ) :
    functionSpaceIsoClass (f ≫ g) = functionSpaceIsoClass (𝟙 Y) := by
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
  apply cancel_restriction H (hf.comp hg) (IsOperadMap.id q)
  rw [Category.comp_id, ← Category.assoc]
  exact (a.post hg).trans b

end

/-- Suppose two maps of generalized ∞-operads induce equivalences on categories
of algebras in each of their two targets. Then their targets are equivalent by
an operad map making the triangle commute up to homotopy. -/
public theorem exists_equivalence_of_algebraRestrictions [Y.Quasicategory] [Z.Quasicategory]
    {γ : X ⟶ Y} {δ : X ⟶ Z} (hγ : IsOperadMap p q γ) (hδ : IsOperadMap p r δ)
    (HγY : ∃ θ : (algebraSubcomplex q q : SSet.{u}) ⟶
        (algebraSubcomplex p q : SSet.{u}),
      θ ≫ mapsOverInclusion p q (IsOperadMap p q) =
        mapsOverInclusion q q (IsOperadMap q q) ≫ (pre γ).app Y ∧
      IsCategoricalEquivalence θ)
    (HγZ : ∃ θ : (algebraSubcomplex q r : SSet.{u}) ⟶
        (algebraSubcomplex p r : SSet.{u}),
      θ ≫ mapsOverInclusion p r (IsOperadMap p r) =
        mapsOverInclusion q r (IsOperadMap q r) ≫ (pre γ).app Z ∧
      IsCategoricalEquivalence θ)
    (HδY : ∃ θ : (algebraSubcomplex r q : SSet.{u}) ⟶
        (algebraSubcomplex p q : SSet.{u}),
      θ ≫ mapsOverInclusion p q (IsOperadMap p q) =
        mapsOverInclusion r q (IsOperadMap r q) ≫ (pre δ).app Y ∧
      IsCategoricalEquivalence θ)
    (HδZ : ∃ θ : (algebraSubcomplex r r : SSet.{u}) ⟶
        (algebraSubcomplex p r : SSet.{u}),
      θ ≫ mapsOverInclusion p r (IsOperadMap p r) =
        mapsOverInclusion r r (IsOperadMap r r) ≫ (pre δ).app Z ∧
      IsCategoricalEquivalence θ) :
    ∃ f : Y ⟶ Z, IsOperadMap q r f ∧ IsCategoricalEquivalence f ∧
      AreHomotopic (γ ≫ f) δ := by
  obtain ⟨f, hf, a⟩ := lift_algebra HγZ hδ
  obtain ⟨g, hg, b⟩ := lift_algebra HδY hγ
  refine ⟨f, hf, (isCategoricalEquivalence_iff_categoricalEquivalences _).2
    ((categoricalEquivalences_iff_exists_inverse _).2 ⟨g, ?_, ?_⟩), a.homotopic⟩
  · exact inverse_law HγY hf hg a b
  · exact inverse_law HδZ hg hf b a

end HigherAlgebra.Operad
