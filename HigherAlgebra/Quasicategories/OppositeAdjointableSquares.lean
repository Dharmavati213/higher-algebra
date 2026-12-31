module

public import HigherAlgebra.Quasicategories.AdjointableSquares
import HigherAlgebra.CategoryTheory.UniversalArrows
import HigherAlgebra.Quasicategories.UniversalArrows
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
-- The functor of `opHomotopyEquiv` and the edge of `edgeOpFlip` are not exposed.
import all HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest

/-!
# Opposites of adjointable squares

Passing to opposite ∞-categories exchanges left and right adjoints. We show that a strictly
commutative square of ∞-categories is right adjointable if and only if the opposite square is left
adjointable. Both conditions are conditions on universal arrows in the homotopy categories, and the
homotopy category of the opposite of an ∞-category is the opposite of its homotopy category.
-/

public section

open CategoryTheory HigherToposTheory Opposite SSet SSet.HomotopyCategory
open HigherAlgebra.Quasicategories
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {C D C' D' : SSet.{u}}

/-- Suppose that `T` corresponds to the opposite of `S` under equivalences of categories. Then an
arrow is universal for `T` if and only if the corresponding arrow is couniversal for `S`. -/
private theorem isUniversal_iff_of_op {𝒜 ℬ 𝒜' ℬ' : Type*} [Category* 𝒜] [Category* ℬ]
    [Category* 𝒜'] [Category* ℬ'] {S : 𝒜 ⥤ ℬ} {T : 𝒜' ⥤ ℬ'} {E : 𝒜' ⥤ 𝒜ᵒᵖ} {F : ℬ' ⥤ ℬᵒᵖ}
    [E.IsEquivalence] [F.IsEquivalence] (i : T ⋙ F ≅ E ⋙ S.op) {X : ℬ'} {Y : 𝒜'}
    (u : X ⟶ T.obj Y) :
    Nonempty (StructuredArrow.mk u).IsUniversal ↔ Nonempty (CostructuredArrow.mk (S := S)
      (Y := (E.obj Y).unop) ((i.hom.app Y).unop ≫ (F.map u).unop)).IsUniversal := by
  rw [nonempty_isUniversal_mk_iff_bijective, nonempty_isUniversal_mk_iff_bijective']
  let a (Z : 𝒜') : (Y ⟶ Z) ≃ ((E.obj Z).unop ⟶ (E.obj Y).unop) :=
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans (opEquiv _ _)
  let b (Z : 𝒜') : (X ⟶ T.obj Z) ≃ (S.obj (E.obj Z).unop ⟶ (F.obj X).unop) :=
    ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (opEquiv _ _)).trans
      ((i.app Z).unop.symm.homCongr (Iso.refl _))
  have key (Z : 𝒜') : (Function.Bijective fun f : Y ⟶ Z ↦ u ≫ T.map f) ↔
      Function.Bijective fun f : (E.obj Z).unop ⟶ (E.obj Y).unop ↦
        S.map f ≫ (i.hom.app Y).unop ≫ (F.map u).unop := by
    rw [← (b Z).comp_bijective, ← (a Z).bijective_comp]
    refine iff_of_eq (congrArg Function.Bijective (funext fun f ↦ ?_))
    have h := congrArg Quiver.Hom.unop (i.hom.naturality f)
    simp only [Functor.comp_map, unop_comp, Functor.op_map, Quiver.Hom.unop_op] at h
    simp [a, b, Functor.FullyFaithful.homEquiv, opEquiv, reassoc_of% h]
  constructor
  · intro h Z
    let Z' := E.objPreimage (op Z)
    let e : (E.obj Z').unop ≅ Z := (E.objObjPreimageIso (op Z)).symm.unop
    have := (((S.mapIso e).homCongr (Iso.refl _)).bijective.comp ((key Z').1 (h Z'))).comp
      (e.homCongr (Iso.refl _)).symm.bijective
    refine (iff_of_eq (congrArg Function.Bijective (funext fun f ↦ ?_))).1 this
    simp
  · exact fun h Z ↦ (key Z).2 (h _)

/-- The homotopy category of the opposite of an ∞-category is natural in the ∞-category. -/
private noncomputable def opHomotopyIso [C.Quasicategory] (G : C ⟶ D) :
    mapHomotopyCategory (opFunctor.map G) ⋙ opHomotopyToOp D ≅
      opHomotopyToOp C ⋙ (mapHomotopyCategory G).op :=
  NatIso.ofComponents (fun x ↦ eqToIso (by
    induction x using SSet.HomotopyCategory.rec with
    | mk x => rfl)) (fun {x y} f ↦ by
      have : C.op.Quasicategory := quasicategory_op
      induction x using SSet.HomotopyCategory.rec with
      | mk x =>
        induction y using SSet.HomotopyCategory.rec with
        | mk y =>
          obtain ⟨e, rfl⟩ : ∃ e : Edge x y, homMk e = f := exists_edge_of_homotopyCategory_hom f
          refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
          refine (opHomotopyToOp_map_homMk (A := D) (e.map (opFunctor.map G))).trans ?_
          refine Eq.trans ?_ (congrArg (mapHomotopyCategory G).op.map
            (opHomotopyToOp_map_homMk (A := C) e)).symm
          exact congrArg (fun e ↦ (homMk e).op) (Edge.ext rfl))

/-- An edge of the opposite of an ∞-category is a universal arrow for the opposite of a functor if
and only if the reversed edge is a couniversal arrow for the functor. -/
private theorem isUniversal_iff_edgeOpFlip [C.Quasicategory] (G : C ⟶ D)
    {d : D.op _⦋0⦌} {c : C.op _⦋0⦌} (u : D.op.Edge d ((opFunctor.map G).app _ c)) :
    Nonempty (StructuredArrow.mk (T := mapHomotopyCategory (opFunctor.map G))
        (Y := HomotopyCategory.mk c) (homMk u)).IsUniversal ↔
      Nonempty (CostructuredArrow.mk (S := mapHomotopyCategory G)
        (Y := HomotopyCategory.mk (opObjEquiv c)) (homMk (edgeOpFlip u))).IsUniversal := by
  have hC : (opHomotopyToOp C).IsEquivalence := (opHomotopyEquiv C).isEquivalence_functor
  have hD : (opHomotopyToOp D).IsEquivalence := (opHomotopyEquiv D).isEquivalence_functor
  refine (isUniversal_iff_of_op (opHomotopyIso G) (Y := HomotopyCategory.mk c) (homMk u)).trans
    (iff_of_eq ?_)
  refine congrArg (fun v : HomotopyCategory.mk (G.app _ (opObjEquiv c)) ⟶
    HomotopyCategory.mk (opObjEquiv d) ↦ Nonempty (CostructuredArrow.mk
      (S := mapHomotopyCategory G) (Y := HomotopyCategory.mk (opObjEquiv c)) v).IsUniversal) ?_
  refine (Category.id_comp _).trans ?_
  exact congrArg Quiver.Hom.unop (opHomotopyToOp_map_homMk u)

private theorem exists_edge_eqToHom' {f₁ f₂ : C ⟶ D'} (h : f₁ = f₂) (x : C _⦋0⦌) {y : D' _⦋0⦌}
    (v : Edge (f₁.app _ x) y) : ∃ v' : Edge (f₂.app _ x) y, v'.edge = v.edge ∧
      natTransComponent (eqToIso (congrArg functorHomotopyObj h)).inv x ≫ homMk v = homMk v' := by
  subst h
  exact ⟨v, rfl, (congrArg (· ≫ homMk v) (natTransComponent_id f₁ x)).trans (Category.id_comp _)⟩

variable [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]

attribute [local instance] quasicategory_op

/-- A strictly commutative square of ∞-categories is right adjointable if and only if the opposite
square is left adjointable. -/
theorem rightAdjointable_iff_leftAdjointable_opFunctor {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'}
    {G' : C' ⟶ D'} (w : G ≫ V = U ≫ G')
    (w' : opFunctor.map G ≫ opFunctor.map V = opFunctor.map U ≫ opFunctor.map G') :
    RightAdjointable (eqToIso (congrArg functorHomotopyObj w)) ↔
      LeftAdjointable (C := C.op) (D := D.op) (C' := C'.op) (D' := D'.op)
        (eqToIso (congrArg functorHomotopyObj w')) := by
  have hadj {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (g : X ⟶ Y) :
      (∃ H : Y ⟶ X, IsQuasicategoryLeftAdjoint g H) ↔
        ∃ F : Y.op ⟶ X.op, IsQuasicategoryLeftAdjoint F (opFunctor.map g) := by
    constructor
    · rintro ⟨H, hH⟩
      exact ⟨_, hH.op⟩
    · rintro ⟨F, hF⟩
      have : opFunctor.{u}.Full := inferInstanceAs opEquivalence.functor.Full
      obtain ⟨H, rfl⟩ := opFunctor.map_surjective (X := Y) (Y := X) F
      exact ⟨H, isQuasicategoryLeftAdjoint_of_op hF⟩
  rw [rightAdjointable_iff_isUniversal, leftAdjointable_iff_isUniversal, hadj, hadj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have key {d : D.op _⦋0⦌} {c : C.op _⦋0⦌} (u : D.op.Edge d ((opFunctor.map G).app _ c)) :
      Nonempty (CostructuredArrow.mk (S := mapHomotopyCategory G')
          (Y := HomotopyCategory.mk (U.app _ (opObjEquiv c)))
          (natTransComponent (eqToIso (congrArg functorHomotopyObj w)).inv (opObjEquiv c) ≫
            (mapHomotopyCategory V).map (homMk (edgeOpFlip u)))).IsUniversal ↔
        Nonempty (StructuredArrow.mk (T := mapHomotopyCategory (opFunctor.map G'))
          (Y := HomotopyCategory.mk ((opFunctor.map U).app _ c))
          ((mapHomotopyCategory (opFunctor.map V)).map (homMk u) ≫
            natTransComponent (eqToIso (congrArg functorHomotopyObj w')).hom c)).IsUniversal := by
    obtain ⟨u', hu', hu''⟩ := exists_edge_eqToHom w' c (u.map (opFunctor.map V))
    obtain ⟨v', hv', hv''⟩ := exists_edge_eqToHom' w (opObjEquiv c) ((edgeOpFlip u).map V)
    have h : v' = edgeOpFlip u' := Edge.ext (hv'.trans (congrArg opObjEquiv hu'.symm))
    refine (iff_of_eq (congrArg (fun a ↦ Nonempty (CostructuredArrow.mk
      (S := mapHomotopyCategory G') (Y := HomotopyCategory.mk (U.app _ (opObjEquiv c)))
        a).IsUniversal) (hv''.trans (congrArg homMk h)))).trans ?_
    refine (isUniversal_iff_edgeOpFlip G' u').symm.trans ?_
    exact iff_of_eq (congrArg (fun a ↦ Nonempty (StructuredArrow.mk
      (T := mapHomotopyCategory (opFunctor.map G'))
        (Y := HomotopyCategory.mk ((opFunctor.map U).app _ c)) a).IsUniversal) hu''.symm)
  constructor
  · intro h d c φ hφ
    obtain ⟨u, rfl⟩ : ∃ u : D.op.Edge d ((opFunctor.map G).app _ c), homMk u = φ :=
      exists_edge_of_homotopyCategory_hom φ
    exact (key u).1 (h _ _ _ ((isUniversal_iff_edgeOpFlip G u).1 hφ))
  · intro h c d φ hφ
    obtain ⟨v, rfl⟩ : ∃ v : Edge (G.app _ c) d, homMk v = φ :=
      exists_edge_of_homotopyCategory_hom φ
    let u : D.op.Edge (opObjEquiv.symm d) ((opFunctor.map G).app _ (opObjEquiv.symm c)) :=
      edgeToOpFlip v
    exact (key u).2 (h _ _ _ ((isUniversal_iff_edgeOpFlip G u).2 hφ))

end HigherAlgebra.Quasicategories
