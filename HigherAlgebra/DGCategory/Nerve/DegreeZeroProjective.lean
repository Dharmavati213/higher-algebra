module

public import HigherAlgebra.DGCategory.Nerve.DegreeZeroInclusion
import HigherAlgebra.DGCategory.Nerve.BoundedComplexes
import HigherAlgebra.Projective.RightExactExtension

/-!
# Projective objects in degree zero and shifts of the connective part

Let `A` be an abelian category with enough projective objects, and let `M` be the nerve of the
complexes of projective objects of `A` that vanish in low degrees. The connective part of `M`,
shifted by `n`, consists of the complexes without homology in the degrees below `n`
(`shift_connective_mk_iff`).

A chain map from a projective object in degree zero to a complex without homology in degree zero is
null-homotopic. So a projective object in degree zero has only one map to an object of the
connective part, shifted by one (`IsDegreeZeroInclusion.subsingleton_hom`).
-/

public section

open CategoryTheory CategoryTheory.Limits HigherToposTheory HigherAlgebra.Homology
open HigherAlgebra.Quasicategories HigherAlgebra.Stable
open SSet (Edge mapHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A chain map from a complex of projective objects that is concentrated in degree zero is
null-homotopic if the target has no homology in degree zero. -/
private theorem nonempty_homotopy_zero {X Y : ChainComplex (isProjective A).FullSubcategory ℤ}
    (f : X ⟶ Y) (hX : ∀ n ≠ 0, IsZero (X.X n))
    (hY : IsZero ((((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj Y).homology 0)) :
    Nonempty (Homotopy f 0) := by
  let K := ((isProjective A).ι.mapHomologicalComplex (.down ℤ)).obj Y
  have h₁ : (ComplexShape.down ℤ).Rel 1 0 := by simp
  have h₂ : (ComplexShape.down ℤ).Rel 0 (-1) := by simp
  have hK : (K.sc' 1 0 (-1)).Exact :=
    (HomologicalComplex.exactAt_iff' _ 1 0 (-1) (ComplexShape.prev_eq' _ h₁)
      (ComplexShape.next_eq' _ h₂)).1 ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hY)
  have : Projective (X.X 0).obj := (X.X 0).property
  have hf : f.f 0 ≫ Y.d 0 (-1) = 0 := by
    rw [f.comm]
    rw [(hX (-1) (by lia)).eq_of_src (f.f (-1)) 0, comp_zero]
  obtain ⟨h, hh⟩ : ∃ h : (X.X 0).obj ⟶ (Y.X 1).obj, h ≫ (Y.d 1 0).hom = (f.f 0).hom :=
    ⟨hK.liftFromProjective (f.f 0).hom (congrArg (fun g ↦ g.hom) hf),
      hK.liftFromProjective_comp _ _⟩
  let φ (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) : X.X i ⟶ Y.X j :=
    if hi : i = 0 then (X.XIsoOfEq hi).hom ≫ ObjectProperty.homMk h ≫
      (Y.XIsoOfEq (by have : i + 1 = j := hij; lia)).hom else 0
  have key : f = Homotopy.nullHomotopicMap' φ := by
    ext n : 1
    by_cases hn : n = 0
    · subst hn
      rw [Homotopy.nullHomotopicMap'_f h₁ h₂, (hX (-1) (by lia)).eq_of_tgt (X.d 0 (-1)) 0]
      refine ObjectProperty.hom_ext _ ?_
      simp [φ, hh]
    · exact (hX n hn).eq_of_src _ _
  exact ⟨(Homotopy.ofEq key).trans (Homotopy.nullHomotopy' φ)⟩

variable {M : (fullChainComplexDGCategory
  (boundedBelow (isProjective A).FullSubcategory)).NerveModel}

/-- Let the complex of `x` be concentrated in degree zero, and let `y` have no homology in degree
zero. Then every two maps from `x` to `y` in the homotopy category are equal. -/
private theorem subsingleton_hom_of_isZero_homology_zero {x y : M.toSSet _⦋0⦌}
    (hx : ∀ n ≠ 0, IsZero ((M.vertex x).obj.X n)) (hy : IsZero ((M.complex y).homology 0)) :
    Subsingleton (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) := by
  have := M.quasicategory
  obtain ⟨F, _, _, -, hobj, -, hmap⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  suffices h : ∀ g h : F.obj (.mk x) ⟶ F.obj (.mk y), g = h from
    ⟨fun g h' ↦ F.map_injective (h _ _)⟩
  rw [hobj, hobj]
  suffices h : ∀ g : (HomotopyCategory.quotient (isProjective A).FullSubcategory (.down ℤ)).obj
      (M.vertex x).obj ⟶ (HomotopyCategory.quotient _ _).obj (M.vertex y).obj, g = 0 from
    fun g g' ↦ (h g).trans (h g').symm
  intro g
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  exact (HomotopyCategory.eq_of_homotopy _ _ (nonempty_homotopy_zero f hx hy).some).trans
    (CategoryTheory.Functor.map_zero _ _ _)

/-- The homology of the members of a family of suspensions, up to a shift of the degree. -/
private theorem nonempty_homology_iso_of_isSuspensionFamily [EnoughProjectives A]
    {s : ℤ → M.toSSet _⦋0⦌} (hs : IsSuspensionFamily s) (i k : ℤ) :
    Nonempty ((M.complex (s k)).homology (i + k) ≅ (M.complex (s 0)).homology i) := by
  have h (k : ℤ) : Nonempty ((M.complex (s (k + 1))).homology (i + (k + 1)) ≅
      (M.complex (s k)).homology (i + k)) := by
    have := nonempty_homology_iso_of_isSuspension (hs k) (i + (k + 1))
    rwa [show i + (k + 1) - 1 = i + k by lia] at this
  induction k using Int.induction_on with
  | zero => exact ⟨eqToIso (by rw [add_zero])⟩
  | succ k ih => exact ⟨(h k).some ≪≫ ih.some⟩
  | pred k ih =>
    have := h (-k - 1)
    rw [sub_add_cancel] at this
    exact ⟨this.some.symm ≪≫ ih.some⟩

/-- The objects of the first class of the t-structure, shifted by `n`, are the objects whose homology
vanishes in the degrees below `n`. -/
theorem shift_connective_mk_iff [EnoughProjectives A] {y : M.toSSet _⦋0⦌} (n : ℤ) :
    shift M.connective n (SSet.HomotopyCategory.mk y) ↔
      ∀ m < n, IsZero ((M.complex y).homology m) := by
  have := M.quasicategory
  have : HasFiniteBiproducts (isProjective A).FullSubcategory := .of_hasFiniteCoproducts
  have hS := (quasicategory_and_isStable_of_boundedBelow M).2
  obtain ⟨s, hs, rfl⟩ := hS.exists_isSuspensionFamily y (0 + n)
  rw [hs.shift_iff hS isClosedUnderIsomorphisms_connective, connective_mk_iff]
  refine ⟨fun H m hm ↦ ?_, fun H m hm ↦ ?_⟩
  · have h := nonempty_homology_iso_of_isSuspensionFamily hs (m - n) (0 + n)
    rw [show m - n + (0 + n) = m by lia] at h
    exact (H (m - n) (by lia)).of_iso h.some
  · have h := nonempty_homology_iso_of_isSuspensionFamily hs m (0 + n)
    exact (H (m + (0 + n)) (by lia)).of_iso h.some.symm

/-- An object of `M` given by a projective object in degree zero has no maps to the first class of
the t-structure, shifted by one. -/
theorem IsDegreeZeroInclusion.subsingleton_hom [EnoughProjectives A]
    {j : (CategoryTheory.nerve (isProjective A).FullSubcategory : SSet.{max u v}) ⟶ M.toSSet}
    (hj : M.IsDegreeZeroInclusion j)
    (x : (CategoryTheory.nerve (isProjective A).FullSubcategory) _⦋0⦌)
    (Y : M.toSSet.HomotopyCategory) (hY : shift M.connective 1 Y) :
    Subsingleton (SSet.HomotopyCategory.mk (j.app (.op ⦋0⦌) x) ⟶ Y) := by
  induction Y using SSet.HomotopyCategory.rec with | mk y => ?_
  refine subsingleton_hom_of_isZero_homology_zero (fun n hn ↦ ?_)
    ((shift_connective_mk_iff 1).1 hY 0 zero_lt_one)
  exact (congrArg (fun K : (boundedBelow (isProjective A).FullSubcategory).FullSubcategory ↦
    IsZero (K.obj.X n)) (hj.vertex_eq x)).mpr
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)

end HigherAlgebra.DGCategory.NerveModel
