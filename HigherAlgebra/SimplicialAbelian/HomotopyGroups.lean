module

public import HigherToposTheory.Foundations.SimplicialHomotopyGroups
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
-- The comparison of homotopy groups with explicit cycles modulo boundaries is proved in this
-- module, but its definitions are not exposed. The full import makes them unfold in proofs.
import all HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete

/-!
# Homotopy groups of simplicial abelian groups

Let `A` be a simplicial abelian group. Its underlying simplicial set is a Kan complex. The elements
of its homotopy set of degree `n` at the base point `0` are classes of elements `a` of `A _⦋n⦌`. For
`n = 0` every element occurs, and for `n > 0` the elements on which all faces vanish.

The homotopy set has exactly one abelian group structure for which the class of a sum of
representatives is the sum of their classes. In positive degrees its addition is the usual product
of the homotopy group. The resulting group is the homology of the normalized Moore complex of `A`.

The combinatorial part is the comparison of homotopy classes with cycles modulo boundaries in the
imported module on sheaf cohomology.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open HigherToposTheory HigherToposTheory.ClassicalSheafCohomologyComplete
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

variable (A : SimplicialObject AddCommGrpCat.{u}) {n : ℕ}

/-- The `n`-simplices of the underlying simplicial set of `A` that send the boundary to `0`. -/
abbrev PointedSimplex (n : ℕ) : Type u :=
  SSet.PtSimplex (A ⋙ forget AddCommGrpCat : SSet.{u}) n (0 : A _⦋0⦌)

/-- The homotopy set of degree `n` of the underlying simplicial set of `A` at the base point `0`. -/
abbrev HomotopyGroup (n : ℕ) : Type u :=
  SimplicialHomotopyGroup (A ⋙ forget AddCommGrpCat : SSet.{u}) n (0 : A _⦋0⦌)

variable {A} in
/-- The element of `A _⦋n⦌` that belongs to a pointed simplex. -/
abbrev PointedSimplex.val (p : PointedSimplex A n) : A _⦋n⦌ :=
  SSet.yonedaEquiv p.map

/-- The underlying simplicial set of a simplicial abelian group is a Kan complex. -/
theorem kanComplex : SSet.KanComplex (A ⋙ forget AddCommGrpCat : SSet.{u}) :=
  kanComplex_forgetSSet A

/-- A pointed simplex is determined by its element. -/
theorem injective_val (n : ℕ) :
    Function.Injective (PointedSimplex.val : PointedSimplex A n → A _⦋n⦌) := by
  intro p q h
  apply (ptSimplexEquivMooreCycle A n).injective
  apply Subtype.ext
  rwa [ptSimplexEquivMooreCycle_val, ptSimplexEquivMooreCycle_val]

private lemma mem_range_val_iff (a : A _⦋n⦌) :
    a ∈ Set.range (PointedSimplex.val : PointedSimplex A n → A _⦋n⦌) ↔ a ∈ mooreCycle A n := by
  constructor
  · rintro ⟨p, rfl⟩
    have h := (ptSimplexEquivMooreCycle A n p).2
    rwa [ptSimplexEquivMooreCycle_val] at h
  · exact fun h => ⟨_, ptSimplexEquivMooreCycle_symm_map A n ⟨a, h⟩⟩

/-- Every element of degree `0` belongs to a pointed simplex. -/
theorem range_val_zero :
    Set.range (PointedSimplex.val : PointedSimplex A 0 → A _⦋0⦌) = Set.univ :=
  Set.eq_univ_of_forall fun a => (mem_range_val_iff A a).2 trivial

/-- In positive degrees the pointed simplices are the elements on which all faces vanish. -/
theorem range_val_succ (n : ℕ) :
    Set.range (PointedSimplex.val : PointedSimplex A (n + 1) → A _⦋n + 1⦌) =
      {a | ∀ i : Fin (n + 2), A.δ i a = 0} :=
  Set.ext fun a => mem_range_val_iff A a

/-- The sum of two pointed simplices is a pointed simplex. -/
theorem exists_val_eq_add (p q : PointedSimplex A n) :
    ∃ r : PointedSimplex A n, r.val = p.val + q.val :=
  (mem_range_val_iff A _).2 ((mooreCycle A n).add_mem ((mem_range_val_iff A _).1 ⟨p, rfl⟩)
    ((mem_range_val_iff A _).1 ⟨q, rfl⟩))

section AddCommGroup

/-- The abelian group structure on the homotopy set that is given by the addition of
representatives. In degree `0` this is a structure on the set of path components. -/
@[instance_reducible]
noncomputable def homotopyAddCommGroup (n : ℕ) : AddCommGroup (HomotopyGroup A n) :=
  (simplicialHomotopyGroupEquivMooreHomology A n).addCommGroup

attribute [local instance] homotopyAddCommGroup

/-- The class of a sum of representatives is the sum of their classes. -/
theorem mk_eq_mk_add_mk {p q r : PointedSimplex A n} (h : r.val = p.val + q.val) :
    SimplicialHomotopyGroup.mk r = SimplicialHomotopyGroup.mk p + SimplicialHomotopyGroup.mk q := by
  apply (simplicialHomotopyGroupEquivMooreHomology A n).injective
  refine Eq.trans ?_ ((simplicialHomotopyGroupEquivMooreHomology A n).apply_symm_apply
    (simplicialHomotopyGroupEquivMooreHomology A n (SimplicialHomotopyGroup.mk p) +
      simplicialHomotopyGroupEquivMooreHomology A n (SimplicialHomotopyGroup.mk q))).symm
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_ :
    ptSimplexEquivMooreCycle A n r =
      ptSimplexEquivMooreCycle A n p + ptSimplexEquivMooreCycle A n q)
  rw [AddSubgroup.coe_add]
  rwa [ptSimplexEquivMooreCycle_val, ptSimplexEquivMooreCycle_val, ptSimplexEquivMooreCycle_val]

/-- An abelian group structure on the homotopy set is `homotopyAddCommGroup` exactly when the class
of a sum of representatives is the sum of their classes. -/
theorem eq_homotopyAddCommGroup_iff (G : AddCommGroup (HomotopyGroup A n)) :
    (∀ p q r : PointedSimplex A n, r.val = p.val + q.val →
      SimplicialHomotopyGroup.mk r =
        G.add (SimplicialHomotopyGroup.mk p) (SimplicialHomotopyGroup.mk q)) ↔
      G = homotopyAddCommGroup A n := by
  constructor
  · intro h
    refine AddCommGroup.ext (funext fun a => funext fun b => ?_)
    obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a
    obtain ⟨q, rfl⟩ := SimplicialHomotopyGroup.mk_surjective b
    obtain ⟨r, hr⟩ := exists_val_eq_add A p q
    exact (h p q r hr).symm.trans (mk_eq_mk_add_mk A hr)
  · rintro rfl p q r
    exact mk_eq_mk_add_mk A

/-- In positive degrees the addition is the product of the homotopy group. -/
theorem homotopyGroup_add_eq_mul (a b : HomotopyGroup A (n + 1)) :
    have := kanComplex A
    a + b = a * b := by
  obtain ⟨p, rfl⟩ := SimplicialHomotopyGroup.mk_surjective a
  obtain ⟨q, rfl⟩ := SimplicialHomotopyGroup.mk_surjective b
  refine Eq.trans ?_ (simplicialHomotopyGroup_mul_eq_add A n p q).symm
  refine (mk_eq_mk_add_mk A ?_).symm
  refine (ptSimplexEquivMooreCycle_symm_map A _ _).trans ?_
  rw [AddSubgroup.coe_add, ptSimplexEquivMooreCycle_val, ptSimplexEquivMooreCycle_val]

/-- The homotopy groups of a simplicial abelian group are the homology groups of its normalized
Moore complex. -/
noncomputable def homotopyGroupEquivHomology (n : ℕ) :
    HomotopyGroup A n ≃+ ((normalizedMooreComplex AddCommGrpCat).obj A).homology n :=
  (simplicialHomotopyGroupEquivMooreHomology A n).addEquiv.trans
    (mooreHomologyIsoNormalizedHomology A n).addCommGroupIsoToAddEquiv

end AddCommGroup

/-- The comparison of explicit cycles modulo boundaries with the homology of the normalized Moore
complex sends the class of a cycle to its homology class. -/
private lemma mooreHomologyIso_mk (n : ℕ) (c : mooreCycle A n) :
    ∃ z : ((normalizedMooreComplex AddCommGrpCat).obj A).cycles n,
      (inclusionOfMooreComplexMap A).f n
          (((normalizedMooreComplex AddCommGrpCat).obj A).iCycles n z) = c.1 ∧
        (mooreHomologyIsoNormalizedHomology A n).hom (QuotientAddGroup.mk c) =
          ((normalizedMooreComplex AddCommGrpCat).obj A).homologyπ n z := by
  unfold mooreHomologyIsoNormalizedHomology
  extract_lets N toN hcycles _ hcyclesN eCyc _ _ π _ hcolim _ hcolimN
  refine ⟨eCyc.hom c, ?_, ?_⟩
  · have h : eCyc.hom ≫ N.iCycles n = toN :=
      IsLimit.conePointUniqueUpToIso_hom_comp hcycles hcyclesN WalkingParallelPair.zero
    have h' : toN ≫ (inclusionOfMooreComplexMap A).f n =
        AddCommGrpCat.ofHom (mooreCycle A n).subtype := by
      rw [inclusionOfMooreComplexMap_f]
      refine (Category.assoc _ _ _).trans ?_
      rw [mooreNormalizedIso_hom_arrow]
      rfl
    exact (congrArg _ (ConcreteCategory.congr_hom h c)).trans (ConcreteCategory.congr_hom h' c)
  · exact ConcreteCategory.congr_hom
      (IsColimit.comp_coconePointUniqueUpToIso_hom hcolim hcolimN WalkingParallelPair.one) c

/-- The isomorphism `homotopyGroupEquivHomology` sends the class of a pointed simplex `p` to the
homology class of the cycle given by the element of `p`. -/
theorem homotopyGroupEquivHomology_mk (p : PointedSimplex A n) :
    ∃ z : ((normalizedMooreComplex AddCommGrpCat).obj A).cycles n,
      (inclusionOfMooreComplexMap A).f n
          (((normalizedMooreComplex AddCommGrpCat).obj A).iCycles n z) = p.val ∧
        homotopyGroupEquivHomology A n (SimplicialHomotopyGroup.mk p) =
          ((normalizedMooreComplex AddCommGrpCat).obj A).homologyπ n z := by
  obtain ⟨z, h, h'⟩ := mooreHomologyIso_mk A n (ptSimplexEquivMooreCycle A n p)
  exact ⟨z, h.trans (ptSimplexEquivMooreCycle_val A n p), h'⟩

end HigherAlgebra.SimplicialAbelian
