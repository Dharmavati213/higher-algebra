module

public import HigherAlgebra.Homology.MultiAdditiveTotal
public import Mathlib.Algebra.Order.Antidiag.Pi
import all HigherAlgebra.Homology.MultiAdditiveTotal

/-!
# Maps into the total complex of a multi-additive functor

Let `t : TotalComplexData s F T`. The degree `m` term of `T.obj K` is the coproduct of the objects
`F.obj fun j => (K j).X (p j)` over all families of degrees `p` with sum `m`. If there are only
finitely many of them, as for degrees in `ℕ`, then the term is also their product. The map
`t.π K m p hp` is the projection to the summand of `p`, and `t.lift g` is the map with the
components `g p hp`.

The file also contains a formula that characterizes the isomorphism `t.iso t'` between two functors
with such a decomposition, and the name `NatTotalComplexData s` for degrees in `ℕ` with the usual
sign `(-1) ^ r`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u' w w'

namespace HigherAlgebra.MultiAdditive

variable {J : Type w} [Fintype J] [LinearOrder J] {A : J → Type u} [∀ j, Category.{v} (A j)]
  [∀ j, Preadditive (A j)] {B : Type u'} [Category.{v'} B] [Preadditive B]

/-- The decompositions of `TotalComplexData` for degrees in `ℕ` and the sign `(-1) ^ r`. -/
abbrev NatTotalComplexData (F : (∀ j, A j) ⥤ B)
    (T : (∀ j, ChainComplex (A j) ℕ) ⥤ ChainComplex B ℕ) :=
  TotalComplexData (fun r : ℕ => (-1) ^ r) F T

namespace TotalComplexData

variable {I : Type w'} [AddCancelCommMonoid I] [One I] [Sub I] [DecidableEq I]
  {s : I → ℤ} {F : (∀ j, A j) ⥤ B} {T T' : (∀ j, ChainComplex (A j) I) ⥤ ChainComplex B I}

-- The body of `iso` is not exposed, so this lemma needs `import all`.
/-- The isomorphism between two functors with a decomposition identifies the summands. -/
@[reassoc (attr := simp)]
theorem ι_iso_hom_app_f (t : TotalComplexData s F T) (t' : TotalComplexData s F T')
    (K : ∀ j, ChainComplex (A j) I) (m : I) (p : J → I) (hp : ∑ j, p j = m) :
    t.ι K m p hp ≫ ((t.iso t').hom.app K).f m = t'.ι K m p hp :=
  (t.isColimit K m).comp_coconePointUniqueUpToIso_hom (t'.isColimit K m) ⟨⟨p, hp⟩⟩

variable (t : TotalComplexData s F T)

/-- Two maps to summands agree if they agree up to the identification of equal degrees. -/
theorem map_comp_ι_congr (K : ∀ j, ChainComplex (A j) I) {X : ∀ j, A j} {m m' : I} {q q' : J → I}
    (e : q = q') (em : m = m') (hq : ∑ j, q j = m) (hq' : ∑ j, q' j = m')
    (g : X ⟶ termFamily K q) (g' : X ⟶ termFamily K q')
    (h : ∀ k, g k ≫ ((K k).XIsoOfEq (congrFun e k)).hom = g' k) :
    F.map g ≫ t.ι K m q hq ≫ ((T.obj K).XIsoOfEq em).hom = F.map g' ≫ t.ι K m' q' hq' := by
  subst em e
  obtain rfl : g = g' := funext fun k => by simpa using h k
  simp

/-- The projection to the summand of a family of degrees. -/
noncomputable def π (K : ∀ j, ChainComplex (A j) I) (m : I) (p : J → I) (hp : ∑ j, p j = m) :
    (T.obj K).X m ⟶ F.obj (termFamily K p) :=
  Cofan.IsColimit.desc (t.isColimit K m) fun q =>
    if h : q = ⟨p, hp⟩ then eqToHom (by rw [h]) else 0

/-- The inclusion of a summand is a right inverse of the projection to it. -/
@[reassoc (attr := simp)]
theorem ι_π (K : ∀ j, ChainComplex (A j) I) (m : I) (p : J → I) (hp : ∑ j, p j = m) :
    t.ι K m p hp ≫ t.π K m p hp = 𝟙 _ :=
  (Cofan.IsColimit.fac (t.isColimit K m) _ ⟨p, hp⟩).trans (dite_eq_left rfl)

/-- The projection to a summand is zero on the other summands. -/
@[reassoc]
theorem ι_π_of_ne (K : ∀ j, ChainComplex (A j) I) (m : I) {p q : J → I} (hp : ∑ j, p j = m)
    (hq : ∑ j, q j = m) (h : q ≠ p) : t.ι K m q hq ≫ t.π K m p hp = 0 :=
  (Cofan.IsColimit.fac (t.isColimit K m) _ ⟨q, hq⟩).trans
    (dite_eq_right fun h' => h (congrArg Subtype.val h'))

variable [Finset.HasAntidiagonal I] {K L : ∀ j, ChainComplex (A j) I} {m : I} {Y Z : B}

/-- The map into a term of the total complex with given components. -/
noncomputable def lift (g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p))) :
    Y ⟶ (T.obj K).X m :=
  ∑ p ∈ (Finset.univ.piAntidiag m).attach,
    g p.1 (Finset.mem_piAntidiag.1 p.2).1 ≫ t.ι K m p.1 (Finset.mem_piAntidiag.1 p.2).1

/-- The map with given components is the sum over all families of degrees with the right sum. They
can be listed by any finite set `S`. -/
theorem lift_eq_sum_attach (g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p)))
    (S : Finset (J → I)) (hS : ∀ p, p ∈ S ↔ ∑ j, p j = m) :
    t.lift g = ∑ p ∈ S.attach, g p.1 ((hS p.1).1 p.2) ≫ t.ι K m p.1 ((hS p.1).1 p.2) := by
  obtain rfl : Finset.univ.piAntidiag m = S := Finset.ext fun p => by simp [hS]
  rfl

/-- The map with given components as a sum without proofs in the index set. -/
theorem lift_eq_sum (g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p))) :
    t.lift g = ∑ p ∈ Finset.univ.piAntidiag m,
      if hp : ∑ j, p j = m then g p hp ≫ t.ι K m p hp else 0 := by
  rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun p _ => by rw [dite_eq_left (Finset.mem_piAntidiag.1 p.2).1]

/-- The components of the map `t.lift g`. -/
@[reassoc (attr := simp)]
theorem lift_π (g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p))) (p : J → I)
    (hp : ∑ j, p j = m) : t.lift g ≫ t.π K m p hp = g p hp := by
  rw [lift_eq_sum, Preadditive.sum_comp, Finset.sum_eq_single p]
  · simp [hp]
  · intro q hq hne
    rw [dite_eq_left (Finset.mem_piAntidiag.1 hq).1, Category.assoc, t.ι_π_of_ne K m hp _ hne,
      comp_zero]
  · exact fun h => absurd (by simpa using hp) h

/-- The identity of a term of the total complex is the sum of the projections to the summands,
followed by the inclusions. -/
theorem lift_π_eq_id : t.lift (t.π K m) = 𝟙 _ := by
  refine t.hom_ext fun q hq => ?_
  rw [lift_eq_sum, Preadditive.comp_sum, Finset.sum_eq_single q]
  · simp [hq]
  · intro p hp hne
    rw [dite_eq_left (Finset.mem_piAntidiag.1 hp).1, t.ι_π_of_ne_assoc K m _ hq hne.symm, zero_comp]
  · exact fun h => absurd (by simpa using hq) h

/-- Composition with a map on the left acts on the components. -/
@[reassoc]
theorem comp_lift (h : Z ⟶ Y) (g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p))) :
    h ≫ t.lift g = t.lift fun p hp => h ≫ g p hp := by
  simp [lift, Preadditive.comp_sum]

/-- Maps into a term of the total complex are determined by their components. -/
theorem hom_ext_π {f g : Y ⟶ (T.obj K).X m} (h : ∀ p hp, f ≫ t.π K m p hp = g ≫ t.π K m p hp) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← t.lift_π_eq_id, comp_lift, comp_lift]
  exact congrArg _ (funext fun p => funext fun hp => h p hp)

/-- A map is zero if its components are zero. -/
theorem lift_eq_zero {g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p))}
    (h : ∀ p hp, g p hp = 0) : t.lift g = 0 :=
  t.hom_ext_π fun p hp => by rw [lift_π, h, zero_comp]

/-- The action of a family of chain maps on the components. -/
@[reassoc]
theorem lift_comp_map_f (g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p)))
    (f : K ⟶ L) :
    t.lift g ≫ (T.map f).f m = t.lift fun p hp => g p hp ≫ F.map fun j => (f j).f (p j) := by
  simp only [lift, Preadditive.sum_comp, Category.assoc, t.ι_map]

/-- The isomorphism between two functors with a decomposition preserves the components. -/
@[reassoc]
theorem lift_comp_iso_hom_app_f (t' : TotalComplexData s F T')
    (g : ∀ p : J → I, ∑ j, p j = m → (Y ⟶ F.obj (termFamily K p))) :
    t.lift g ≫ ((t.iso t').hom.app K).f m = t'.lift g := by
  simp only [lift, Preadditive.sum_comp, Category.assoc, ι_iso_hom_app_f]

end TotalComplexData

end HigherAlgebra.MultiAdditive
