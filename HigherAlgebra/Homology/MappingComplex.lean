module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# The mapping complex of two chain complexes

Let `M` and `N` be chain complexes indexed by the integers in a preadditive category. A family of
degree `p` consists of morphisms `M.X n ⟶ N.X (n + p)` for all integers `n`. The differential of
such a family `f` is `f ≫ d - (-1) ^ p • d ≫ f`. This file constructs the chain complex
`mappingComplex M N` of abelian groups formed by these families, and the composition of families,
which satisfies the Leibniz rule.

Regrading by `n ↦ -n` identifies a family of degree `p` with a cochain of degree `-p` in Mathlib's
`CochainComplex.HomComplex`. The identification `toCochain` respects differentials without any
sign, and reverses the written order of compositions. That the square of the differential is zero
is deduced from the same fact for cochains.

Degrees such as `p + q - 1` and `p - 1 + q` are equal but not definitionally equal. So identities
between families are stated for the components `entry f i j h : M.X i ⟶ N.X j`, where `h` is a
proof of `i + p = j`. The differential takes its target degree `q` and a proof of `q + 1 = p`.
-/

@[expose] public section

open CategoryTheory CochainComplex

universe v u

namespace HigherAlgebra

variable {A : Type u} [Category.{v} A] [Preadditive A]

namespace MappingComplex

/-- The families of morphisms of degree `p` between two chain complexes, without any
compatibility with the differentials. -/
abbrev Family (M N : ChainComplex A ℤ) (p : ℤ) : Type v := ∀ n : ℤ, M.X n ⟶ N.X (n + p)

variable {K M N P : ChainComplex A ℤ} {p q r : ℤ}

/-- The component of a family of degree `p` from degree `i` to degree `j = i + p`. -/
def entry (f : Family M N p) (i j : ℤ) (h : i + p = j) : M.X i ⟶ N.X j :=
  f i ≫ (N.XIsoOfEq h).hom

@[simp]
theorem entry_rfl (f : Family M N p) (i : ℤ) : entry f i _ rfl = f i := by simp [entry]

@[simp]
theorem entry_zero (i j : ℤ) (h : i + p = j) : entry (0 : Family M N p) i j h = 0 := by
  simp [entry]

@[simp]
theorem entry_add (f g : Family M N p) (i j : ℤ) (h : i + p = j) :
    entry (f + g) i j h = entry f i j h + entry g i j h := by
  simp [entry]

/-- Two families are equal if all their components are equal. -/
theorem family_ext {f g : Family M N p} (H : ∀ i j h, entry f i j h = entry g i j h) : f = g := by
  funext i
  rw [← entry_rfl f, ← entry_rfl g, H]

/-- The differential of families, from degree `p` to degree `q = p - 1`. -/
def differential (h : q + 1 = p) : Family M N p →+ Family M N q where
  toFun f n := f n ≫ N.d (n + p) (n + q) -
    p.negOnePow • M.d n (n - 1) ≫ entry f (n - 1) (n + q) (by lia)
  map_zero' := by
    ext n
    simp
  map_add' f g := by
    ext n
    simp only [Pi.add_apply, entry_add, Preadditive.add_comp, Preadditive.comp_add, smul_add]
    abel

/-- The components of the differential of a family. -/
theorem entry_differential (h : q + 1 = p) (f : Family M N p) (i j k l : ℤ) (hj : i + q = j)
    (hk : i + p = k) (hl : i - 1 = l) :
    entry (differential h f) i j hj = entry f i k hk ≫ N.d k j -
      p.negOnePow • M.d i l ≫ entry f l j (by lia) := by
  subst hj hk hl
  simp [differential]

/-- The composition of a family `g` of degree `q` followed by a family `f` of degree `p`. -/
def comp (f : Family N P p) (g : Family M N q) : Family M P (p + q) := fun n =>
  g n ≫ entry f (n + q) (n + (p + q)) (by lia)

/-- The components of a composition of families. -/
theorem entry_comp (f : Family N P p) (g : Family M N q) (i j k : ℤ) (h : i + (p + q) = j)
    (hk : i + q = k) : entry (comp f g) i j h = entry g i k hk ≫ entry f k j (by lia) := by
  subst h hk
  simp [comp]

/-- The identity family, of degree zero. -/
def identity (M : ChainComplex A ℤ) : Family M M 0 := fun n => (M.XIsoOfEq (add_zero n).symm).hom

@[simp]
theorem entry_identity (i j : ℤ) (h : i + 0 = j) :
    entry (identity M) i j h = (M.XIsoOfEq ((add_zero i).symm.trans h)).hom := by
  simp [entry, identity]

/-- Composition of families is additive in the family applied last. -/
protected theorem add_comp (f f' : Family N P p) (g : Family M N q) :
    comp (f + f') g = comp f g + comp f' g := by
  ext n
  simp [comp]

/-- Composition of families is additive in the family applied first. -/
protected theorem comp_add (f : Family N P p) (g g' : Family M N q) :
    comp f (g + g') = comp f g + comp f g' := by
  ext n
  simp [comp]

/-- Composition of families is associative. -/
theorem entry_comp_assoc (f : Family K M p) (g : Family M N q) (h : Family N P r) (i j : ℤ)
    (hij : i + (r + q + p) = j) :
    entry (comp (comp h g) f) i j hij = entry (comp h (comp g f)) i j (by lia) := by
  rw [entry_comp _ _ i j (i + p) _ rfl, entry_comp _ _ (i + p) j (i + p + q) _ rfl,
    entry_comp _ _ i j (i + p + q) _ (by lia), entry_comp _ _ i _ (i + p) _ rfl, Category.assoc]

/-- The identity family is a right unit. -/
theorem entry_comp_identity (f : Family M N p) (i j : ℤ) (h : i + p = j) :
    entry (comp f (identity M)) i j (by lia) = entry f i j h := by
  rw [entry_comp _ _ i _ i _ (by lia)]
  simp

/-- The identity family is a left unit. -/
theorem entry_identity_comp (f : Family M N p) (i j : ℤ) (h : i + p = j) :
    entry (comp (identity N) f) i j (by lia) = entry f i j h := by
  subst h
  rw [entry_comp _ _ i _ (i + p) _ rfl]
  simp

/-- The Leibniz rule for the composition of families. -/
theorem entry_differential_comp (f : Family N P p) (g : Family M N q) {p' q' r : ℤ}
    (hp : p' + 1 = p) (hq : q' + 1 = q) (hr : r + 1 = p + q) (i j : ℤ) (h : i + r = j) :
    entry (differential hr (comp f g)) i j h =
      entry (comp (differential hp f) g) i j (by lia) +
        p.negOnePow • entry (comp f (differential hq g)) i j (by lia) := by
  rw [entry_differential _ _ i j (j + 1) (i - 1) _ (by lia) rfl,
    entry_comp f g i _ (i + q) _ rfl, entry_comp f g _ _ (i - 1 + q) _ rfl,
    entry_comp _ g i j (i + q) _ rfl, entry_comp f _ i j (i - 1 + q) _ (by lia),
    entry_differential _ f _ j (j + 1) (i - 1 + q) _ (by lia) (by lia),
    entry_differential _ g _ _ (i + q) (i - 1) _ rfl rfl]
  simp only [Int.negOnePow_add, Preadditive.comp_sub, Preadditive.sub_comp, smul_sub,
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc, smul_smul]
  abel

/-- The cochain complex attached to a chain complex by regrading along `n ↦ -n`. -/
abbrev regrade (M : ChainComplex A ℤ) : CochainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).functor.obj M

/-- The cochain of degree `n = -p` attached to a family of degree `p`. -/
def toCochain {n : ℤ} (h : p + n = 0) :
    Family M N p →+ HomComplex.Cochain (regrade M) (regrade N) n where
  toFun f := HomComplex.Cochain.mk fun i j _ => entry f (-i) (-j) (by lia)
  map_zero' := by
    ext i j hij
    exact entry_zero _ _ _
  map_add' f g := by
    ext i j hij
    exact entry_add _ _ _ _ _

theorem toCochain_v {n : ℤ} (h : p + n = 0) (f : Family M N p) (i j : ℤ) (hij : i + n = j) :
    (toCochain h f).v i j hij = entry f (-i) (-j) (by lia) := rfl

/-- Families of degree `p` correspond bijectively to cochains of degree `-p`. -/
theorem toCochain_bijective {n : ℤ} (h : p + n = 0) :
    Function.Bijective (toCochain h : Family M N p → _) := by
  constructor
  · intro f g H
    refine family_ext fun i j hij => ?_
    obtain ⟨i, rfl⟩ : ∃ m, i = -m := ⟨-i, by lia⟩
    obtain ⟨j, rfl⟩ : ∃ m, j = -m := ⟨-j, by lia⟩
    exact HomComplex.Cochain.congr_v H i j (by lia)
  · intro z
    have hz (i i' j j' : ℤ) (hi : i = i') (hj : j' = j) (h' : i' + n = j') :
        ((regrade M).XIsoOfEq hi).hom ≫ z.v i' j' h' ≫ ((regrade N).XIsoOfEq hj).hom =
          z.v i j (by lia) := by
      subst hi hj
      simp
    refine ⟨fun m => (M.XIsoOfEq (neg_neg m).symm).hom ≫ z.v (-m) (-(m + p)) (by lia) ≫
      (N.XIsoOfEq (neg_neg (m + p))).hom, ?_⟩
    ext i j hij
    have e {a b c d k : ℤ} (hi : c = a) (hj : b = d) (hk : d = k) (x : M.X a ⟶ N.X b) :
        ((M.XIsoOfEq hi).hom ≫ x ≫ (N.XIsoOfEq hj).hom) ≫ (N.XIsoOfEq hk).hom =
          (M.XIsoOfEq hi).hom ≫ x ≫ (N.XIsoOfEq (hj.trans hk)).hom := by simp
    exact (e _ _ _ _).trans (hz i (- -i) j (-(-i + p)) (by lia) (by lia) (by lia))

/-- The correspondence with cochains respects the differentials. -/
theorem δ_toCochain {n m : ℤ} (hn : p + n = 0) (hm : q + m = 0) (h : q + 1 = p)
    (f : Family M N p) :
    HomComplex.δ n m (toCochain hn f) = toCochain hm (differential h f) := by
  ext i j hij
  have hs : m.negOnePow = -p.negOnePow := by
    rw [show m = -(p - 1) by lia, Int.negOnePow_neg, Int.negOnePow_sub, Int.negOnePow_one]
    simp
  have e := (entry_differential h f (-i) (-j) (-(j - 1)) (-(i + 1)) (by lia) (by lia)
    (by lia)).trans (sub_eq_add_neg _ _)
  rw [← Units.neg_smul, ← hs] at e
  exact (HomComplex.δ_v _ _ (by lia) _ i j hij (j - 1) (i + 1) rfl rfl).trans e.symm

/-- The correspondence with cochains respects composition, which Mathlib writes in the opposite
order. -/
theorem toCochain_comp {n m k : ℤ} (hn : p + n = 0) (hm : q + m = 0) (hk : p + q + k = 0)
    (f : Family N P p) (g : Family M N q) :
    toCochain hk (comp f g) = (toCochain hm g).comp (toCochain hn f) (by lia) := by
  ext i j hij
  rw [HomComplex.Cochain.comp_v _ _ _ i (i + m) j rfl (by lia), toCochain_v, toCochain_v,
    toCochain_v, entry_comp f g _ _ (-(i + m)) _ (by lia)]
  rfl

/-- The square of the differential is zero. -/
theorem differential_differential (h : q + 1 = p) (h' : r + 1 = q) (f : Family M N p) :
    differential h' (differential h f) = 0 := by
  apply (toCochain_bijective (n := -r) (by lia)).1
  rw [← δ_toCochain (n := -q) (by lia), ← δ_toCochain (n := -p) (by lia), HomComplex.δ_δ, map_zero]

end MappingComplex

open MappingComplex

/-- The chain complex of abelian groups whose elements of degree `p` are the families of
morphisms of degree `p` from `M` to `N`. -/
def mappingComplex (M N : ChainComplex A ℤ) : ChainComplex AddCommGrpCat.{v} ℤ where
  X p := AddCommGrpCat.of (Family M N p)
  d p q := if h : q + 1 = p then AddCommGrpCat.ofHom (differential h) else 0
  shape p q h := dite_eq_right h
  d_comp_d' p q r h h' := by
    rw [dite_eq_left (show q + 1 = p from h), dite_eq_left (show r + 1 = q from h')]
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f =>
      differential_differential (show q + 1 = p from h) (show r + 1 = q from h') f)

/-- The differential of the mapping complex is the differential of families. -/
theorem mappingComplex_d_apply {M N : ChainComplex A ℤ} {p q : ℤ} (h : q + 1 = p)
    (f : Family M N p) : (mappingComplex M N).d p q f = differential h f :=
  congrArg (fun g : AddCommGrpCat.of (Family M N p) ⟶ AddCommGrpCat.of (Family M N q) => g f)
    (dite_eq_left h)

/-- A chain complex whose groups are identified with the groups of families, compatibly with the
differentials, is isomorphic to the mapping complex. -/
def isoMappingComplex {M N : ChainComplex A ℤ} (C : ChainComplex AddCommGrpCat.{v} ℤ)
    (e : ∀ p : ℤ, C.X p ≃+ Family M N p)
    (he : ∀ (p q : ℤ) (h : q + 1 = p) (x : C.X p), e q (C.d p q x) = differential h (e p x)) :
    C ≅ mappingComplex M N :=
  HomologicalComplex.Hom.isoOfComponents (fun p => (e p).toAddCommGrpIso) fun p q h => by
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
      (mappingComplex_d_apply h _).trans (he p q h x).symm)

end HigherAlgebra
