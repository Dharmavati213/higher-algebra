module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
public import Mathlib.CategoryTheory.Retract

/-!
# Normalizations of a simplicial object

Let `X` be a simplicial object of a preadditive category. Mathlib constructs an idempotent
endomorphism `PInfty` of the alternating face map complex `K[X]` and a homotopy from it to the
identity. A `Normalization` of `X` is a chain complex `L` with a splitting of this idempotent, that
is, with chain maps `i : L ⟶ K[X]` and `r : K[X] ⟶ L` such that `i ≫ r = 𝟙 L` and
`r ≫ i = PInfty`.

The normalized Moore complex is an example, and so is the complex obtained from a quasi-inverse of
the Dold–Kan construction. The following facts hold for every normalization.

* In degree `n + 1` the map `i` is a common kernel of the faces `d_1, …, d_{n + 1}`, and `r` is a
  common cokernel of the degeneracies. In degree `0` both are isomorphisms.
* The differential of `L` is the restriction of `d_0`. Conversely, a complex `L` with maps
  `L.X n ⟶ X _⦋n⦌` that have these properties is a normalization.
* The maps `i` and `r` are inverse homotopy equivalences.
* Two normalizations of `X` are isomorphic, compatibly with `i`. The isomorphism is natural if the
  inclusions `i` are.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial DoldKan

universe v u

namespace HigherAlgebra.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C]

section PInfty

variable {X : SimplicialObject C} {n : ℕ}

/-- A map is fixed by `PInfty` exactly when the faces `d_1, …, d_{n + 1}` kill it. -/
theorem comp_PInfty_f_eq_self_iff {Y : C} (φ : Y ⟶ X _⦋n + 1⦌) :
    φ ≫ PInfty.f (n + 1) = φ ↔ ∀ i : Fin (n + 1), φ ≫ X.δ i.succ = 0 := by
  rw [PInfty_f]
  exact comp_P_eq_self_iff.trans
    ⟨fun h i => h i (by lia), fun h i _ => h i⟩

/-- A map is fixed by `PInfty` exactly when it kills all degeneracies. -/
theorem PInfty_f_comp_eq_self_iff {Z : C} (φ : X _⦋n + 1⦌ ⟶ Z) :
    PInfty.f (n + 1) ≫ φ = φ ↔ ∀ i : Fin (n + 1), X.σ i ≫ φ = 0 := by
  rw [← degeneraciesVanish_succ_iff, degeneraciesVanish_iff_QInfty_f_comp]
  have h : PInfty.f (n + 1) ≫ φ + QInfty.f (n + 1) ≫ φ = φ := by
    rw [← Preadditive.add_comp, PInfty_f_add_QInfty_f]
    exact Category.id_comp φ
  constructor
  · intro h'
    rwa [h', add_eq_left] at h
  · intro h'
    rwa [h', add_zero] at h

/-- If the faces `d_1, …, d_{n + 1}` kill a map, then the differential of the alternating face map
complex acts on it as `d_0`. -/
theorem comp_d_eq_comp_δ_zero {n : ℕ} {Z : C} (φ : Z ⟶ X _⦋n + 1⦌)
    (h : ∀ i : Fin (n + 1), φ ≫ X.δ i.succ = 0) :
    φ ≫ K[X].d (n + 1) n = φ ≫ X.δ 0 := by
  rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_succ, Preadditive.comp_add,
    Preadditive.comp_sum, Fintype.sum_eq_zero _ fun i => by
      rw [Preadditive.comp_zsmul, h, smul_zero]]
  simp

end PInfty

/-- A normalization of a simplicial object `X` is a chain complex `L` with a splitting of the
idempotent `PInfty` of the alternating face map complex of `X`. -/
structure Normalization (X : SimplicialObject C) (L : ChainComplex C ℕ) extends
    Retract L K[X] where
  /-- The idempotent split by `i` and `r` is `PInfty`. -/
  r_i : r ≫ i = PInfty

namespace Normalization

attribute [reassoc (attr := simp)] r_i

variable {X Y : SimplicialObject C} {L M : ChainComplex C ℕ}

section Basic

variable (s : Normalization X L)

/-- The composite of `i` and `r` is the identity in every degree. -/
@[reassoc (attr := simp)]
theorem i_f_r_f (n : ℕ) : s.i.f n ≫ s.r.f n = 𝟙 _ :=
  HomologicalComplex.congr_hom s.retract n

/-- The composite of `r` and `i` is `PInfty` in every degree. -/
@[reassoc]
theorem r_f_i_f (n : ℕ) : s.r.f n ≫ s.i.f n = PInfty.f n :=
  HomologicalComplex.congr_hom s.r_i n

/-- The map `i` is fixed by `PInfty`. -/
@[reassoc (attr := simp)]
theorem i_PInfty : s.i ≫ PInfty = s.i := by
  rw [← s.r_i, s.retract_assoc]

/-- The map `r` is fixed by `PInfty`. -/
@[reassoc (attr := simp)]
theorem PInfty_r : PInfty ≫ s.r = s.r := by
  rw [← s.r_i, Category.assoc, s.retract, Category.comp_id]

/-- The map `i` is a monomorphism in every degree. -/
theorem mono_i_f (n : ℕ) : Mono (s.i.f n) :=
  mono_of_mono_fac (s.i_f_r_f n)

/-- The map `r` is an epimorphism in every degree. -/
theorem epi_r_f (n : ℕ) : Epi (s.r.f n) :=
  epi_of_epi_fac (s.i_f_r_f n)

/-- In degree `0` the map `i` is an isomorphism. -/
theorem isIso_i_f_zero : IsIso (s.i.f 0) :=
  ⟨s.r.f 0, s.i_f_r_f 0, s.r_f_i_f 0⟩

/-- In degree `0` the map `r` is an isomorphism. -/
theorem isIso_r_f_zero : IsIso (s.r.f 0) :=
  ⟨s.i.f 0, s.r_f_i_f 0, s.i_f_r_f 0⟩

/-- The maps into `X _⦋n + 1⦌` that factor through `i` are those killed by the faces
`d_1, …, d_{n + 1}`. -/
theorem exists_comp_i_f_iff (n : ℕ) {Z : C} (φ : Z ⟶ X _⦋n + 1⦌) :
    (∃ g : Z ⟶ L.X (n + 1), g ≫ s.i.f (n + 1) = φ) ↔
      ∀ i : Fin (n + 1), φ ≫ X.δ i.succ = 0 := by
  rw [← comp_PInfty_f_eq_self_iff, ← s.r_f_i_f]
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro h
    exact ⟨φ ≫ s.r.f (n + 1), by rwa [Category.assoc]⟩

/-- The maps out of `X _⦋n + 1⦌` that factor through `r` are those that kill all degeneracies. -/
theorem exists_r_f_comp_iff (n : ℕ) {Z : C} (φ : X _⦋n + 1⦌ ⟶ Z) :
    (∃ g : L.X (n + 1) ⟶ Z, s.r.f (n + 1) ≫ g = φ) ↔
      ∀ i : Fin (n + 1), X.σ i ≫ φ = 0 := by
  rw [← PInfty_f_comp_eq_self_iff, ← s.r_f_i_f]
  constructor
  · rintro ⟨g, rfl⟩
    simp
  · intro h
    exact ⟨s.i.f (n + 1) ≫ φ, by rwa [← Category.assoc]⟩

/-- The faces `d_1, …, d_{n + 1}` kill `i`. -/
@[reassoc]
theorem i_f_δ_succ (n : ℕ) (i : Fin (n + 1)) : s.i.f (n + 1) ≫ X.δ i.succ = 0 :=
  (s.exists_comp_i_f_iff n _).1 ⟨𝟙 _, Category.id_comp _⟩ i

/-- The map `r` kills the degeneracies. -/
@[reassoc]
theorem σ_r_f (n : ℕ) (i : Fin (n + 1)) : X.σ i ≫ s.r.f (n + 1) = 0 :=
  (s.exists_r_f_comp_iff n _).1 ⟨𝟙 _, Category.comp_id _⟩ i

/-- The map `r` is the only chain map that kills the degeneracies and is a left inverse of `i`. -/
theorem eq_r (v : K[X] ⟶ L) (h : ∀ (n : ℕ) (i : Fin (n + 1)), X.σ i ≫ v.f (n + 1) = 0)
    (h' : s.i ≫ v = 𝟙 L) : v = s.r := by
  have hv : PInfty ≫ v = v := by
    ext n
    cases n with
    | zero => exact Category.id_comp _
    | succ n => exact (PInfty_f_comp_eq_self_iff _).2 (h n)
  rw [← hv, ← s.r_i, Category.assoc, h', Category.comp_id]

end Basic

section Differential

/-- The differential of a normalization is the restriction of `d_0`. -/
theorem d_i_f (s : Normalization X L) (n : ℕ) :
    L.d (n + 1) n ≫ s.i.f n = s.i.f (n + 1) ≫ X.δ 0 := by
  rw [← comp_d_eq_comp_δ_zero _ (s.i_f_δ_succ n)]
  exact (s.i.comm (n + 1) n).symm

/-- A family of maps `j n : L.X n ⟶ X _⦋n⦌` is the map `i` of a normalization exactly when it has
the following properties. The map `j 0` is an isomorphism, the map `j (n + 1)` is a common kernel
of the faces `d_1, …, d_{n + 1}`, and the differential of `L` is the restriction of `d_0`. -/
theorem exists_i_f_eq_iff (j : ∀ n, L.X n ⟶ X _⦋n⦌) :
    (∃ s : Normalization X L, ∀ n, s.i.f n = j n) ↔
      IsIso (j 0) ∧
      (∀ n, Mono (j (n + 1)) ∧ ∀ (Z : C) (φ : Z ⟶ X _⦋n + 1⦌),
        (∃ g : Z ⟶ L.X (n + 1), g ≫ j (n + 1) = φ) ↔
          ∀ i : Fin (n + 1), φ ≫ X.δ i.succ = 0) ∧
      ∀ n, L.d (n + 1) n ≫ j n = j (n + 1) ≫ X.δ 0 := by
  constructor
  · rintro ⟨s, hs⟩
    obtain rfl : (fun n => s.i.f n) = j := funext hs
    exact ⟨s.isIso_i_f_zero, fun n => ⟨s.mono_i_f _, fun _ => s.exists_comp_i_f_iff n⟩, s.d_i_f⟩
  · rintro ⟨h0, h1, hd⟩
    have hj : ∀ n, Mono (j n)
      | 0 => inferInstance
      | n + 1 => (h1 n).1
    have hP : ∀ n, j n ≫ PInfty.f n = j n
      | 0 => Category.comp_id _
      | n + 1 => (comp_PInfty_f_eq_self_iff _).2 (((h1 n).2 _ _).1 ⟨𝟙 _, Category.id_comp _⟩)
    have hr : ∀ n, ∃ g : X _⦋n⦌ ⟶ L.X n, g ≫ j n = PInfty.f n
      | 0 => ⟨inv (j 0), IsIso.inv_hom_id _⟩
      | n + 1 => ((h1 n).2 _ _).2 ((comp_PInfty_f_eq_self_iff _).1 (PInfty_f_idem (n + 1)))
    choose r hr using hr
    let i : L ⟶ K[X] :=
      { f := j
        comm' := by
          rintro _ n rfl
          exact (comp_d_eq_comp_δ_zero _ (((h1 n).2 _ _).1 ⟨𝟙 _, Category.id_comp _⟩)).trans
            (hd n).symm }
    have hi (n : ℕ) : j (n + 1) ≫ K[X].d (n + 1) n = L.d (n + 1) n ≫ j n := i.comm (n + 1) n
    refine ⟨{ i := i
              r := { f := r, comm' := ?_ }
              retract := ?_
              r_i := ?_ }, fun _ => rfl⟩
    · rintro _ n rfl
      rw [← cancel_mono (j n), Category.assoc, ← hi, ← Category.assoc, hr, Category.assoc, hr]
      exact (PInfty (X := X)).comm (n + 1) n
    · ext n
      change j n ≫ r n = 𝟙 _
      rw [← cancel_mono (j n), Category.assoc, hr, hP, Category.id_comp]
    · ext n
      exact hr n

end Differential

section Homotopy

variable (s : Normalization X L)

/-- A normalization is homotopy equivalent to the alternating face map complex. -/
@[simps hom inv]
noncomputable def homotopyEquiv : HomotopyEquiv L K[X] where
  hom := s.i
  inv := s.r
  homotopyHomInvId := .ofEq s.retract
  homotopyInvHomId := .trans (.ofEq s.r_i) (homotopyPInftyToId X)

variable [∀ n, L.HasHomology n] [∀ n, K[X].HasHomology n]

/-- The inclusion of a normalization is a quasi-isomorphism. -/
theorem quasiIso_i : QuasiIso s.i :=
  s.homotopyEquiv.quasiIso_hom

/-- The projection to a normalization is a quasi-isomorphism. -/
theorem quasiIso_r : QuasiIso s.r :=
  s.homotopyEquiv.quasiIso_inv

end Homotopy

section Functoriality

/-- Transport of a normalization along an isomorphism of simplicial objects. -/
@[simps i r]
def map (s : Normalization X L) (e : X ≅ Y) : Normalization Y L where
  i := s.i ≫ AlternatingFaceMapComplex.map e.hom
  r := AlternatingFaceMapComplex.map e.inv ≫ s.r
  retract := by
    have h : AlternatingFaceMapComplex.map e.hom ≫ AlternatingFaceMapComplex.map e.inv = 𝟙 _ :=
      ((alternatingFaceMapComplex C).mapIso e).hom_inv_id
    rw [Category.assoc, reassoc_of% h, s.retract]
  r_i := by
    have h : AlternatingFaceMapComplex.map e.inv ≫ AlternatingFaceMapComplex.map e.hom = 𝟙 _ :=
      ((alternatingFaceMapComplex C).mapIso e).inv_hom_id
    have h' : AlternatingFaceMapComplex.map e.inv ≫ PInfty =
        PInfty ≫ AlternatingFaceMapComplex.map e.inv := (natTransPInfty C).naturality e.inv
    rw [Category.assoc, s.r_i_assoc, reassoc_of% h', h, Category.comp_id]

/-- Transport of a normalization along an isomorphism of chain complexes. -/
@[simps i r]
def ofIso (s : Normalization X L) (e : M ≅ L) : Normalization X M where
  i := e.hom ≫ s.i
  r := s.r ≫ e.inv
  r_i := by simp

variable {f : X ⟶ Y} {g : L ⟶ M}

/-- A map of chain complexes that is compatible with `i` is compatible with `r`. -/
theorem r_naturality (s : Normalization X L) (t : Normalization Y M)
    (h : g ≫ t.i = s.i ≫ AlternatingFaceMapComplex.map f) :
    AlternatingFaceMapComplex.map f ≫ t.r = s.r ≫ g := by
  have h' : AlternatingFaceMapComplex.map f ≫ PInfty =
      PInfty ≫ AlternatingFaceMapComplex.map f := (natTransPInfty C).naturality f
  rw [← t.PInfty_r, reassoc_of% h', ← s.r_i, Category.assoc, ← reassoc_of% h, t.retract,
    Category.comp_id]

/-- Two normalizations of `X` are isomorphic. -/
@[simps]
def iso (s : Normalization X L) (t : Normalization X M) : L ≅ M where
  hom := s.i ≫ t.r
  inv := t.i ≫ s.r
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The isomorphism between two normalizations is compatible with the inclusions. -/
@[reassoc (attr := simp)]
theorem iso_hom_i (s : Normalization X L) (t : Normalization X M) :
    (s.iso t).hom ≫ t.i = s.i := by
  simp

variable {J : Type*} [Category* J] {F : J ⥤ SimplicialObject C} {G G' : J ⥤ ChainComplex C ℕ}

/-- Two functors with values in chain complexes are isomorphic if they are normalizations of the
same functor with values in simplicial objects, naturally with respect to the inclusions. -/
@[simps!]
def natIso (s : ∀ a, Normalization (F.obj a) (G.obj a))
    (t : ∀ a, Normalization (F.obj a) (G'.obj a))
    (hs : ∀ ⦃a b⦄ (f : a ⟶ b),
      G.map f ≫ (s b).i = (s a).i ≫ AlternatingFaceMapComplex.map (F.map f))
    (ht : ∀ ⦃a b⦄ (f : a ⟶ b),
      G'.map f ≫ (t b).i = (t a).i ≫ AlternatingFaceMapComplex.map (F.map f)) : G ≅ G' :=
  NatIso.ofComponents (fun a => (s a).iso (t a)) fun {a b} f => by
    rw [iso_hom, iso_hom, reassoc_of% hs f, (t a).r_naturality (t b) (ht f), Category.assoc]

end Functoriality

end Normalization

end HigherAlgebra.DoldKan
