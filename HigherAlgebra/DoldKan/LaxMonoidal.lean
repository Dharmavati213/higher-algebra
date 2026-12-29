module

public import HigherAlgebra.DGCategory.Monoidal
public import HigherAlgebra.DoldKan.NormalizedFamilies
public import HigherAlgebra.Monoidal.LaxMonoidalOfIso

/-!
# The Dold–Kan construction is lax monoidal

Let `k` be a commutative ring, and let the category of chain complexes of `k`-modules indexed by the
integers have a monoidal structure. We assume that the tensor product `M ⊗ N` has a pairing of `M`
and `N` with the Leibniz rule, that the unit has an element `u` of degree `0` with differential
zero, and that the maps of the monoidal structure have the usual formulas on products of elements.
This is the structure `ComplexTensorPairing`. The usual tensor product of chain complexes is an
example, see `ModuleComplex.complexTensorPairing`.

Then the functor `M ↦ normalizedFamilies M` to simplicial sets is lax monoidal. The unit map is the
point of the cycle `u`, and the tensor map is the Alexander–Whitney product. If `τ M` is the
truncation of `M` to degrees `≥ 0`, naturally in `M`, then the functor that takes `M` to the
simplicial set underlying the Dold–Kan construction of `τ M` is isomorphic to
`M ↦ normalizedFamilies M`, see `gammaFunctorIso`. So it is lax monoidal, too.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open CategoryTheory.SimplicialObject HigherAlgebra.Homology
open scoped Simplicial

universe v u

namespace HigherAlgebra.DoldKan

/-- A description of a monoidal structure on chain complexes by products of elements. -/
structure ComplexTensorPairing (k : Type u) [CommRing k]
    [MonoidalCategory (ChainComplex (ModuleCat.{v} k) ℤ)] where
  /-- The product of an element of `M` and an element of `N`. -/
  mul : ∀ M N : ChainComplex (ModuleCat.{v} k) ℤ, ComplexPairing M N (M ⊗ N)
  /-- The unit element. -/
  unit : (𝟙_ (ChainComplex (ModuleCat.{v} k) ℤ)).X 0
  /-- The Leibniz rule. -/
  isLeibniz : ∀ M N, (mul M N).IsLeibniz
  /-- The unit element is a cycle. -/
  d_unit : (𝟙_ (ChainComplex (ModuleCat.{v} k) ℤ)).d 0 (-1) unit = 0
  /-- The tensor product of two chain maps. -/
  tensorHom_mul : ∀ {M M' N N' : ChainComplex (ModuleCat.{v} k) ℤ} (φ : M ⟶ M') (ψ : N ⟶ N')
    ⦃p q n : ℤ⦄ (h : p + q = n) (x : M.X p) (y : N.X q),
    (φ ⊗ₘ ψ).f n (mul M N h x y) = mul M' N' h (φ.f p x) (ψ.f q y)
  /-- The associator. -/
  associator_mul : ∀ (M N P : ChainComplex (ModuleCat.{v} k) ℤ) ⦃p q r a b n : ℤ⦄ (hpq : p + q = a)
    (hqr : q + r = b) (ha : a + r = n) (hb : p + b = n) (x : M.X p) (y : N.X q) (z : P.X r),
    (α_ M N P).hom.f n (mul (M ⊗ N) P ha (mul M N hpq x y) z) =
      mul M (N ⊗ P) hb x (mul N P hqr y z)
  /-- The left unitor. -/
  leftUnitor_mul : ∀ (M : ChainComplex (ModuleCat.{v} k) ℤ) ⦃p : ℤ⦄ (x : M.X p),
    (λ_ M).hom.f p (mul _ M (zero_add p) unit x) = x
  /-- The right unitor. -/
  rightUnitor_mul : ∀ (M : ChainComplex (ModuleCat.{v} k) ℤ) ⦃p : ℤ⦄ (x : M.X p),
    (ρ_ M).hom.f p (mul M _ (add_zero p) x unit) = x

open scoped HigherAlgebra.ModuleComplex in
/-- The usual tensor product of chain complexes of modules is described by the pairings
`tensorMk M N` and the generator `unitGen k` of the unit. -/
noncomputable def _root_.HigherAlgebra.ModuleComplex.complexTensorPairing (k : Type u)
    [CommRing k] : ComplexTensorPairing.{max u v} k where
  mul := tensorMk
  unit := unitGen.{v} k
  isLeibniz M N := (isTensor_tensorMk M N).isLeibniz
  d_unit := congrArg (fun f => f.hom (unitGen.{v} k)) (unitComplex_d.{v} 0 (-1))
  tensorHom_mul φ ψ _ _ _ := tensorComplexMap_tensorMk φ ψ
  associator_mul _ _ _ _ _ _ _ _ _ := tensorComplexAssoc_tensorMk
  leftUnitor_mul _ _ := tensorComplexLeftUnitor_tensorMk _
  rightUnitor_mul _ _ := tensorComplexRightUnitor_tensorMk _

variable {k : Type u} [CommRing k]

namespace ComplexTensorPairing

variable [MonoidalCategory (ChainComplex (ModuleCat.{v} k) ℤ)] (t : ComplexTensorPairing.{v} k)

/-- The simplicial sets of normalized families form a lax monoidal functor. -/
@[implicit_reducible]
def laxMonoidal : (normalizedFamiliesFunctor.{v} k).LaxMonoidal where
  ε := normalizedFamiliesUnit t.unit t.d_unit
  μ M N := normalizedFamiliesProd (t.mul M N) (t.isLeibniz M N)
  μ_natural_left f X' := normalizedFamilies_hom_ext fun n x => Eq.symm <|
    SimplexFamily.map_prod_eq (f := f) (g := 𝟙 X') (fun p q m h x y => by
      rw [← tensorHom_id]; exact t.tensorHom_mul f (𝟙 X') h x y) x.1.1 x.2.1
  μ_natural_right X' f := normalizedFamilies_hom_ext fun n x => Eq.symm <|
    SimplexFamily.map_prod_eq (f := 𝟙 X') (g := f) (fun p q m h x y => by
      rw [← id_tensorHom]; exact t.tensorHom_mul (𝟙 X') f h x y) x.1.1 x.2.1
  associativity X Y Z := normalizedFamilies_hom_ext fun n x =>
    (SimplexFamily.map_prod _ _ _ _).trans (SimplexFamily.prod_assoc (fun _ _ _ _ _ _ h1 h2 h3 h4 =>
      t.associator_mul X Y Z h1 h2 h3 h4) x.1.1.1 x.1.2.1 x.2.1)
  left_unitality X := normalizedFamilies_hom_ext fun n x =>
    ((SimplexFamily.map_prod _ _ _ _).trans
      (SimplexFamily.unit_prod (t.leftUnitor_mul X) x.2.1)).symm
  right_unitality X := normalizedFamilies_hom_ext fun n x =>
    ((SimplexFamily.map_prod _ _ _ _).trans
      (SimplexFamily.prod_unit (t.rightUnitor_mul X) x.1.1)).symm

end ComplexTensorPairing

section Truncation

variable {τ : ChainComplex (ModuleCat.{v} k) ℤ ⥤ ChainComplex AddCommGrpCat.{v} ℕ}
  {i : ∀ (M : ChainComplex (ModuleCat.{v} k) ℤ) (n : ℕ), (τ.obj M).X n →+ M.X (n : ℤ)}
  (hi : ∀ M, IsTruncation M (τ.obj M) (i M))
  (hτ : ∀ {M N : ChainComplex (ModuleCat.{v} k) ℤ} (φ : M ⟶ N) (n : ℕ) (x : (τ.obj M).X n),
    i N n ((τ.map φ).f n x) = φ.f n (i M n x))

/-- If `τ M` is the truncation of `M` to degrees `≥ 0`, naturally in `M`, then the simplicial set
underlying the Dold–Kan construction of `τ M` is naturally isomorphic to the simplicial set of
normalized families in `M`. -/
noncomputable def gammaFunctorIso :
    τ ⋙ Γ₀ ⋙ (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v}) ≅
      normalizedFamiliesFunctor.{v} k :=
  NatIso.ofComponents (fun M => gammaIso (hi M)) fun {M N} φ =>
    normalizedFamilies_hom_ext fun _ y => gammaEquiv_naturality (hi M) (hi N) φ (τ.map φ) (hτ φ) y

variable [MonoidalCategory (ChainComplex (ModuleCat.{v} k) ℤ)] (t : ComplexTensorPairing.{v} k)

include hτ in
/-- The Dold–Kan construction of the truncation to degrees `≥ 0` is a lax monoidal functor to
simplicial sets. The unit map has the family of the unit element, and the tensor map takes two
simplices to the simplex whose family is the Alexander–Whitney product of their families. -/
theorem exists_laxMonoidal_gamma :
    ∃ L : (τ ⋙ Γ₀ ⋙
        (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).LaxMonoidal,
      (∀ (n : ℕ) (z : (𝟙_ SSet.{v}) _⦋n⦌),
        (gammaEquiv (hi _) n (L.ε.app (op ⦋n⦌) z)).1 = SimplexFamily.unit n t.unit) ∧
      ∀ (M N : ChainComplex (ModuleCat.{v} k) ℤ) (n : ℕ) (x : (Γ₀.obj (τ.obj M)) _⦋n⦌)
        (y : (Γ₀.obj (τ.obj N)) _⦋n⦌),
        (gammaEquiv (hi _) n ((L.μ M N).app (op ⦋n⦌) (x, y))).1 =
          SimplexFamily.prod (t.mul M N) (gammaEquiv (hi M) n x).1 (gammaEquiv (hi N) n y).1 :=
  letI := t.laxMonoidal
  ⟨laxMonoidalOfIso (gammaFunctorIso hi hτ).symm,
    fun n _ => congrArg Subtype.val ((gammaEquiv (hi _) n).apply_symm_apply _),
    fun _ _ n _ _ => congrArg Subtype.val ((gammaEquiv (hi _) n).apply_symm_apply _)⟩

end Truncation

end HigherAlgebra.DoldKan
