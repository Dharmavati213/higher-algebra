module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.Data.Finset.NatAntidiagonal

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Example 1.2.3.26. Let `A` be a monoidal category which is additive and
idempotent complete, such that `X ⊗ -` and `- ⊗ X` preserve finite products for every `X`.

First, the nonnegatively graded complexes in `A` have a monoidal structure. It is described by maps
`ι K L p q m` from `K_p ⊗ L_q` to the term of degree `m = p + q` of `K ⊗ L` and by an isomorphism
`u` from the unit of `A` to the term of degree `0` of the unit complex, as follows.
* The complex `K ⊗ L` is the value of the extension of `⊗` to complexes in Remark 1.2.3.21, for two
  variables. The `ι` exhibit its term of degree `m` as the direct sum of the `K_p ⊗ L_q`. The
  differential is `d ⊗ 1` plus `1 ⊗ d` with the sign `(-1) ^ p`. The terms which would lower the
  degree `0` are omitted, and the condition `p - 1 + q = m` says exactly this. Chain maps act
  summand by summand.
* The unit complex is the unit of `A` in degree `0` and zero in the other degrees.
* The associativity isomorphism of complexes is that of `A` on each summand, without a sign.
* The left and right unit isomorphisms are those of `A`, after `u`.
These formulas determine the structure up to a unique isomorphism compatible with `ι` and `u`.
Mathlib's monoidal structure on `HomologicalComplex` is an example.

Second, the unnormalized chain functor `C` is oplax monoidal for the pointwise tensor product of
simplicial objects. Its map `C (X ⊗ Y) ⟶ C X ⊗ C Y` is the Alexander–Whitney map. In degree `m` it
is the sum over `p + q = m` of the tensor products of `front^* : X_m ⟶ X_p` and `back^* : Y_m ⟶
Y_q`. Here `front` is the inclusion of the first `p + 1` vertices of `[m]`, and `back` is the
inclusion of the last `q + 1` vertices. The map on units is `u` in degree `0`. The compatibility
with the associativity and unit isomorphisms, and naturality, are part of Mathlib's
`OplaxMonoidal`.

Third, let `N` be a normalized chain complex functor, given as a quasi-inverse of the Dold–Kan
functor `DK` with an isomorphism `e`, as in Remark 1.2.3.15, and let `V : C ⟶ N` be the projection
of Remark 1.2.3.16. Then `N` is oplax monoidal, and its maps form commutative squares with those of
`C` and with `V`. Since `V` is a split epimorphism in each degree, this determines them. So the map
`N (X ⊗ Y) ⟶ N X ⊗ N Y` is the normalized Alexander–Whitney map of Construction 1.2.3.22.

Fourth, `DK` is lax monoidal. The structure is the one which corresponds to that of `N`. The map
`DK K ⊗ DK L ⟶ DK (K ⊗ L)` is `e⁻¹`, followed by `DK` of the Alexander–Whitney map of `DK K` and
`DK L` and of the isomorphisms `n : N (DK K) ≅ K` and `N (DK L) ≅ L`. Here `n` is the isomorphism
such that `DK` sends `n` at `K` to `e` at `DK K`. The same lax monoidal structure works for every
choice of `N` and `e`.

A left-lax monoidal functor in the sense of the source has maps `F (X ⊗ Y) ⟶ F X ⊗ F Y`, which is
Mathlib's `OplaxMonoidal`. A right-lax monoidal functor has maps `F X ⊗ F Y ⟶ F (X ⊗ Y)`, which is
Mathlib's `LaxMonoidal`. The complex `C X` is Mathlib's `alternatingFaceMapComplex`, `DK` is
Mathlib's `Γ₀`, and nonnegatively graded complexes are taken as `ChainComplex A ℕ`. Additivity of a
category is read as a `Preadditive` structure and finite biproducts. -/
def alexanderWhitneyMonoidal : Prop :=
  ∀ (A : Type u) [Category.{v} A] [MonoidalCategory A] [Preadditive A] [HasFiniteBiproducts A]
    [IsIdempotentComplete A],
    (∀ X : A, PreservesFiniteProducts (tensorLeft X)) →
    (∀ X : A, PreservesFiniteProducts (tensorRight X)) →
    let _ : MonoidalCategory (SimplicialObject A) :=
      Monoidal.functorCategoryMonoidal (C := SimplexCategoryᵒᵖ) (D := A)
    let C : SimplicialObject A ⥤ ChainComplex A ℕ := AlgebraicTopology.alternatingFaceMapComplex A
    let DK : ChainComplex A ℕ ⥤ SimplicialObject A := AlgebraicTopology.DoldKan.Γ₀
    let front (p q m : ℕ) (h : p + q = m) : ⦋p⦌ ⟶ ⦋m⦌ :=
      SimplexCategory.mkHom
        { toFun := fun j => ⟨j, by omega⟩
          monotone' := fun _ _ h => h }
    let back (p q m : ℕ) (h : p + q = m) : ⦋q⦌ ⟶ ⦋m⦌ :=
      SimplexCategory.mkHom
        { toFun := fun j => ⟨p + j, by omega⟩
          monotone' := fun _ _ h => Fin.mk_le_mk.2 (Nat.add_le_add_left h p) }
    ∃ (_ : MonoidalCategory (ChainComplex A ℕ))
      (ι : ∀ (K L : ChainComplex A ℕ) (p q m : ℕ), p + q = m → (K.X p ⊗ L.X q ⟶ (K ⊗ L).X m))
      (u : 𝟙_ A ≅ (𝟙_ (ChainComplex A ℕ)).X 0),
      (∀ (K L : ChainComplex A ℕ) (m : ℕ),
        Nonempty (IsColimit (Cofan.mk ((K ⊗ L).X m)
          fun p : {p : ℕ × ℕ // p.1 + p.2 = m} => ι K L p.1.1 p.1.2 m p.2))) ∧
      (∀ (K L : ChainComplex A ℕ) (p q m : ℕ) (h : p + q = m + 1),
        ι K L p q (m + 1) h ≫ (K ⊗ L).d (m + 1) m =
          (if h : p - 1 + q = m then K.d p (p - 1) ▷ L.X q ≫ ι K L (p - 1) q m h else 0) +
          if h : p + (q - 1) = m then
            (-1 : ℤ) ^ p • K.X p ◁ L.d q (q - 1) ≫ ι K L p (q - 1) m h
          else 0) ∧
      (∀ {K K' L L' : ChainComplex A ℕ} (f : K ⟶ K') (g : L ⟶ L') (p q m : ℕ) (h : p + q = m),
        ι K L p q m h ≫ (f ⊗ₘ g).f m = (f.f p ⊗ₘ g.f q) ≫ ι K' L' p q m h) ∧
      (∀ m : ℕ, IsZero ((𝟙_ (ChainComplex A ℕ)).X (m + 1))) ∧
      (∀ (K L M : ChainComplex A ℕ) (p q r a b m : ℕ) (h₁ : p + q = a) (h₂ : a + r = m)
          (h₃ : q + r = b) (h₄ : p + b = m),
        ι K L p q a h₁ ▷ M.X r ≫ ι (K ⊗ L) M a r m h₂ ≫ (α_ K L M).hom.f m =
          (α_ (K.X p) (L.X q) (M.X r)).hom ≫
            K.X p ◁ ι L M q r b h₃ ≫ ι K (L ⊗ M) p b m h₄) ∧
      (∀ (K : ChainComplex A ℕ) (m : ℕ),
        u.hom ▷ K.X m ≫ ι (𝟙_ _) K 0 m m (zero_add m) ≫ (λ_ K).hom.f m = (λ_ (K.X m)).hom) ∧
      (∀ (K : ChainComplex A ℕ) (m : ℕ),
        K.X m ◁ u.hom ≫ ι K (𝟙_ _) m 0 m (add_zero m) ≫ (ρ_ K).hom.f m = (ρ_ (K.X m)).hom) ∧
      ∃ (_ : C.OplaxMonoidal) (_ : DK.LaxMonoidal),
        (∀ (X Y : SimplicialObject A) (m : ℕ),
          (Functor.OplaxMonoidal.δ C X Y).f m =
            ∑ p ∈ (Finset.antidiagonal m).attach,
              (X.map (front p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)).op ⊗ₘ
                Y.map (back p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)).op) ≫
                ι (C.obj X) (C.obj Y) p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)) ∧
        (Functor.OplaxMonoidal.η C).f 0 = u.hom ∧
        ∀ (N : SimplicialObject A ⥤ ChainComplex A ℕ) (e : N ⋙ DK ≅ 𝟭 (SimplicialObject A)),
          ∃ (V : C ⟶ N) (n : DK ⋙ N ≅ 𝟭 (ChainComplex A ℕ)) (_ : N.OplaxMonoidal),
            (∀ (X : SimplicialObject A) (m : ℕ), (V.app X).f m =
              (e.inv.app X).app (op ⦋m⦌) ≫
                (AlgebraicTopology.DoldKan.Γ₀.splitting (N.obj X)).πSummand
                  (SimplicialObject.Splitting.IndexSet.id (op ⦋m⦌))) ∧
            (∀ X Y : SimplicialObject A,
              V.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ N X Y =
                Functor.OplaxMonoidal.δ C X Y ≫ (V.app X ⊗ₘ V.app Y)) ∧
            V.app (𝟙_ _) ≫ Functor.OplaxMonoidal.η N = Functor.OplaxMonoidal.η C ∧
            (∀ K : ChainComplex A ℕ, DK.map (n.hom.app K) = e.hom.app (DK.obj K)) ∧
            (∀ K L : ChainComplex A ℕ,
              Functor.LaxMonoidal.μ DK K L =
                e.inv.app (DK.obj K ⊗ DK.obj L) ≫
                  DK.map (Functor.OplaxMonoidal.δ N (DK.obj K) (DK.obj L) ≫
                    (n.hom.app K ⊗ₘ n.hom.app L))) ∧
            Functor.LaxMonoidal.ε DK =
              e.inv.app (𝟙_ _) ≫ DK.map (Functor.OplaxMonoidal.η N)

end HASpec
