module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import Mathlib.AlgebraicTopology.DoldKan.SplitSimplicialObject
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open scoped Simplicial

universe v u

namespace HASpec

/-- Higher Algebra, Example 1.2.3.27. The property `Lat` of abelian groups holds for those which are
isomorphic to `ℤ^n` for some `n ≥ 0`. The category of lattices is the full subcategory `Lat`.
Abelian groups are objects of `ModuleCat ℤ`. Lattices are taken in universe `0`. This loses nothing,
since lattices in any universe form an equivalent category. The object `Z` is `ℤ`, `pow n` is `ℤ^n`,
and `coord n i` is the `i`th coordinate inclusion.

A functor `T : Lat × A ⥤ A` is multi-additive if it preserves finite direct sums in each variable.
To make the printed uniqueness true, `T` is considered together with an isomorphism `r : ℤ ⊗ a ≅
a`, natural in `a`. Without naturality the values on objects do not determine `T` in general. One
can compose with an additive autoequivalence of `A` which fixes every object up to isomorphism but
is not isomorphic to the identity, for example complex conjugation on complex vector spaces.

The claims are as follows.
* Lattices form an additive and idempotent complete category.
* The usual tensor product of lattices is a lattice. This gives the functor `t`, with an
  isomorphism `θ` to the tensor product of abelian groups. It is multi-additive, and with the usual
  isomorphism `rt : ℤ ⊗ L ≅ L` it is the functor of this example for `A = Lat`.
* For every additive category `A` there is a multi-additive functor `T` with an isomorphism `r`.
* For every such pair the maps `a ≅ ℤ ⊗ a ⟶ ℤ^n ⊗ a` given by the coordinate inclusions exhibit
  `ℤ^n ⊗ a` as the direct sum of `n` copies of `a`. This is the printed formula on objects.
* For any two such pairs `(T, r)` and `(T', r')` there is exactly one isomorphism from `T` to `T'`
  which is compatible with `r` and `r'`.
* There is an associativity isomorphism `α : (L' ⊗ L) ⊗ a ≅ L' ⊗ (L ⊗ a)`, natural in all
  variables. It is the only one which for `L' = ℤ` is compatible with `r` and `rt`. The source
  leaves it implicit.

Now let `A` be idempotent complete. The functors `TC` and `tC` with the inclusions `ι` and `ιt` are
the extensions of `T` and `t` to nonnegatively graded complexes, described as in Remark 1.2.3.21
for two variables. There is an isomorphism `κ` between the two threefold tensor products of
complexes. It is `α` on each summand, without a sign, and this determines it.

Let `NL` and `NA` be normalized chain complex functors, given as quasi-inverses of the Dold–Kan
construction `Γ₀` with isomorphisms `eL` and `eA`, and let `VL` and `VA` be the projections from
the unnormalized complexes, as in Remark 1.2.3.16. The Alexander–Whitney maps are described as in
Construction 1.2.3.22. The unnormalized maps `c` and `ct` are the sums over `p + q = m` of the maps
given by the first `p + 1` and by the last `q + 1` vertices of `[m]`. The normalized maps `b` for
`T` and `bt` for `t` form commutative squares with them. The projections are split epimorphisms in
each degree, so this determines `b` and `bt`. The map `b L X` is the printed map `N (L ⊗ X) ⟶ N L ⊗
N X`.

The last claim is the printed square for simplicial lattices `L'` and `L` and a simplicial object
`X` of `A`. Its upper right composite starts from `L' ⊗ (L ⊗ X)` and its lower left composite from
`(L' ⊗ L) ⊗ X`. The corners are identified by `α` and `κ`, which the source does not write.

Nonnegatively graded complexes are taken as `ChainComplex _ ℕ`. Additivity of a category is read as
a `Preadditive` structure and finite biproducts. -/
def latticeTensorAlexanderWhitney : Prop :=
  ∀ (Lat : ObjectProperty (ModuleCat.{0} ℤ))
    (hLat : ∀ M, Lat M ↔ ∃ n : ℕ, Nonempty (M ≃ₗ[ℤ] (Fin n → ℤ))),
    let Z : Lat.FullSubcategory :=
      ⟨ModuleCat.of ℤ ℤ, (hLat _).2 ⟨1, ⟨(LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm⟩⟩⟩
    let pow (n : ℕ) : Lat.FullSubcategory :=
      ⟨ModuleCat.of ℤ (Fin n → ℤ), (hLat _).2 ⟨n, ⟨LinearEquiv.refl ℤ _⟩⟩⟩
    let coord (n : ℕ) (i : Fin n) : Z ⟶ pow n :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.single ℤ (fun _ => ℤ) i))
    let front (p q m : ℕ) (h : p + q = m) : ⦋p⦌ ⟶ ⦋m⦌ :=
      SimplexCategory.mkHom
        { toFun := fun j => ⟨j, by omega⟩
          monotone' := fun _ _ h => h }
    let back (p q m : ℕ) (h : p + q = m) : ⦋q⦌ ⟶ ⦋m⦌ :=
      SimplexCategory.mkHom
        { toFun := fun j => ⟨p + j, by omega⟩
          monotone' := fun _ _ h => Fin.mk_le_mk.2 (Nat.add_le_add_left h p) }
    ∃ _ : HasFiniteBiproducts Lat.FullSubcategory, IsIdempotentComplete Lat.FullSubcategory ∧
    ∃ (t : Lat.FullSubcategory × Lat.FullSubcategory ⥤ Lat.FullSubcategory)
      (θ : t ⋙ Lat.ι ≅ Lat.ι.prod Lat.ι ⋙ tensor (ModuleCat.{0} ℤ))
      (rt : Prod.sectR Z Lat.FullSubcategory ⋙ t ≅ 𝟭 Lat.FullSubcategory),
      (∀ L, PreservesFiniteCoproducts (Prod.sectR L Lat.FullSubcategory ⋙ t)) ∧
      (∀ L, PreservesFiniteCoproducts (Prod.sectL Lat.FullSubcategory L ⋙ t)) ∧
      (∀ L, Lat.ι.map (rt.hom.app L) = θ.hom.app (Z, L) ≫ (λ_ L.obj).hom) ∧
    ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
      (∃ T : Lat.FullSubcategory × A ⥤ A,
        (∀ L, PreservesFiniteCoproducts (Prod.sectR L A ⋙ T)) ∧
        (∀ a, PreservesFiniteCoproducts (Prod.sectL Lat.FullSubcategory a ⋙ T)) ∧
        Nonempty (Prod.sectR Z A ⋙ T ≅ 𝟭 A)) ∧
      ∀ (T : Lat.FullSubcategory × A ⥤ A) (r : Prod.sectR Z A ⋙ T ≅ 𝟭 A),
        (∀ L, PreservesFiniteCoproducts (Prod.sectR L A ⋙ T)) →
        (∀ a, PreservesFiniteCoproducts (Prod.sectL Lat.FullSubcategory a ⋙ T)) →
        (∀ (n : ℕ) (a : A), Nonempty (IsColimit (Cofan.mk (T.obj (pow n, a))
          fun i : Fin n => r.inv.app a ≫ T.map (X := (Z, a)) (Y := (pow n, a)) (coord n i, 𝟙 a)))) ∧
        (∀ (T' : Lat.FullSubcategory × A ⥤ A) (r' : Prod.sectR Z A ⋙ T' ≅ 𝟭 A),
          (∀ L, PreservesFiniteCoproducts (Prod.sectR L A ⋙ T')) →
          (∀ a, PreservesFiniteCoproducts (Prod.sectL Lat.FullSubcategory a ⋙ T')) →
          ∃! φ : T ≅ T', ∀ a, φ.hom.app (Z, a) ≫ r'.hom.app a = r.hom.app a) ∧
        ∃ α : t.prod (𝟭 A) ⋙ T ≅
            prod.associator Lat.FullSubcategory Lat.FullSubcategory A ⋙
              (𝟭 Lat.FullSubcategory).prod T ⋙ T,
          (∀ α' : t.prod (𝟭 A) ⋙ T ≅
              prod.associator Lat.FullSubcategory Lat.FullSubcategory A ⋙
                (𝟭 Lat.FullSubcategory).prod T ⋙ T,
            α' = α ↔ ∀ (L : Lat.FullSubcategory) (a : A),
              α'.hom.app ((Z, L), a) ≫ r.hom.app (T.obj (L, a)) =
                T.map (X := (t.obj (Z, L), a)) (Y := (L, a)) (rt.hom.app L, 𝟙 a)) ∧
          (IsIdempotentComplete A →
          ∀ (TC : ChainComplex Lat.FullSubcategory ℕ × ChainComplex A ℕ ⥤ ChainComplex A ℕ)
            (ι : ∀ (K : ChainComplex Lat.FullSubcategory ℕ) (M : ChainComplex A ℕ) (p q m : ℕ),
              p + q = m → (T.obj (K.X p, M.X q) ⟶ (TC.obj (K, M)).X m)),
            (∀ (K : ChainComplex Lat.FullSubcategory ℕ) (M : ChainComplex A ℕ) (m : ℕ),
              Nonempty (IsColimit (Cofan.mk ((TC.obj (K, M)).X m)
                fun p : {p : ℕ × ℕ // p.1 + p.2 = m} => ι K M p.1.1 p.1.2 m p.2))) →
            (∀ (K : ChainComplex Lat.FullSubcategory ℕ) (M : ChainComplex A ℕ) (p q m : ℕ)
                (h : p + q = m + 1),
              ι K M p q (m + 1) h ≫ (TC.obj (K, M)).d (m + 1) m =
                (if h : p - 1 + q = m then
                  T.map (X := (K.X p, M.X q)) (Y := (K.X (p - 1), M.X q)) (K.d p (p - 1), 𝟙 _) ≫
                    ι K M (p - 1) q m h
                else 0) +
                if h : p + (q - 1) = m then
                  (-1 : ℤ) ^ p •
                    T.map (X := (K.X p, M.X q)) (Y := (K.X p, M.X (q - 1))) (𝟙 _, M.d q (q - 1)) ≫
                      ι K M p (q - 1) m h
                else 0) →
            (∀ {K K' : ChainComplex Lat.FullSubcategory ℕ} {M M' : ChainComplex A ℕ}
                (f : K ⟶ K') (g : M ⟶ M') (p q m : ℕ) (h : p + q = m),
              ι K M p q m h ≫ (TC.map (X := (K, M)) (Y := (K', M')) (f, g)).f m =
                T.map (X := (K.X p, M.X q)) (Y := (K'.X p, M'.X q)) (f.f p, g.f q) ≫
                  ι K' M' p q m h) →
          ∀ (tC : ChainComplex Lat.FullSubcategory ℕ × ChainComplex Lat.FullSubcategory ℕ ⥤
              ChainComplex Lat.FullSubcategory ℕ)
            (ιt : ∀ (K M : ChainComplex Lat.FullSubcategory ℕ) (p q m : ℕ),
              p + q = m → (t.obj (K.X p, M.X q) ⟶ (tC.obj (K, M)).X m)),
            (∀ (K M : ChainComplex Lat.FullSubcategory ℕ) (m : ℕ),
              Nonempty (IsColimit (Cofan.mk ((tC.obj (K, M)).X m)
                fun p : {p : ℕ × ℕ // p.1 + p.2 = m} => ιt K M p.1.1 p.1.2 m p.2))) →
            (∀ (K M : ChainComplex Lat.FullSubcategory ℕ) (p q m : ℕ) (h : p + q = m + 1),
              ιt K M p q (m + 1) h ≫ (tC.obj (K, M)).d (m + 1) m =
                (if h : p - 1 + q = m then
                  t.map (X := (K.X p, M.X q)) (Y := (K.X (p - 1), M.X q)) (K.d p (p - 1), 𝟙 _) ≫
                    ιt K M (p - 1) q m h
                else 0) +
                if h : p + (q - 1) = m then
                  (-1 : ℤ) ^ p •
                    t.map (X := (K.X p, M.X q)) (Y := (K.X p, M.X (q - 1))) (𝟙 _, M.d q (q - 1)) ≫
                      ιt K M p (q - 1) m h
                else 0) →
            (∀ {K K' M M' : ChainComplex Lat.FullSubcategory ℕ}
                (f : K ⟶ K') (g : M ⟶ M') (p q m : ℕ) (h : p + q = m),
              ιt K M p q m h ≫ (tC.map (X := (K, M)) (Y := (K', M')) (f, g)).f m =
                t.map (X := (K.X p, M.X q)) (Y := (K'.X p, M'.X q)) (f.f p, g.f q) ≫
                  ιt K' M' p q m h) →
          ∃ κ : tC.prod (𝟭 (ChainComplex A ℕ)) ⋙ TC ≅
              prod.associator (ChainComplex Lat.FullSubcategory ℕ)
                (ChainComplex Lat.FullSubcategory ℕ) (ChainComplex A ℕ) ⋙
                (𝟭 (ChainComplex Lat.FullSubcategory ℕ)).prod TC ⋙ TC,
            (∀ (K' K : ChainComplex Lat.FullSubcategory ℕ) (M : ChainComplex A ℕ)
                (p q r a b m : ℕ) (h₁ : p + q = a) (h₂ : a + r = m) (h₃ : q + r = b)
                (h₄ : p + b = m),
              T.map (X := (t.obj (K'.X p, K.X q), M.X r)) (Y := ((tC.obj (K', K)).X a, M.X r))
                  (ιt K' K p q a h₁, 𝟙 _) ≫
                ι (tC.obj (K', K)) M a r m h₂ ≫ (κ.hom.app ((K', K), M)).f m =
              α.hom.app ((K'.X p, K.X q), M.X r) ≫
                T.map (X := (K'.X p, T.obj (K.X q, M.X r))) (Y := (K'.X p, (TC.obj (K, M)).X b))
                  (𝟙 _, ι K M q r b h₃) ≫
                ι K' (TC.obj (K, M)) p b m h₄) ∧
          ∀ (NL : SimplicialObject Lat.FullSubcategory ⥤ ChainComplex Lat.FullSubcategory ℕ)
            (eL : NL ⋙ AlgebraicTopology.DoldKan.Γ₀ ≅ 𝟭 (SimplicialObject Lat.FullSubcategory))
            (NA : SimplicialObject A ⥤ ChainComplex A ℕ)
            (eA : NA ⋙ AlgebraicTopology.DoldKan.Γ₀ ≅ 𝟭 (SimplicialObject A)),
          ∃ (VL : AlgebraicTopology.alternatingFaceMapComplex Lat.FullSubcategory ⟶ NL)
            (VA : AlgebraicTopology.alternatingFaceMapComplex A ⟶ NA),
            (∀ (L : SimplicialObject Lat.FullSubcategory) (m : ℕ), (VL.app L).f m =
              (eL.inv.app L).app (op ⦋m⦌) ≫
                (AlgebraicTopology.DoldKan.Γ₀.splitting (NL.obj L)).πSummand
                  (SimplicialObject.Splitting.IndexSet.id (op ⦋m⦌))) ∧
            (∀ (X : SimplicialObject A) (m : ℕ), (VA.app X).f m =
              (eA.inv.app X).app (op ⦋m⦌) ≫
                (AlgebraicTopology.DoldKan.Γ₀.splitting (NA.obj X)).πSummand
                  (SimplicialObject.Splitting.IndexSet.id (op ⦋m⦌))) ∧
            ∃ (c : ∀ (L : SimplicialObject Lat.FullSubcategory) (X : SimplicialObject A),
                (AlgebraicTopology.alternatingFaceMapComplex A).obj (Functor.prod' L X ⋙ T) ⟶
                  TC.obj ((AlgebraicTopology.alternatingFaceMapComplex _).obj L,
                    (AlgebraicTopology.alternatingFaceMapComplex A).obj X))
              (b : ∀ (L : SimplicialObject Lat.FullSubcategory) (X : SimplicialObject A),
                NA.obj (Functor.prod' L X ⋙ T) ⟶ TC.obj (NL.obj L, NA.obj X))
              (ct : ∀ L' L : SimplicialObject Lat.FullSubcategory,
                (AlgebraicTopology.alternatingFaceMapComplex _).obj (Functor.prod' L' L ⋙ t) ⟶
                  tC.obj ((AlgebraicTopology.alternatingFaceMapComplex _).obj L',
                    (AlgebraicTopology.alternatingFaceMapComplex _).obj L))
              (bt : ∀ L' L : SimplicialObject Lat.FullSubcategory,
                NL.obj (Functor.prod' L' L ⋙ t) ⟶ tC.obj (NL.obj L', NL.obj L)),
              (∀ L X m, (c L X).f m = ∑ p ∈ (Finset.antidiagonal m).attach,
                T.map (X := (L.obj (op ⦋m⦌), X.obj (op ⦋m⦌)))
                    (Y := (L.obj (op ⦋p.1.1⦌), X.obj (op ⦋p.1.2⦌)))
                    (L.map (front p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)).op,
                      X.map (back p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)).op) ≫
                  ι ((AlgebraicTopology.alternatingFaceMapComplex _).obj L)
                    ((AlgebraicTopology.alternatingFaceMapComplex A).obj X)
                    p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)) ∧
              (∀ L X, VA.app (Functor.prod' L X ⋙ T) ≫ b L X =
                c L X ≫ TC.map (X := (_, _)) (Y := (_, _)) (VL.app L, VA.app X)) ∧
              (∀ L' L m, (ct L' L).f m = ∑ p ∈ (Finset.antidiagonal m).attach,
                t.map (X := (L'.obj (op ⦋m⦌), L.obj (op ⦋m⦌)))
                    (Y := (L'.obj (op ⦋p.1.1⦌), L.obj (op ⦋p.1.2⦌)))
                    (L'.map (front p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)).op,
                      L.map (back p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)).op) ≫
                  ιt ((AlgebraicTopology.alternatingFaceMapComplex _).obj L')
                    ((AlgebraicTopology.alternatingFaceMapComplex _).obj L)
                    p.1.1 p.1.2 m (Finset.mem_antidiagonal.1 p.2)) ∧
              (∀ L' L, VL.app (Functor.prod' L' L ⋙ t) ≫ bt L' L =
                ct L' L ≫ tC.map (X := (_, _)) (Y := (_, _)) (VL.app L', VL.app L)) ∧
              ∀ (L' L : SimplicialObject Lat.FullSubcategory) (X : SimplicialObject A),
                let αX : Functor.prod' (Functor.prod' L' L ⋙ t) X ⋙ T ⟶
                    Functor.prod' L' (Functor.prod' L X ⋙ T) ⋙ T :=
                  Functor.whiskerLeft (Functor.prod' (Functor.prod' L' L) X) α.hom
                b (Functor.prod' L' L ⋙ t) X ≫
                    TC.map (X := (_, _)) (Y := (_, _)) (bt L' L, 𝟙 (NA.obj X)) ≫
                      κ.hom.app ((NL.obj L', NL.obj L), NA.obj X) =
                  NA.map αX ≫ b L' (Functor.prod' L X ⋙ T) ≫
                    TC.map (X := (_, _)) (Y := (_, _)) (𝟙 (NL.obj L'), b L X))

end HASpec
