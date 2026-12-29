module

public import HigherAlgebra.DoldKan.MooreComplex
public import HigherAlgebra.Homology.TruncatedChainMap
public import HigherToposTheory.Chapter4.ChainComplexMappingComposition

/-!
# Simplices of the Dold–Kan construction as families of chains

Let `M` be a chain complex of modules indexed by the integers. A family `c` on the standard simplex
`Δ[n]` consists of elements `c m α` of degree `m` in `M` for all monotone maps `α : ⦋m⦌ ⟶ ⦋n⦌`. It
is normalized if `c m α = 0` for all `α` that are not injective, if the differential of
`c (m + 1) α` is the alternating sum of the values of `c m` at the faces of `α`, and if the values
in degree `0` are cycles.

The normalized families on `Δ[n]` are the same as chain maps to `M` from the normalized complex of
the free simplicial abelian group on `Δ[n]`, see `SimplexFamily.chainMapEquiv`. By precomposition
they form a simplicial set `normalizedFamilies M`. Let `T` be the truncation of `M` to degrees
`≥ 0`. Then `normalizedFamilies M` is isomorphic to the simplicial set that underlies the Dold–Kan
construction `Γ₀.obj T`, see `gammaIso`. The value at `α` of the family of a simplex `y` is the
projection of `α^* y` to the summand `T.X m` that belongs to the identity of `⦋m⦌`.

The module `HigherToposTheory.Chapter4.ChainComplexMappingComposition` has similar descriptions,
`simplexNormalizedHomEquiv` and `simplexUnnormalizedChainMapEquiv`. They treat the case in which `M`
is the complex of maps between two chain complexes in a preadditive category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan
open HigherToposTheory.ChainComplexMappingComposition HigherAlgebra.Homology
open scoped Simplicial DoldKan

universe v v' u

namespace HigherAlgebra.DoldKan

section Hom

variable {A : Type u} [Category.{v} A] [Abelian A] {X : SimplicialObject A} {T : ChainComplex A ℕ}

/-- Maps to the Dold–Kan construction of `T` are the same as chain maps from the normalized Moore
complex to `T`. -/
noncomputable def homΓ₀Equiv (X : SimplicialObject A) (T : ChainComplex A ℕ) :
    (X ⟶ Γ₀.obj T) ≃ ((normalizedMooreComplex A).obj X ⟶ T) :=
  (Abelian.DoldKan.equivalence (A := A)).fullyFaithfulFunctor.homEquiv.trans
    (((normalizedMooreComplexΓ₀Iso A).app T).homToEquiv (X := _)).symm

/-- The chain map of `f` is `f` on the normalized Moore complex, followed by the isomorphism with
`T`. -/
theorem homΓ₀Equiv_apply (f : X ⟶ Γ₀.obj T) :
    homΓ₀Equiv X T f =
      (normalizedMooreComplex A).map f ≫ (normalizedMooreComplexΓ₀Iso A).inv.app T :=
  rfl

/-- The chain map of `f` followed by the inclusion of `T` is the restriction of `f`. -/
theorem homΓ₀Equiv_comp_i (f : X ⟶ Γ₀.obj T) :
    homΓ₀Equiv X T f ≫ (Normalization.gamma T).i =
      (Normalization.moore X).i ≫ AlternatingFaceMapComplex.map f := by
  have h : (normalizedMooreComplexΓ₀Iso A).inv.app T ≫ (Normalization.gamma T).i =
      (Normalization.moore (Γ₀.obj T)).i :=
    Normalization.iso_hom_i (Normalization.moore (Γ₀.obj T)) (Normalization.gamma T)
  exact (Category.assoc _ _ _).trans
    ((congrArg _ h).trans (Normalization.moore_naturality f))

/-- The projection to the normalized Moore complex followed by the chain map of `f` is `f` followed
by the projection to `T`. -/
theorem r_comp_homΓ₀Equiv (f : X ⟶ Γ₀.obj T) :
    (Normalization.moore X).r ≫ homΓ₀Equiv X T f =
      AlternatingFaceMapComplex.map f ≫ (Normalization.gamma T).r := by
  refine Eq.symm (Normalization.r_naturality _ _ ?_)
  exact homΓ₀Equiv_comp_i f

end Hom

variable {k : Type u} [Ring k] (M : ChainComplex (ModuleCat.{v} k) ℤ)

/-- Elements of degree `m` in `M` for all monotone maps `⦋m⦌ ⟶ ⦋n⦌`. -/
abbrev SimplexFamily (n : ℕ) : Type v :=
  ∀ m : ℕ, (⦋m⦌ ⟶ ⦋n⦌) → M.X (m : ℤ)

namespace SimplexFamily

variable {M} {n : ℕ}

/-- A family is normalized if it vanishes on degenerate simplices and is compatible with the
differentials. -/
structure IsNormalized (c : SimplexFamily M n) : Prop where
  /-- The value at a map that is not injective is zero. -/
  eq_zero {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (h : ¬ Function.Injective α.toOrderHom) : c m α = 0
  /-- The differential is the alternating sum over the faces. -/
  d_succ {m : ℕ} (α : ⦋m + 1⦌ ⟶ ⦋n⦌) : M.d (m + 1 : ℕ) m (c (m + 1) α) =
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • c m (SimplexCategory.δ i ≫ α)
  /-- The values in degree `0` are cycles. -/
  d_zero (α : ⦋0⦌ ⟶ ⦋n⦌) : M.d (0 : ℕ) (-1) (c 0 α) = 0

/-- The restriction of a family along a monotone map. -/
def pullback {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) (c : SimplexFamily M n) : SimplexFamily M l :=
  fun m α => c m (α ≫ β)

/-- The restriction of a normalized family is normalized. -/
theorem IsNormalized.pullback {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌) {c : SimplexFamily M n}
    (hc : c.IsNormalized) : (c.pullback β).IsNormalized where
  eq_zero _ h := hc.eq_zero _ fun h' => h (Function.Injective.of_comp h')
  d_succ _ := (hc.d_succ _).trans (Finset.sum_congr rfl fun i _ =>
    congrArg (fun γ => (-1 : ℤ) ^ (i : ℕ) • c _ γ) (Category.assoc _ _ _).symm)
  d_zero _ := hc.d_zero _

section Extend

variable (c : SimplexFamily M n)

/-- The homomorphism from the chains on `Δ[n]` with the values `c m α` on the basis. -/
noncomputable def extend (m : ℕ) :
    K[freeStdSimplex.{v} n].X m ⟶ AddCommGrpCat.of (M.X (m : ℤ)) :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun σ => c m (SSet.stdSimplex.objEquiv σ))

/-- The values of `extend` on the basis. -/
@[simp]
theorem extend_simplexGen {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : c.extend m (simplexGen α) = c m α :=
  (FreeAbelianGroup.lift_apply_of _ _).trans
    (congrArg (c m) (SSet.stdSimplex.objEquiv.{v}.apply_symm_apply α))

/-- If `c` vanishes on degenerate simplices, then so does its extension. -/
theorem PInfty_comp_extend
    (h : ∀ {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Injective α.toOrderHom → c m α = 0) (m : ℕ) :
    PInfty.f m ≫ c.extend m = c.extend m := by
  cases m with
  | zero => exact Category.id_comp _
  | succ m =>
    refine (PInfty_f_comp_eq_self_iff _).2 fun i => freeStdSimplex_obj_hom_ext fun α => ?_
    refine (congrArg (c.extend (m + 1)) (freeStdSimplex_map_simplexGen _ α)).trans ?_
    refine (c.extend_simplexGen _).trans (h _ fun h' => ?_)
    exact (Fin.castSucc_lt_succ (i := i)).ne (h' (congrArg α.toOrderHom
      (show i.predAbove i.castSucc = i.predAbove i.succ by simp)))

/-- The value of the extension at the boundary of a simplex is the alternating sum of the values of
the family at the faces. -/
theorem extend_d_simplexGen {m : ℕ} (α : ⦋m + 1⦌ ⟶ ⦋n⦌) :
    c.extend m (K[freeStdSimplex.{v} n].d (m + 1) m (simplexGen α)) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • c m (SimplexCategory.δ i ≫ α) := by
  refine (congrArg (c.extend m) (alternatingFace_d_simplexGen α)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, extend_simplexGen]

/-- For a family that vanishes on degenerate simplices, the condition on the differential has to be
checked only on injective maps. -/
theorem IsNormalized.of_injective
    (h0 : ∀ {m : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌), ¬ Function.Injective α.toOrderHom → c m α = 0)
    (h1 : ∀ {m : ℕ} (α : ⦋m + 1⦌ ⟶ ⦋n⦌), Function.Injective α.toOrderHom →
      M.d (m + 1 : ℕ) m (c (m + 1) α) =
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • c m (SimplexCategory.δ i ≫ α))
    (h2 : ∀ α : ⦋0⦌ ⟶ ⦋n⦌, M.d (0 : ℕ) (-1) (c 0 α) = 0) : c.IsNormalized where
  eq_zero := h0
  d_succ {m} α := by
    by_cases h : Function.Injective α.toOrderHom
    · exact h1 α h
    obtain ⟨i, β, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α h
    rw [h0 _ h, map_zero, ← extend_d_simplexGen]
    have h3 : (freeStdSimplex.{v} n).σ i ≫ K[freeStdSimplex.{v} n].d (m + 1) m ≫ c.extend m =
        0 := by
      rw [← c.PInfty_comp_extend h0 m, ← PInfty.comm_assoc, σ_comp_PInfty_assoc, zero_comp]
    have h4 := ConcreteCategory.congr_hom h3 (simplexGen β)
    refine h4.symm.trans (congrArg (fun z => c.extend m (K[freeStdSimplex.{v} n].d (m + 1) m z)) ?_)
    exact freeStdSimplex_map_simplexGen _ β
  d_zero := h2

end Extend

section ChainMap

/-- A normalized family gives a chain map from the normalized chains on `Δ[n]`. -/
theorem IsNormalized.isChainMap {c : SimplexFamily M n} (hc : c.IsNormalized) :
    IsChainMap M (K := (normalizedMooreComplex AddCommGrpCat.{v}).obj (freeStdSimplex.{v} n))
      fun m => ((NormalizedMooreComplex.objX (freeStdSimplex.{v} n) m).arrow ≫ c.extend m).hom := by
  have hz : c.extend 0 ≫ AddCommGrpCat.ofHom (M.d (0 : ℕ) (-1)).hom.toAddMonoidHom = 0 :=
    freeStdSimplex_obj_hom_ext fun α =>
      (congrArg (M.d (0 : ℕ) (-1)) (c.extend_simplexGen α)).trans (hc.d_zero α)
  refine ⟨fun m z => ?_, fun z => ConcreteCategory.congr_hom hz _⟩
  have h : c.extend (m + 1) ≫ AddCommGrpCat.ofHom (M.d (m + 1 : ℕ) m).hom.toAddMonoidHom =
      K[freeStdSimplex.{v} n].d (m + 1) m ≫ c.extend m :=
    freeStdSimplex_obj_hom_ext fun α =>
      ((congrArg (M.d (m + 1 : ℕ) m) (c.extend_simplexGen α)).trans (hc.d_succ α)).trans
        (c.extend_d_simplexGen α).symm
  refine (ConcreteCategory.congr_hom h _).trans (congrArg (c.extend m) ?_)
  have h' := (Normalization.moore (freeStdSimplex.{v} n)).i.comm (m + 1) m
  rw [Normalization.moore_i_f, Normalization.moore_i_f] at h'
  exact ConcreteCategory.congr_hom h' z

/-- A chain map from the normalized chains on `Δ[n]` gives a normalized family. Its value at `α` is
the value of the chain map at the projection of the simplex `α`. -/
theorem isNormalized_of_isChainMap
    {φ : ∀ m : ℕ, ((normalizedMooreComplex AddCommGrpCat.{v}).obj (freeStdSimplex.{v} n)).X m →+
      M.X (m : ℤ)} (hφ : IsChainMap M φ) :
    IsNormalized (n := n) fun m α =>
      φ m ((Normalization.moore (freeStdSimplex.{v} n)).r.f m (simplexGen α)) where
  eq_zero {m} α h := by
    cases m with
    | zero => exact (h fun a b _ => Subsingleton.elim (α := Fin 1) a b).elim
    | succ m =>
      obtain ⟨i, β, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α h
      rw [← freeStdSimplex_map_simplexGen]
      have := ConcreteCategory.congr_hom
        ((Normalization.moore (freeStdSimplex.{v} n)).σ_r_f m i) (simplexGen β)
      exact (congrArg (φ (m + 1)) this).trans (map_zero _)
  d_succ {m} α := by
    have h := ConcreteCategory.congr_hom
      ((Normalization.moore (freeStdSimplex.{v} n)).r.comm (m + 1) m) (simplexGen α)
    refine (hφ.1 m _).trans ((congrArg (φ m) (h.trans (congrArg
      ((Normalization.moore (freeStdSimplex.{v} n)).r.f m)
      (alternatingFace_d_simplexGen α)))).trans ?_)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, map_zsmul]
  d_zero _ := hφ.2 _

/-- Normalized families on `Δ[n]` are the same as chain maps to `M` from the normalized complex of
the free simplicial abelian group on `Δ[n]`. -/
noncomputable def chainMapEquiv (M : ChainComplex (ModuleCat.{v} k) ℤ) (n : ℕ) :
    {c : SimplexFamily M n // c.IsNormalized} ≃
      {φ : ∀ m : ℕ, ((normalizedMooreComplex AddCommGrpCat.{v}).obj (freeStdSimplex.{v} n)).X m →+
        M.X (m : ℤ) // IsChainMap M φ} where
  toFun c := ⟨_, c.2.isChainMap⟩
  invFun φ := ⟨_, isNormalized_of_isChainMap φ.2⟩
  left_inv c := by
    refine Subtype.ext (funext₂ fun m α => ?_)
    have h : (Normalization.moore (freeStdSimplex.{v} n)).r.f m ≫
        (NormalizedMooreComplex.objX (freeStdSimplex.{v} n) m).arrow ≫ c.1.extend m =
          c.1.extend m := by
      rw [← Normalization.moore_i_f, Normalization.r_f_i_f_assoc,
        c.1.PInfty_comp_extend c.2.eq_zero]
    exact (ConcreteCategory.congr_hom h (simplexGen α)).trans (c.1.extend_simplexGen α)
  right_inv φ := by
    refine Subtype.ext (funext fun m => ?_)
    have h : extend (M := M) (n := n) (fun m α => φ.1 m
        ((Normalization.moore (freeStdSimplex.{v} n)).r.f m (simplexGen α))) m =
        (Normalization.moore (freeStdSimplex.{v} n)).r.f m ≫ AddCommGrpCat.ofHom (φ.1 m) :=
      freeStdSimplex_obj_hom_ext fun α => extend_simplexGen _ α
    have h' : (NormalizedMooreComplex.objX (freeStdSimplex.{v} n) m).arrow ≫
        extend (M := M) (n := n) (fun m α => φ.1 m
          ((Normalization.moore (freeStdSimplex.{v} n)).r.f m (simplexGen α))) m =
        AddCommGrpCat.ofHom (φ.1 m) := by
      rw [h, ← Normalization.moore_i_f]
      exact (Normalization.moore (freeStdSimplex.{v} n)).i_f_r_f_assoc m _
    exact congrArg AddCommGrpCat.Hom.hom h'

/-- The chain map of a normalized family is the restriction of the linear extension. -/
theorem chainMapEquiv_apply (c : {c : SimplexFamily M n // c.IsNormalized}) (m : ℕ)
    (z : ((normalizedMooreComplex AddCommGrpCat.{v}).obj (freeStdSimplex.{v} n)).X m) :
    (chainMapEquiv M n c).1 m z =
      c.1.extend m ((NormalizedMooreComplex.objX (freeStdSimplex.{v} n) m).arrow z) :=
  rfl

/-- The normalized family of a chain map. -/
theorem chainMapEquiv_symm_apply
    (φ : {φ : ∀ m : ℕ, ((normalizedMooreComplex AddCommGrpCat.{v}).obj
      (freeStdSimplex.{v} n)).X m →+ M.X (m : ℤ) // IsChainMap M φ}) (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    ((chainMapEquiv M n).symm φ).1 m α =
      φ.1 m ((Normalization.moore (freeStdSimplex.{v} n)).r.f m (simplexGen α)) :=
  rfl

/-- The restriction of a family along `β` corresponds to the composite of its chain map with the map
of normalized complexes that `β` induces. -/
theorem chainMapEquiv_pullback {l : ℕ} (β : ⦋l⦌ ⟶ ⦋n⦌)
    (c : {c : SimplexFamily M n // c.IsNormalized}) (m : ℕ)
    (z : ((normalizedMooreComplex AddCommGrpCat.{v}).obj (freeStdSimplex.{v} l)).X m) :
    (chainMapEquiv M l ⟨_, c.2.pullback β⟩).1 m z = (chainMapEquiv M n c).1 m
      (((normalizedMooreComplex AddCommGrpCat.{v}).map (freeStdSimplexMap.{v} β)).f m z) := by
  have h : (freeStdSimplexMap.{v} β).app (op ⦋m⦌) ≫ c.1.extend m = (c.1.pullback β).extend m :=
    freeStdSimplex_obj_hom_ext fun α =>
      ((congrArg (c.1.extend m) (freeStdSimplexMap_app_simplexGen β α)).trans
        (c.1.extend_simplexGen _)).trans ((c.1.pullback β).extend_simplexGen α).symm
  have h' := HomologicalComplex.congr_hom
    (Normalization.moore_naturality (freeStdSimplexMap.{v} β)) m
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Normalization.moore_i_f,
    Normalization.moore_i_f] at h'
  rw [chainMapEquiv_apply, chainMapEquiv_apply, ← h]
  exact congrArg (c.1.extend m) (ConcreteCategory.congr_hom h' z).symm

end ChainMap

end SimplexFamily

/-- The simplicial set of normalized families. -/
def normalizedFamilies : SSet.{v} where
  obj n := {c : SimplexFamily M n.unop.len // c.IsNormalized}
  map β := ↾fun c => ⟨c.1.pullback β.unop, c.2.pullback _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun c =>
    Subtype.ext (funext₂ fun m _ => congrArg (c.1 m) (Category.comp_id _))
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun c =>
    Subtype.ext (funext₂ fun m _ => congrArg (c.1 m) (Category.assoc _ _ _).symm)

section Gamma

variable {M} {T : ChainComplex AddCommGrpCat.{v} ℕ} {i : ∀ n : ℕ, T.X n →+ M.X (n : ℤ)}
  (hi : IsTruncation M T i)

/-- Let `T` be the truncation of `M`. The `n`-simplices of the Dold–Kan construction of `T` are the
same as normalized families on `Δ[n]`. -/
noncomputable def gammaEquiv (n : ℕ) :
    (Γ₀.obj T) _⦋n⦌ ≃ {c : SimplexFamily M n // c.IsNormalized} :=
  (((freeStdSimplexHomEquiv (Γ₀.obj T) n).symm.trans (homΓ₀Equiv _ T)).trans hi.homEquiv).trans
    (SimplexFamily.chainMapEquiv M n).symm

/-- The family of a simplex `y` has at `α` the value given by the projection of `α^* y` to the
summand of the identity of `⦋m⦌`. -/
theorem gammaEquiv_apply (n : ℕ) (y : (Γ₀.obj T) _⦋n⦌) (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) :
    (gammaEquiv hi n y).1 m α =
      i m ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) ((Γ₀.obj T).map α.op y)) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (r_comp_homΓ₀Equiv (freeStdSimplexLift y)) m) (simplexGen α)
  refine congrArg (i m) (h.trans ?_)
  rw [← Normalization.gamma_r_f]
  exact congrArg ((Normalization.gamma T).r.f m) (freeStdSimplexLift_app_simplexGen y α)

/-- The chain map of the family of `y` is the restriction of the homomorphism of simplicial groups
that belongs to `y`. Its values lie in the summand of the identity of `⦋m⦌`. -/
theorem exists_eq_chainMapEquiv_gammaEquiv (n : ℕ) (y : (Γ₀.obj T) _⦋n⦌) (m : ℕ)
    (z : ((normalizedMooreComplex AddCommGrpCat.{v}).obj (freeStdSimplex.{v} n)).X m) :
    ∃ t : T.X m, i m t = (SimplexFamily.chainMapEquiv M n (gammaEquiv hi n y)).1 m z ∧
      ((Γ₀.splitting T).cofan (op ⦋m⦌)).inj (Splitting.IndexSet.id (op ⦋m⦌)) t =
        (freeStdSimplexLift y).app (op ⦋m⦌)
          ((NormalizedMooreComplex.objX (freeStdSimplex.{v} n) m).arrow z) := by
  refine ⟨(homΓ₀Equiv _ T (freeStdSimplexLift y)).f m z, ?_, ?_⟩
  · rw [gammaEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · rw [← Normalization.gamma_i_f]
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (homΓ₀Equiv_comp_i (freeStdSimplexLift y)) m) z

/-- The underlying simplicial set of the Dold–Kan construction of the truncation of `M` is the
simplicial set of normalized families. -/
noncomputable def gammaIso :
    ((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj T) ≅
      normalizedFamilies M :=
  NatIso.ofComponents (fun n => (gammaEquiv hi n.unop.len).toIso) fun {n l} β => by
    ext y
    refine Subtype.ext (funext₂ fun m α => ?_)
    refine (gammaEquiv_apply hi _ _ m α).trans (Eq.trans ?_ (gammaEquiv_apply hi _ y m _).symm)
    exact congrArg (fun t => i m ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋m⦌)) t))
      (ConcreteCategory.congr_hom ((Γ₀.obj T).map_comp β α.op) y).symm

end Gamma

end HigherAlgebra.DoldKan
