module

public import HigherAlgebra.DGCategory.Nerve.Cone
public import HigherAlgebra.DGCategory.Nerve.LowSimplices
public import HigherAlgebra.SimplicialSet.RightMappingSpace

/-!
# Mapping spaces of the differential graded nerve

Let `x` and `y` be vertices of the differential graded nerve of `D`, with objects `X` and `Y`. An
`n`-simplex of the right mapping space from `x` to `y` is an `(n + 1)`-simplex of the nerve that is
constant at `x` before the last vertex and has last vertex `y`. By the description of such cones it
is a coherent cone family of the complex `D.Map X Y`, see `NerveModel.coneFamilyEquiv`. After a
change of signs this is a normalized family on `Δ[n]`, see `NerveModel.simplexFamilyEquiv`. These
bijections are compatible with all monotone maps.

Let `T` be the truncation of `D.Map X Y` to degrees `≥ 0`. The simplicial set of normalized families
is the Dold–Kan construction of `T`. So the right mapping space is isomorphic to the Dold–Kan
construction of `T`, see `NerveModel.mappingSpaceIso`. The isomorphism is determined by the
components of the simplices in the summand of the identity, see
`NerveModel.existsUnique_mappingSpaceIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject Finset Opposite
open AlgebraicTopology.DoldKan HigherAlgebra.DoldKan HigherAlgebra.Homology
open HigherAlgebra.RightMappingSpace LeanFormalizations.Quasicategories
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory.NerveModel

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C} (M : D.NerveModel)
  (x y : M.toSSet _⦋0⦌)

/-- The simplices of the nerve that come from the right mapping space are the cones. -/
theorem exists_toSimplex_eq_iff_isConeOver {n : ℕ} (t : M.toSSet _⦋n + 1⦌) :
    (∃ s : (rightMappingSpace x y) _⦋n⦌, toSimplex s = t) ↔
      IsConeOver (M.equiv 0 x).1 (M.equiv 0 y).1 (M.equiv (n + 1) t).1 := by
  rw [exists_toSimplex_eq_iff, ← (M.equiv n).injective.eq_iff, ← (M.equiv 0).injective.eq_iff,
    Subtype.ext_iff, Subtype.ext_iff, M.equiv_map, M.equiv_map]
  refine and_congr (Eq.congr ?_ rfl) (Eq.congr rfl rfl)
  refine (M.equiv_map n (n + 1) (SimplexCategory.δ (Fin.last (n + 1))) t).trans ?_
  congr 1
  ext i : 2
  exact Fin.succAbove_last_apply i

variable {x y}

/-- A simplex of the right mapping space gives a cone. -/
theorem isConeOver_toSimplex {n : ℕ} (s : (rightMappingSpace x y) _⦋n⦌) :
    IsConeOver (M.equiv 0 x).1 (M.equiv 0 y).1 (M.equiv (n + 1) (toSimplex s)).1 :=
  (M.exists_toSimplex_eq_iff_isConeOver x y _).1 ⟨s, rfl⟩

/-- The cone family of a simplex of the right mapping space. -/
noncomputable def coneFamily {n : ℕ} (s : (rightMappingSpace x y) _⦋n⦌) :
    ConeFamily (D.Map (M.vertex x) (M.vertex y)) n :=
  (M.isConeOver_toSimplex s).exists_hasConeFamily.choose

/-- The elements of the cone family are those of the simplex of the nerve. -/
theorem hasConeFamily_coneFamily {n : ℕ} (s : (rightMappingSpace x y) _⦋n⦌) :
    HasConeFamily (M.equiv (n + 1) (toSimplex s)).1 (M.coneFamily s) :=
  (M.isConeOver_toSimplex s).exists_hasConeFamily.choose_spec

/-- The cone family of a simplex is coherent. -/
theorem isCoherent_coneFamily {n : ℕ} (s : (rightMappingSpace x y) _⦋n⦌) :
    (M.coneFamily s).IsCoherent :=
  ((M.isConeOver_toSimplex s).isCoherent_iff (M.hasConeFamily_coneFamily s)).1
    (M.equiv (n + 1) (toSimplex s)).2

variable (x y)

/-- The `n`-simplices of the right mapping space are the same as coherent cone families. -/
noncomputable def coneFamilyEquiv (n : ℕ) : (rightMappingSpace x y) _⦋n⦌ ≃
    {f : ConeFamily (D.Map (M.vertex x) (M.vertex y)) n // f.IsCoherent} :=
  Equiv.ofBijective (fun s => ⟨M.coneFamily s, M.isCoherent_coneFamily s⟩) <| by
    constructor
    · intro s t h
      have h' : M.coneFamily s = M.coneFamily t := congrArg Subtype.val h
      exact toSimplex_injective n ((M.equiv (n + 1)).injective (Subtype.ext
        ((M.isConeOver_toSimplex s).eq_of_hasConeFamily (M.isConeOver_toSimplex t)
          (M.hasConeFamily_coneFamily s) (h' ▸ M.hasConeFamily_coneFamily t))))
    · rintro ⟨f, hf⟩
      obtain ⟨F, hF, hr⟩ := exists_isConeOver_hasConeFamily (M.equiv 0 x).1 (M.equiv 0 y).1 f
      obtain ⟨t, ht⟩ := (M.equiv (n + 1)).surjective ⟨F, (hF.isCoherent_iff hr).2 hf⟩
      obtain rfl : (M.equiv (n + 1) t).1 = F := congrArg Subtype.val ht
      obtain ⟨s, rfl⟩ := (M.exists_toSimplex_eq_iff_isConeOver x y t).2 hF
      exact ⟨s, Subtype.ext ((M.hasConeFamily_coneFamily s).unique hr)⟩

/-- The `n`-simplices of the right mapping space are the same as normalized families on `Δ[n]`. -/
noncomputable def simplexFamilyEquiv (n : ℕ) : (rightMappingSpace x y) _⦋n⦌ ≃
    {c : SimplexFamily (D.Map (M.vertex x) (M.vertex y)) n // c.IsNormalized} :=
  (M.coneFamilyEquiv x y n).trans (ConeFamily.equiv _ n)

variable {x y}

/-- A monotone map acts on the normalized families by restriction. -/
theorem simplexFamilyEquiv_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (s : (rightMappingSpace x y) _⦋n⦌) :
    (M.simplexFamilyEquiv x y m ((rightMappingSpace x y).map α.op s)).1 =
      (M.simplexFamilyEquiv x y n s).1.pullback α := by
  refine (M.hasConeFamily_coneFamily s).toSimplexFamily_pullback α (extendLast α.toOrderHom)
    (extendLast_castSucc _) (extendLast_last _) ?_
  have h := M.hasConeFamily_coneFamily ((rightMappingSpace x y).map α.op s)
  rwa [toSimplex_map_extendLast, M.equiv_map] at h

/-- The value of the normalized family at the identity is, up to sign, the element of the simplex at
the full subset. -/
theorem simplexFamilyEquiv_id {n : ℕ} (s : (rightMappingSpace x y) _⦋n⦌) :
    (M.simplexFamilyEquiv x y n s).1 n (𝟙 ⦋n⦌) =
      coneSign n • M.coneFamily s univ (isCone_univ n) := by
  have h : cone (n := n) (fun i => i) = univ := by
    ext i
    induction i using Fin.lastCases <;> simp
  have h' : IsCone (cone (n := n) (fun i => i)) (n : ℤ) := isCone_cone fun _ _ h => h
  refine ((M.coneFamily s).toSimplexFamily_of_injective (α := 𝟙 ⦋n⦌) fun _ _ h => h).trans ?_
  rw [← (M.coneFamily s).coeff_of, ← h]
  rfl

section Gamma

variable (x y)

/-- The right mapping space is the simplicial set of normalized families. -/
noncomputable def mappingSpaceIsoNormalizedFamilies : rightMappingSpace x y ≅
    SSet.uliftFunctor.{w, v}.obj (normalizedFamilies (D.Map (M.vertex x) (M.vertex y))) :=
  NatIso.ofComponents
    (fun n => ((M.simplexFamilyEquiv x y n.unop.len).trans Equiv.ulift.symm).toIso) fun β => by
      ext s
      exact ULift.ext (Subtype.ext (M.simplexFamilyEquiv_map β.unop s))

variable {T : ChainComplex AddCommGrpCat.{v} ℕ}
  {i : ∀ n : ℕ, T.X n →+ (D.Map (M.vertex x) (M.vertex y)).X (n : ℤ)} (hi : IsTruncation _ T i)

/-- The right mapping space is the underlying simplicial set of the Dold–Kan construction of the
truncation of the mapping complex. -/
noncomputable def mappingSpaceIso : rightMappingSpace x y ≅ SSet.uliftFunctor.{w, v}.obj
    (((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj T)) :=
  M.mappingSpaceIsoNormalizedFamilies x y ≪≫ SSet.uliftFunctor.{w, v}.mapIso (gammaIso hi).symm

variable {x y}

/-- The normalized family of the image of a simplex in the Dold–Kan construction. -/
theorem gammaEquiv_mappingSpaceIso (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌) :
    gammaEquiv hi n ((M.mappingSpaceIso x y hi).hom.app (op ⦋n⦌) s).down =
      M.simplexFamilyEquiv x y n s :=
  (gammaEquiv hi n).apply_symm_apply (M.simplexFamilyEquiv x y n s)

/-- A map from the right mapping space to the Dold–Kan construction is compatible with the
normalized families if this holds for their values at the identities. -/
theorem gammaEquiv_eq_iff (θ : rightMappingSpace x y ⟶ SSet.uliftFunctor.{w, v}.obj
      (((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj T))) :
    (∀ (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌),
      gammaEquiv hi n (θ.app (op ⦋n⦌) s).down = M.simplexFamilyEquiv x y n s) ↔
    ∀ (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌),
      i n ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋n⦌)) (θ.app (op ⦋n⦌) s).down) =
        coneSign n • M.coneFamily s univ (isCone_univ n) := by
  constructor
  · intro h n s
    rw [← simplexFamilyEquiv_id, ← h, gammaEquiv_apply]
    refine congrArg (fun t => i n ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋n⦌)) t)) ?_
    exact (ConcreteCategory.congr_hom ((Γ₀.obj T).map_id (op ⦋n⦌)) _).symm
  · intro h n s
    refine Subtype.ext (funext₂ fun m α => ?_)
    have h1 := h m ((rightMappingSpace x y).map α.op s)
    rw [← simplexFamilyEquiv_id, simplexFamilyEquiv_map] at h1
    refine (gammaEquiv_apply hi n _ m α).trans (Eq.trans ?_ (h1.trans
      (congrArg ((M.simplexFamilyEquiv x y n s).1 m) (Category.id_comp α))))
    exact congrArg (fun t => i m ((Γ₀.splitting T).πSummand
      (Splitting.IndexSet.id (op ⦋m⦌)) (ULift.down t)))
        (ConcreteCategory.congr_hom (θ.naturality α.op) s).symm

include hi in
/-- There is exactly one isomorphism from the right mapping space to the Dold–Kan construction of
the truncated mapping complex such that the component of an `n`-simplex in the summand of the
identity is `(-1) ^ (n * (n - 1) / 2)` times its element at the full subset. -/
theorem existsUnique_mappingSpaceIso :
    ∃! θ : rightMappingSpace x y ≅ SSet.uliftFunctor.{w, v}.obj
        (((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{v})).obj (Γ₀.obj T)),
      ∀ (n : ℕ) (s : (rightMappingSpace x y) _⦋n⦌),
        i n ((Γ₀.splitting T).πSummand (Splitting.IndexSet.id (op ⦋n⦌))
          (θ.hom.app (op ⦋n⦌) s).down) =
            coneSign n • M.coneFamily s univ (isCone_univ n) := by
  refine ⟨M.mappingSpaceIso x y hi, (M.gammaEquiv_eq_iff hi _).1
    (M.gammaEquiv_mappingSpaceIso hi), fun θ h => ?_⟩
  refine Iso.ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_))
  exact ULift.ext ((gammaEquiv hi n.unop.len).injective
    (((M.gammaEquiv_eq_iff hi _).2 h n.unop.len s).trans
      (M.gammaEquiv_mappingSpaceIso hi n.unop.len s).symm))

end Gamma

end HigherAlgebra.DGCategory.NerveModel
