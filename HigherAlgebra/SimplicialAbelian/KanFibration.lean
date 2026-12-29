module

public import HigherAlgebra.SimplicialAbelian.NormalizedSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import HigherToposTheory.Chapter1.SimplicialGroupFibrations
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Kan fibrations of simplicial abelian groups

A map of simplicial abelian groups is a Kan fibration of simplicial sets exactly when it is
surjective on normalized Moore complexes in all positive degrees.

Suppose the map `f : A ⟶ B` satisfies the surjectivity. By induction on the degree, every simplex
of `B` is the sum of a simplex in the image of `f` and of the constant simplex on a vertex. It
follows that a simplex of positive degree is in the image of `f` as soon as one of its faces is.
Now consider a lifting problem for a horn. Some face of the given simplex of `B` belongs to the
horn, so the simplex lies in the image of `f`. The problem then has a solution because `A` maps
onto this image, and surjective maps of simplicial groups are Kan fibrations.

Conversely, let `f` be a Kan fibration and let `b` be a simplex of `B` whose faces of positive
index vanish. A lift of `b` which is zero on the horn of these faces is a preimage of `b` whose
faces of positive index vanish.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra AlgebraicTopology
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace HigherAlgebra.SimplicialAbelian

/-- The underlying simplicial set of a simplicial abelian group. -/
abbrev toSSet : SimplicialObject AddCommGrpCat.{u} ⥤ SSet.{u} :=
  (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})

private noncomputable instance : Abelian (SimplicialObject AddCommGrpCat.{u}) :=
  inferInstanceAs (Abelian (SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{u}))

private instance (X : SimplicialObject AddCommGrpCat.{u}) (n : SimplexCategoryᵒᵖ) :
    AddGroup ((toSSet.obj X).obj n) :=
  inferInstanceAs (AddGroup (X.obj n))

variable {A B : SimplicialObject AddCommGrpCat.{u}} (f : A ⟶ B)

/-- Surjectivity in degree `n + 1` on the simplices whose faces of positive index vanish. -/
private def NormalizedSurjective (n : ℕ) : Prop :=
  ∀ b : B _⦋n + 1⦌, (∀ i : Fin (n + 1), B.δ i.succ b = 0) →
    ∃ a : A _⦋n + 1⦌, (∀ i : Fin (n + 1), A.δ i.succ a = 0) ∧ f.app (op ⦋n + 1⦌) a = b

/-- The constant simplex on a vertex. -/
private def const (X : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) : X _⦋0⦌ ⟶ X _⦋n⦌ :=
  X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op

private theorem const_map (X : SimplicialObject AddCommGrpCat.{u}) {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) :
    const X n ≫ X.map g.op = const X m := by
  rw [const, const, ← X.map_comp, ← op_comp]
  congr 2

/-- Every simplex of `B` is the sum of a simplex in the image and a constant simplex. -/
private theorem exists_eq_add_const (h : ∀ n, NormalizedSurjective f n) (n : ℕ) (b : B _⦋n⦌) :
    ∃ (a : A _⦋n⦌) (v : B _⦋0⦌), b = f.app _ a + const B n v := by
  induction n with
  | zero =>
    refine ⟨0, b, ?_⟩
    have : const B 0 = 𝟙 _ := by
      rw [const, ← B.map_id, ← op_id]
      congr 2
      ext i
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    simp [this]
  | succ n ih =>
    obtain ⟨y, z, hy, rfl⟩ := exists_eq_add_sum_degeneracies B n b
    obtain ⟨a, -, rfl⟩ := h n y hy
    choose a' v hv using fun i => ih (z i)
    refine ⟨a + ∑ i, A.σ i.rev (a' i), ∑ i, v i, ?_⟩
    simp only [map_add, map_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    ext i
    rw [hv i, map_add]
    congr 1
    · exact (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ i.rev).op) (a' i)).symm
    · exact ConcreteCategory.congr_hom (const_map B (SimplexCategory.σ i.rev)) (v i)

/-- A simplex of positive degree lies in the image as soon as one of its faces does. -/
private theorem exists_app_eq (h : ∀ n, NormalizedSurjective f n) (n : ℕ) (b : B _⦋n + 1⦌)
    (j : Fin (n + 2)) (x : A _⦋n⦌) (hx : f.app _ x = B.δ j b) : ∃ a, f.app _ a = b := by
  obtain ⟨a, v, rfl⟩ := exists_eq_add_const f h _ b
  have h₁ : B.δ j (const B (n + 1) v) = const B n v :=
    ConcreteCategory.congr_hom (const_map B (SimplexCategory.δ j)) v
  have h₂ : B.δ j (f.app _ a) = f.app _ (A.δ j a) :=
    (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ j).op) a).symm
  have h₃ : const B n v = f.app _ (x - A.δ j a) := by
    rw [map_sub, hx, map_add, h₁, h₂]
    abel
  have h₄ : const B (n + 1) v = f.app _ (A.σ 0 (x - A.δ j a)) :=
    (ConcreteCategory.congr_hom (const_map B (SimplexCategory.σ (0 : Fin (n + 1)))) v).symm.trans
      ((congrArg (B.σ 0) h₃).trans (ConcreteCategory.congr_hom
        (f.naturality (SimplexCategory.σ (0 : Fin (n + 1))).op) _).symm)
  exact ⟨a + A.σ 0 (x - A.δ j a), by rw [map_add, h₄]⟩

/-- An epimorphism of simplicial abelian groups is a Kan fibration. -/
theorem fibration_toSSet_map_of_epi [Epi f] : Fibration (toSSet.map f) :=
  SSet.fibration_of_surjective_of_map_add (X := toSSet.obj A) (Y := toSSet.obj B)
    (fun g a b => map_add (A.map g).hom a b) (toSSet.map f)
    (fun n a b => map_add (f.app n).hom a b)
    fun n => (AddCommGrpCat.epi_iff_surjective (f.app n)).1 inferInstance

private theorem fibration_of_normalizedSurjective (h : ∀ n, NormalizedSurjective f n) :
    Fibration (toSSet.map f) := by
  have hfac (n) (a : A.obj n) : (image.ι f).app n ((factorThruImage f).app n a) = f.app n a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (image.fac f) n) a
  have hp : Fibration (toSSet.map (factorThruImage f)) := fibration_toSSet_map_of_epi _
  have hf : toSSet.map (factorThruImage f) ≫ toSSet.map (image.ι f) = toSSet.map f := by
    rw [← toSSet.map_comp, image.fac]
  have hm : Mono (toSSet.map (image.ι f)) := by
    have (n : SimplexCategoryᵒᵖ) : Mono ((toSSet.map (image.ι f)).app n) :=
      (mono_iff_injective _).2 ((AddCommGrpCat.mono_iff_injective ((image.ι f).app n)).1
        inferInstance)
    exact NatTrans.mono_of_mono_app _
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro S T k hk
  simp only [J, MorphismProperty.iSup_iff] at hk
  obtain ⟨n, ⟨i⟩⟩ := hk
  refine ⟨fun {t b} sq => ?_⟩
  -- The given simplex of `B` lies in the image of `f`.
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := exists_ne i
  obtain ⟨a, ha⟩ := exists_app_eq f h n (SSet.yonedaEquiv b) j
    (SSet.yonedaEquiv (SSet.horn.ι i j hj ≫ t)) (by
      change (toSSet.map f).app _ _ = (toSSet.obj B).δ j _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, ← Category.assoc, SSet.horn.ι_ι,
        SSet.stdSimplex.yonedaEquiv_δ_comp])
  let b' : Δ[n + 1] ⟶ toSSet.obj (image f) :=
    SSet.yonedaEquiv.symm ((factorThruImage f).app _ a)
  have hb' : b' ≫ toSSet.map (image.ι f) = b := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (hfac _ a).trans ha
  -- So it suffices to lift against the epimorphism from `A` to the image.
  have sq' : CommSq t Λ[n + 1, i].ι (toSSet.map (factorThruImage f)) b' := ⟨by
    rw [← cancel_mono (toSSet.map (image.ι f)), Category.assoc, Category.assoc, hf, hb', sq.w]⟩
  exact ⟨⟨{ l := sq'.lift
            fac_left := sq'.fac_left
            fac_right := by rw [← hf, ← Category.assoc, sq'.fac_right, hb'] }⟩⟩

private theorem normalizedSurjective_of_fibration [Fibration (toSSet.map f)] (n : ℕ) :
    NormalizedSurjective f n := by
  intro b hb
  let z : Δ[n] ⟶ toSSet.obj A := SSet.yonedaEquiv.symm (0 : A _⦋n⦌)
  have hz : SSet.horn.IsCompatible (i := (0 : Fin (n + 2))) (fun _ _ => z) := by
    obtain _ | n := n
    · simp
    · intro j k hj hk hjk
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      exact (map_zero (A.δ _).hom).trans (map_zero (A.δ _).hom).symm
  obtain ⟨φ, h₁, h₂⟩ := hz.exists_lift (toSSet.map f) (SSet.yonedaEquiv.symm b) (by
    intro j hj
    obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (map_zero (f.app _).hom).trans (hb i).symm)
  refine ⟨SSet.yonedaEquiv φ, fun i => ?_, ?_⟩
  · refine (SSet.stdSimplex.yonedaEquiv_δ_comp φ i.succ).symm.trans ?_
    rw [h₁ _ (Fin.succ_ne_zero i), Equiv.apply_symm_apply]
  · refine (SSet.yonedaEquiv_comp φ (toSSet.map f)).symm.trans ?_
    rw [h₂, Equiv.apply_symm_apply]

/-- A map of simplicial abelian groups is a Kan fibration exactly when it is surjective on
normalized Moore complexes in all positive degrees. -/
theorem fibration_toSSet_map_iff :
    Fibration (toSSet.map f) ↔ ∀ n : ℕ, 0 < n →
      Function.Surjective (((normalizedMooreComplex AddCommGrpCat.{u}).map f).f n) := by
  refine ⟨fun h n hn => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (normalizedMooreComplex_map_surjective_iff f n).2 (normalizedSurjective_of_fibration f n)
  · exact fibration_of_normalizedSurjective f fun n =>
      (normalizedMooreComplex_map_surjective_iff f n).1 (h _ n.succ_pos)

end HigherAlgebra.SimplicialAbelian
