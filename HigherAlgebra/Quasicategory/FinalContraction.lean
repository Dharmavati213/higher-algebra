module

public import HigherAlgebra.Quasicategory.Cylinders
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import LeanFormalizations.Quasicategories.InitialObjects
import HigherAlgebra.Quasicategories.CellExtension
import HigherAlgebra.Quasicategories.Triangles
import HigherToposTheory.Chapter6.EdgeClassesInHomotopyCategory

/-!
# Contractions to a final object

Let `S` be a simplicial set with a final vertex `z`, and let `α` be an arrow from `s` to `z`. We
construct a homotopy from the identity of `S` to the constant map with value `z` whose component
at `s` is the arrow `α`. We also show that an arrow between final objects is an equivalence.
-/

public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open CartesianMonoidalCategory (lift)
open HigherToposTheory.IntervalCorrespondence (intervalEdge)
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategory

/-- An arrow between final objects of an ∞-category is an equivalence. -/
theorem isEquivalenceEdge_of_isFinal {X : SSet.{u}} [X.Quasicategory]
    {e : (Δ[1] : SSet.{u}) ⟶ X}
    (h₀ : IsFinal X (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (h₁ : IsFinal X (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) :
    IsEquivalenceEdge e := by
  obtain ⟨a, ha⟩ := Quasicategories.IsArrow.exists_edge (f := e) ⟨rfl, rfl⟩
  obtain ⟨t₀⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h₀).isTerminal_homotopyCategory
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 h₁).isTerminal_homotopyCategory
  rw [← ha, EdgeClass.isEquivalenceEdge_edge_iff]
  exact Limits.isIso_of_isTerminal t₀ t₁ _

/-- A simplex of the interval is constant with value `0`, or its last vertex is `1`. -/
private theorem interval_cases {m : ℕ} (t : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (∀ (K : SSet.{u}) (x : K _⦋m⦌),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app _ x = t) ∨
    SSet.stdSimplex.obj₀Equiv.symm 1 =
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op t := by
  by_cases h : SSet.stdSimplex.asOrderHom t (Fin.last m) = 1
  · refine .inr (SSet.stdSimplex.ext _ _ fun k => ?_)
    exact h.symm
  · refine .inl fun K x => SSet.stdSimplex.ext _ _ fun k => ?_
    have := (SSet.stdSimplex.asOrderHom t).monotone (Fin.le_last k)
    change 0 = SSet.stdSimplex.asOrderHom t k
    revert this h
    generalize SSet.stdSimplex.asOrderHom t k = r, SSet.stdSimplex.asOrderHom t (Fin.last m) = r'
    revert r r'
    decide

private theorem const_app_eq {K K' X : SSet.{u}} (x : X _⦋0⦌) {m : ℕ} (y : K _⦋m⦌) (y' : K' _⦋m⦌) :
    (SSet.const x : K ⟶ X).app _ y = (SSet.const x : K' ⟶ X).app _ y' := by
  simp

/-- An arrow is constant on the constant simplices of the interval. -/
private theorem app_const {S : SSet.{u}} (α : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) {K : SSet.{u}}
    {m : ℕ} (y : K _⦋m⦌) {t : (Δ[1] : SSet.{u}) _⦋m⦌}
    (ht : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : K ⟶ Δ[1]).app _ y = t) :
    α.app _ t =
      (SSet.const (α.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) : K ⟶ S).app _ y := by
  subst ht
  rw [← SSet.const_comp]
  rfl

/-- Let `z` be a final vertex of `S` and let `α` be an arrow with target `z`. Then there is a
homotopy from the identity of `S` to the constant map with value `z` that is equal to `α` at the
source of `α`. -/
theorem exists_contraction_of_isFinal {S : SSet.{u}} {z : S _⦋0⦌} (hz : IsFinal S z)
    (α : (Δ[1] : SSet.{u}) ⟶ S) (hα : α.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = z) :
    ∃ H : S ⊗ (Δ[1] : SSet.{u}) ⟶ S, SSet.ι₀ ≫ H = 𝟙 S ∧ SSet.ι₁ ≫ H = SSet.const z ∧
      intervalEdge (α.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = α := by
  let K (j : Option (Fin 2)) : SSet.{u} := match j with
    | none => Δ[1]
    | some _ => S
  let l (j : Option (Fin 2)) : K j ⟶ S ⊗ (Δ[1] : SSet.{u}) := match j with
    | none => intervalEdge (α.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
    | some 0 => SSet.ι₀
    | some 1 => SSet.ι₁
  let g (j : Option (Fin 2)) : K j ⟶ S := match j with
    | none => α
    | some 0 => 𝟙 S
    | some 1 => SSet.const z
  have c₀ (m : ℕ) (t : (Δ[1] : SSet.{u}) _⦋m⦌) (x : S _⦋m⦌)
      (h : (l none).app _ t = (l (some 0)).app _ x) : α.app _ t = x := by
    refine (app_const α 0 x (congrArg Prod.snd h).symm).trans ?_
    exact (const_app_eq (K' := Δ[1]) _ _ t).trans (congrArg Prod.fst h)
  have c₁ (m : ℕ) (t : (Δ[1] : SSet.{u}) _⦋m⦌) (x : S _⦋m⦌)
      (h : (l none).app _ t = (l (some 1)).app _ x) :
      α.app _ t = (SSet.const z : S ⟶ S).app _ x := by
    exact (app_const α 1 x (congrArg Prod.snd h).symm).trans (by rw [hα])
  have c₂ (m : ℕ) (x y : S _⦋m⦌) : (l (some 0)).app _ x ≠ (l (some 1)).app _ y := by
    intro h
    have := congrArg (fun w => SSet.stdSimplex.asOrderHom w.2 0) h
    exact absurd (show (0 : Fin 2) = 1 from this) (by decide)
  obtain ⟨F, hF⟩ := Quasicategories.exists_extension_of_family l g (by
    rintro (_ | i) (_ | j) m x y hxy
    · exact congrArg _ (congrArg Prod.snd hxy)
    · fin_cases j
      · exact c₀ m x y hxy
      · exact c₁ m x y hxy
    · fin_cases i
      · exact (c₀ m y x hxy.symm).symm
      · exact (c₁ m y x hxy.symm).symm
    · fin_cases i <;> fin_cases j
      · exact congrArg _ (congrArg Prod.fst hxy)
      · exact absurd hxy (c₂ m x y)
      · exact absurd hxy.symm (c₂ m y x)
      · exact const_app_eq _ _ _) (by
    rintro m ⟨x, t⟩
    rcases interval_cases t with ht | ht
    · exact .inl ⟨some 0, x, Prod.ext rfl (ht S x)⟩
    · refine .inr (.inr ⟨some 1, S.map (SimplexCategory.const _ _ (Fin.last m)).op x,
        Prod.ext rfl ht, ?_⟩)
      exact (show (SSet.const z : S ⟶ S).app (op ⦋0⦌) _ = z by simp).symm ▸ hz)
  exact ⟨F, hF (some 0), hF (some 1), hF none⟩

end HigherAlgebra.Quasicategory
