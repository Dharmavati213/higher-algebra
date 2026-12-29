module

public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter3.SharpCategoricalEquivalences
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
public import Mathlib.CategoryTheory.Widesubcategory

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HigherToposTheory
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Proposition 4.7.2.8 (p. 679). The commutative square
```
N(Δ₊) × Λ²₀ ⟶ N(Δ₊)
      ↓          ↓
N(Δ₊) × Δ²  ⟶ N(Δ₋∞)
```
is a homotopy pushout square of simplicial sets with respect to the Joyal model structure.

Here `Δ₋∞` is Notation 4.7.2.1 (modeled as the wide subcategory of `SimplexCategory` on maps
preserving `0`, identifying `[n] ∪ {-∞}` with `⦋n + 1⦌`), `j : Δ₊ ⥤ Δ₋∞` is the canonical
inclusion, `ρ : Δ₊ ⥤ Δ₊` is the shift `[n] ↦ [0] ⋆ [n] ≅ [n + 1]`, `α : 𝟭 Δ₊ ⟶ ρ` is the
inclusion `[n] ↪ [0] ⋆ [n]`, and `β : ρ ⋙ j ⟶ j` is the collapse `SimplexCategory.σ 0` sending
both `-∞` and `0` to `-∞` and `k` to `k - 1` for `k > 0`.

Since `j(α) ≫ β = 𝟙 j`, the triple `(j, j ∘ ρ, j)` with edges `j(α)` (`0 → 1`), `𝟙 j` (`0 → 2`),
and `β` (`1 → 2`) determines a unique simplicial map `bottom : N(Δ₊) ⊗ Δ[2] ⟶ N(Δ₋∞)` (specified
by `IsBottom bottom` on simplices `(σ, τ)` via `objH` and `homH`). Restricting `bottom` along
`𝟙 N(Δ₊) ⊗ₘ (Λ[2, 0]).ι` factors uniquely through the monomorphism `jMap : N(Δ₊) ⟶ N(Δ₋∞)` via a
map `top` (since `Λ[2, 0]` omits the edge `1 → 2` where `β` lives). The proposition asserts that
the resulting commutative square is a homotopy pushout square in `joyalModelCategory.{u}`. -/
def splitSimplicialHomotopyPushout : Prop :=
  let PreservesBot : MorphismProperty SimplexCategory :=
    fun _ _ f => f.toOrderHom 0 = 0
  have : PreservesBot.IsMultiplicative :=
    { id_mem := fun _ => rfl
      comp_mem := fun f g hf hg => by
        change g.toOrderHom (f.toOrderHom 0) = 0
        rw [hf, hg] }
  let ΔNegInf := WideSubcategory PreservesBot
  let shiftMap {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
    SimplexCategory.Hom.mk ⟨fun i => Fin.cases 0 (fun t => (f.toOrderHom t).succ) i, by
      intro a b hab
      revert hab
      refine Fin.cases (fun _ => Fin.zero_le _) (fun a' =>
        Fin.cases (fun h => absurd h (by simp))
          (fun b' h => Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)))
          b) a⟩
  let ρ₀ : AugmentedSimplexCategory ⥤ SimplexCategory :=
    WithInitial.lift (Z := ⦋0⦌)
      { obj := fun m => ⦋m.len + 1⦌
        map := fun f => shiftMap f
        map_id := fun m => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        map_comp := fun f g => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
      (fun m => SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)
      (fun _ _ _ => by ext i; rfl)
  let ρ : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory :=
    ρ₀ ⋙ AugmentedSimplexCategory.inclusion
  let j : AugmentedSimplexCategory ⥤ ΔNegInf :=
    { obj := fun x => ⟨ρ₀.obj x⟩
      map := fun {x y} f => ⟨ρ₀.map f, by
        cases x with
        | star => cases y <;> rfl
        | of m =>
          cases y with
          | star => exact PEmpty.elim f
          | of n => rfl⟩
      map_id := fun x => by apply InducedWideCategory.Hom.ext; exact ρ₀.map_id x
      map_comp := fun f g => by apply InducedWideCategory.Hom.ext; exact ρ₀.map_comp f g }
  let αApp (x : AugmentedSimplexCategory) : x ⟶ ρ.obj x :=
    match x with
    | .star => WithInitial.starInitial.to _
    | .of m => AugmentedSimplexCategory.inclusion.map (SimplexCategory.δ (0 : Fin (m.len + 2)))
  let βApp (x : AugmentedSimplexCategory) : j.obj (ρ.obj x) ⟶ j.obj x :=
    ⟨SimplexCategory.σ (0 : Fin ((ρ₀.obj x).len + 1)), by
      change Fin.predAbove 0 0 = 0; rfl⟩
  let objH (x : AugmentedSimplexCategory) (k : Fin 3) : ΔNegInf :=
    match k with
    | 0 => j.obj x
    | 1 => j.obj (ρ.obj x)
    | 2 => j.obj x
  let homH {x y : AugmentedSimplexCategory} (f : x ⟶ y) {k l : Fin 3} (h : k ≤ l) :
      objH x k ⟶ objH y l :=
    match k, l, h with
    | 0, 0, _ => j.map f
    | 0, 1, _ => j.map (f ≫ αApp y)
    | 0, 2, _ => j.map f
    | 1, 1, _ => j.map (ρ.map f)
    | 1, 2, _ => j.map (ρ.map f) ≫ βApp y
    | 2, 2, _ => j.map f
    | 1, 0, h => absurd h (by decide)
    | 2, 0, h => absurd h (by decide)
    | 2, 1, h => absurd h (by decide)
  let NPlus : SSet.{u} := nerve (AsSmall.{u} AugmentedSimplexCategory)
  let NNegInf : SSet.{u} := nerve (AsSmall.{u} ΔNegInf)
  let jMap : NPlus ⟶ NNegInf := nerveMap (AsSmall.down ⋙ j ⋙ AsSmall.up)
  let IsBottom (bottom : NPlus ⊗ (Δ[2] : SSet.{u}) ⟶ NNegInf) : Prop :=
    ∀ (n : ℕ) (σ : NPlus _⦋n⦌) (τ : (Δ[2] : SSet.{u}) _⦋n⦌),
      let t := (SSet.stdSimplex.objEquiv τ).toOrderHom
      let s := bottom.app (.op ⦋n⦌) (σ, τ)
      ∃ hObj : ∀ i, s.obj i = AsSmall.up.obj (objH (AsSmall.down.obj (σ.obj i)) (t i)),
        ∀ (a b : Fin (n + 1)) (hab : a ⟶ b),
          s.map hab = eqToHom (hObj a) ≫
            AsSmall.up.map (homH (AsSmall.down.map (σ.map hab)) (t.monotone (leOfHom hab))) ≫
            eqToHom (hObj b).symm
  (∃! bottom : NPlus ⊗ (Δ[2] : SSet.{u}) ⟶ NNegInf, IsBottom bottom) ∧
  ∀ bottom : NPlus ⊗ (Δ[2] : SSet.{u}) ⟶ NNegInf, IsBottom bottom →
    (∃! top : NPlus ⊗ ((SSet.horn 2 0 : (Δ[2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ NPlus,
      top ≫ jMap = (𝟙 NPlus ⊗ₘ (SSet.horn 2 0 : (Δ[2] : SSet.{u}).Subcomplex).ι) ≫ bottom) ∧
    ∀ (top : NPlus ⊗ ((SSet.horn 2 0 : (Δ[2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ NPlus)
      (hcomm : top ≫ jMap =
        (𝟙 NPlus ⊗ₘ (SSet.horn 2 0 : (Δ[2] : SSet.{u}).Subcomplex).ι) ≫ bottom),
      let := joyalModelCategory.{u}
      IsHomotopyPushout (CommSq.mk hcomm)

end HASpec
