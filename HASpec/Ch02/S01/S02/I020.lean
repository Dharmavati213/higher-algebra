module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter2.CocartesianEdges
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open HigherToposTheory (IsCocartesianEdge IsCocartesianFibration)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.1.2.20. Let `p : X ⟶ N(Fin∗)` be a symmetric monoidal ∞-category and
let `C` be its fiber over `⟨1⟩`. This is the underlying ∞-category. There are two claims.
* The active maps `⟨0⟩ ⟶ ⟨1⟩` and `⟨2⟩ ⟶ ⟨1⟩` determine functors `Δ[0] ⟶ C` and `C ⊗ C ⟶ C`, up to
  a contractible space of choices. Here `C ⊗ C` is the product of simplicial sets.
* For all choices of these functors `e` and `T`, the homotopy category of `C` has a symmetric
  monoidal structure. Its unit is the object `e`, and its tensor product is the functor induced
  by `T`. Its unit, associativity and symmetry isomorphisms are the ones that come from `p`.

A symmetric monoidal ∞-category is meant in the sense of Definition 2.0.0.7. This is a coCartesian
fibration with condition (∗), which is `starForAll`. By Example 2.1.2.18 it is the same as a
coCartesian fibration of ∞-operads over `N(Fin∗)`.

`transport f H` says that `H` is a natural family of `p`-coCartesian edges over `f`. Let `x` be a
family of `n` functors `A ⟶ C`. A `choice` consists of a functor from `A` to the fiber over `⟨n⟩`,
families `Kᵢ` of coCartesian edges from it to the `xᵢ` over the maps `ρⁱ`, and one more such family
`H` over the active map `β : ⟨n⟩ ⟶ ⟨1⟩`. Its value is the end of `H`. This is the functor of
Remark 2.1.2.16 for `β`, applied to `x`. The unit is the case `n = 0`, and the tensor product is the
case `n = 2` with the two projections of `C ⊗ C`. So a choice of `e` or `T` includes the families of
coCartesian edges.

The first claim says that a choice on `A` extends along every monomorphism `A ⟶ B`. For empty `A`
this gives the existence of a choice. For the boundary inclusions of `B ⊗ Δ[k]` it says that the
simplicial set of choices for `x` is a contractible Kan complex. It is stated for every `n`.

In the second claim, the axioms up to homotopy are read as Mathlib's axioms of a symmetric monoidal
category for the homotopy category. The isomorphisms are those of the discussion before Definition
2.0.0.7. They are fixed by equations in the homotopy category of `X`. There the chosen families give
an object `v x y` over `⟨2⟩` with maps `k₁` to `x`, `k₂` to `y` and `m` to `x ⊗ y`, and a map `n` to
the unit from an object `v₀` over `⟨0⟩`. A map to `v x y` is determined by its composites with `k₁`
and `k₂`.
* Symmetry. Let `s : v x y ⟶ v y x` exchange the two entries. Then `s` followed by `m` is `m`
  followed by the braiding.
* Unit. Let `s` be the map from `x` to `v 𝟙 x` that is the identity in the second entry and factors
  through `n` in the first entry. Then `s` followed by `m` is the inverse of the left unitor. The
  law for the right unitor is the same with the two entries exchanged.
* Associativity. Take maps from one object `w` to the pairs `(x, y)`, `(x ⊗ y, z)`, `(y, z)` and
  `(x, y ⊗ z)` that agree in the entries `x`, `y`, `z` and are compatible with `m` in the entries
  `x ⊗ y` and `y ⊗ z`. The two resulting maps from `w` to `(x ⊗ y) ⊗ z` and `x ⊗ (y ⊗ z)` differ by
  the associator. The main case is an object `w` over `⟨3⟩` with the entries `x`, `y`, `z`.

These maps exist by condition (∗), and `m` is universal, so the laws determine the isomorphisms.
Coherence above the homotopy category is not part of the statement. -/
def symmetricMonoidalOperations : Prop :=
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}),
    let fiber (M : FinitePointed.{u}) : SSet.{u} :=
      pullback p (SSet.const (ComposableArrows.mk₀ M) : (Δ[0] : SSet.{u}) ⟶ FinitePointed.nerve)
    let transport {A : SSet.{u}} {M N : FinitePointed.{u}} (f : M ⟶ N) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ∧
        ∀ a : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const a) (𝟙 _) ≫ H)
    let induced {M N : FinitePointed.{u}} (f : M ⟶ N) (F : fiber M ⟶ fiber N) : Prop :=
      ∃ H : fiber M ⊗ Δ[1] ⟶ X,
        ι₀ ≫ H = pullback.fst _ _ ∧ ι₁ ≫ H = F ≫ pullback.fst _ _ ∧ transport f H
    let starForAll : Prop := ∀ (N : FinitePointed.{u})
      (F : ULift.{u} (Fin N.arity) → (fiber N ⟶ fiber (FinitePointed.obj 1))),
        (∀ i, induced (ρ N i) (F i)) → categoricalEquivalences (Pi.lift F)
    IsCocartesianFibration p ∧ starForAll →
      let C : SSet.{u} := fiber (FinitePointed.obj 1)
      let choice (N : FinitePointed.{u}) {A : SSet.{u}} (x : ULift.{u} (Fin N.arity) → (A ⟶ C))
          (K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X)) (H : A ⊗ Δ[1] ⟶ X) : Prop :=
        (∀ i, transport (ρ N i) (K i) ∧ ι₀ ≫ K i = ι₀ ≫ H ∧ ι₁ ≫ K i = x i ≫ pullback.fst _ _) ∧
          transport (β N) H
      (∀ (N : FinitePointed.{u}) (A B : SSet.{u}) (j : A ⟶ B) [Mono j]
        (x : ULift.{u} (Fin N.arity) → (B ⟶ C)) (K : ULift.{u} (Fin N.arity) → (A ⊗ Δ[1] ⟶ X))
        (H : A ⊗ Δ[1] ⟶ X), choice N (fun i ↦ j ≫ x i) K H →
          ∃ K' H', choice N x K' H' ∧ (∀ i, j ▷ Δ[1] ≫ K' i = K i) ∧ j ▷ Δ[1] ≫ H' = H) ∧
      -- `f` is the class of the edge of `X` that `G` gives at the vertex `a`.
      let component {A : SSet.{u}} (G : A ⊗ Δ[1] ⟶ X) (a : A _⦋0⦌) {v w : X.HomotopyCategory}
          (f : v ⟶ w) : Prop :=
        ∃ d : Edge (HomotopyCategory.objEquiv v) (HomotopyCategory.objEquiv w),
          SSet.yonedaEquiv.symm d.edge = lift (SSet.const a) (𝟙 _) ≫ G ∧ HomotopyCategory.homMk d = f
      let ι : C.HomotopyCategory ⥤ X.HomotopyCategory := mapHomotopyCategory (pullback.fst _ _)
      ∀ (e : (Δ[0] : SSet.{u}) ⟶ C) (T : C ⊗ C ⟶ C) K₀ H₀ K H,
        choice (FinitePointed.obj 0) (fun i ↦ i.down.elim0) K₀ H₀ → ι₁ ≫ H₀ = e ≫ pullback.fst _ _ →
        choice (FinitePointed.obj 2) (fun i ↦ ![fst C C, snd C C] i.down) K H →
        ι₁ ≫ H = T ≫ pullback.fst _ _ →
          ∃ (_ : MonoidalCategory C.HomotopyCategory) (_ : SymmetricCategory C.HomotopyCategory),
            𝟙_ C.HomotopyCategory = HomotopyCategory.mk (SSet.yonedaEquiv e) ∧
            tensor C.HomotopyCategory =
              Truncated.HomotopyCategory.BinaryProduct.inverse _ _ ⋙ mapHomotopyCategory T ∧
            ∃ (v₀ : X.HomotopyCategory) (n : v₀ ⟶ ι.obj (𝟙_ _))
              (v : C.HomotopyCategory → C.HomotopyCategory → X.HomotopyCategory)
              (k₁ : ∀ x y, v x y ⟶ ι.obj x) (k₂ : ∀ x y, v x y ⟶ ι.obj y)
              (m : ∀ x y, v x y ⟶ ι.obj (x ⊗ y)),
              component H₀ (SSet.yonedaEquiv (𝟙 _)) n ∧
              (∀ x y : C _⦋0⦌, component (K ⟨0⟩) (x, y) (k₁ (.mk x) (.mk y)) ∧
                component (K ⟨1⟩) (x, y) (k₂ (.mk x) (.mk y)) ∧
                component H (x, y) (m (.mk x) (.mk y))) ∧
              (∀ x y (s : v x y ⟶ v y x), s ≫ k₁ y x = k₂ x y → s ≫ k₂ y x = k₁ x y →
                m x y ≫ ι.map (β_ x y).hom = s ≫ m y x) ∧
              (∀ x (t : ι.obj x ⟶ v₀) (s : ι.obj x ⟶ v (𝟙_ _) x), s ≫ k₁ _ x = t ≫ n →
                s ≫ k₂ _ x = 𝟙 _ → s ≫ m _ x ≫ ι.map (λ_ x).hom = 𝟙 _) ∧
              (∀ x (t : ι.obj x ⟶ v₀) (s : ι.obj x ⟶ v x (𝟙_ _)), s ≫ k₁ x _ = 𝟙 _ →
                s ≫ k₂ x _ = t ≫ n → s ≫ m x _ ≫ ι.map (ρ_ x).hom = 𝟙 _) ∧
              ∀ x y z w (a : w ⟶ v x y) (b : w ⟶ v (x ⊗ y) z) (c : w ⟶ v y z) (d : w ⟶ v x (y ⊗ z)),
                b ≫ k₁ _ z = a ≫ m x y → d ≫ k₂ x _ = c ≫ m y z → d ≫ k₁ x _ = a ≫ k₁ x y →
                c ≫ k₁ y z = a ≫ k₂ x y → c ≫ k₂ y z = b ≫ k₂ _ z →
                  b ≫ m _ z ≫ ι.map (α_ x y z).hom = d ≫ m x _

end HASpec
