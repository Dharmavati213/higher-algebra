module

public import HigherAlgebra.FinitePointed.Defs
public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.StronglySaturatedClasses
public import HigherToposTheory.Chapter6.SquareShapeCharts
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift snd)
open HigherToposTheory (AreHomotopic IsCocartesianEdge IsCocartesianFibration IsPullbackSquare
  IsPushoutSquare squareShapeVertex)
open HigherToposTheory.StronglySaturatedClasses (squareTopEdge squareRightEdge)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse IsPointed IsZero
  rightMappingSpace rightMappingSpacePostcompose rightMappingSpaceVertexEquiv)
open scoped Simplicial

universe u

namespace HASpec

/-- Higher Algebra, Remark 2.2.1.4. Let `p : X ⟶ Assoc⊗` be a coCartesian fibration of ∞-operads
over the associative ∞-operad, with the assumptions of Example 2.2.1.3. Then the tensor product
carries `C≥m × C≥n` into `C≥(n+m)` for all integers `m` and `n`. Here `C` is the fiber over the one
object of `Assoc⊗` over `⟨1⟩`.

The associative ∞-operad is Definition 4.1.1.3. It is the nerve of the category that Construction
2.1.1.7 attaches to the operad of linear orderings, and it is written out here as follows.
* An object is a finite pointed set with a sequence of colors. There is only one color.
* A morphism from `S` to `S'` is a map `α` of pointed sets with a linear ordering on the set
  `α⁻¹{j}` for each ordinary element `j` of `S'`. The orderings are given by one relation `le` on
  the ordinary elements of `S`. Two elements are related only if they have the same ordinary image,
  and on each `α⁻¹{j}` the relation is a linear ordering. This is `IsOrdering α le`.
* In a composite, `a ≼ b` holds if and only if the image of `a` is `≼` the image of `b` and, if the
  two images agree, `a ≼ b` holds for the first map. This is the lexicographic ordering.
The first clause says that the projection of the nerve to `N(Fin∗)` is an ∞-operad.

The tensor product is the functor `⊗_f` of Remark 2.1.2.16 for a map `f` over the active map `⟨2⟩ ⟶
⟨1⟩`. Such a map is an ordering of the two elements. The usual one gives `(x, y) ↦ x ⊗ y`, and the
other one gives `(x, y) ↦ y ⊗ x`. The statement holds for both, and for every choice of `⊗_f`.

`compatible assoc p A B` lists the assumptions of Example 2.2.1.3, as explained there. `shift P n`
is the class `C≥n` of Definition 1.2.1.4, where `P` is `C≥0`. Its objects are the terms `s n` of the
families `s` indexed by the integers in which each term is a suspension of the one before and `s 0`
is in `P`.

The three conditions of an ∞-operad are written out as in Definition 2.1.1.10. Condition (2) is
asked for every choice of coCartesian lifts of the maps `ρⁱ`. Edges are maps `Δ[1] ⟶ X`, and
`nerveEdge f` is the edge of `N(Fin∗)` given by `f`. The assumption that `X` is a quasicategory is
automatic for a coCartesian fibration. -/
def connectiveTensorProducts : Prop :=
  let inert {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
    ∀ i : ULift.{u} (Fin N.arity), ∃! x : Option (ULift.{u} (Fin M.arity)), f.toFun x = some i
  let ρ (N : FinitePointed.{u}) (i : ULift.{u} (Fin N.arity)) : N ⟶ FinitePointed.obj 1 :=
    ⟨fun x ↦ if x = some i then some ⟨0⟩ else none, by simp⟩
  let isInfinityOperad (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ FinitePointed.nerve.{u}) : Prop :=
    let over (x : X _⦋0⦌) (M : FinitePointed.{u}) : Prop :=
      p.app (op ⦋0⦌) x = ComposableArrows.mk₀ M
    let edgeOver {x y : X _⦋0⦌} (e : Edge x y) {M N : FinitePointed.{u}} (f : M ⟶ N) : Prop :=
      p.app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ f
    let cocartesian {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
      IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge)
    let mapOver (x y : X _⦋0⦌) {M N : FinitePointed.{u}} (f : M ⟶ N) :
        (rightMappingSpace x y).Subcomplex :=
      { obj n := {s | ∀ v : ⦋0⦌ ⟶ n.unop,
          edgeOver (rightMappingSpaceVertexEquiv x y ((rightMappingSpace x y).map v.op s)) f}
        map g s hs v := by simpa using hs (v ≫ g.unop) }
    let comparison {M N : FinitePointed.{u}} (f : M ⟶ N) (x y : X _⦋0⦌)
        (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)) : Prop :=
      ∃ φ : (mapOver x y f : SSet.{u}) ⟶ ∏ᶜ fun i ↦ (mapOver x (z i) (f ≫ ρ N i) : SSet.{u}),
        (∀ i, φ ≫ Pi.π _ i ≫ (mapOver x (z i) (f ≫ ρ N i)).ι =
          (mapOver x y f).ι ≫ rightMappingSpacePostcompose x (e i)) ∧
        HasSimplicialHomotopyInverse φ
    let one : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N), inert f →
      ∀ x, over x M → ∃ (y : X _⦋0⦌) (e : Edge x y), edgeOver e f ∧ cocartesian e
    let two : Prop := ∀ (M N : FinitePointed.{u}) (f : M ⟶ N) (x y : X _⦋0⦌),
      over x M → over y N → ∀ (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        (∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)) → comparison f x y z e
    let three : Prop := ∀ (N : FinitePointed.{u}) (z : ULift.{u} (Fin N.arity) → X _⦋0⦌),
      (∀ i, over (z i) (FinitePointed.obj 1)) → ∃ (y : X _⦋0⦌) (e : ∀ i, Edge y (z i)),
        over y N ∧ ∀ i, edgeOver (e i) (ρ N i) ∧ cocartesian (e i)
    one ∧ two ∧ three
  let isOperadCocartesianFibration {X O : SSet.{u}} [X.Quasicategory]
      (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O) : Prop :=
    IsCocartesianFibration p ∧ isInfinityOperad X (p ≫ r)
  let β (N : FinitePointed.{u}) : N ⟶ FinitePointed.obj 1 := ⟨Option.map fun _ ↦ ⟨0⟩, rfl⟩
  let fiber {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : SSet.{u} :=
    pullback p (SSet.const T : (Δ[0] : SSet.{u}) ⟶ S)
  let inc {X S : SSet.{u}} (p : X ⟶ S) (T : S _⦋0⦌) : fiber p T ⟶ X := pullback.fst _ _
  let one : FinitePointed.nerve.{u} _⦋0⦌ := ComposableArrows.mk₀ (FinitePointed.obj 1)
  let isSum {X : SSet.{u}} (q : X ⟶ FinitePointed.nerve.{u}) {N : FinitePointed.{u}}
      (z : ULift.{u} (Fin N.arity) → X _⦋0⦌) (x : X _⦋0⦌) (e : ∀ i, Edge x (z i)) : Prop :=
    q.app (op ⦋0⦌) x = ComposableArrows.mk₀ N ∧
      ∀ i, q.app (op ⦋1⦌) (e i).edge = ComposableArrows.mk₁ (ρ N i) ∧
        IsCocartesianEdge q (SSet.yonedaEquiv.symm (e i).edge)
  let induced {X O : SSet.{u}} (p : X ⟶ O) {T T' : O _⦋0⦌} (g : Edge T T')
      (F : fiber p T ⟶ fiber p T') : Prop :=
    ∃ H : fiber p T ⊗ Δ[1] ⟶ X,
      ι₀ ≫ H = inc p T ∧ ι₁ ≫ H = F ≫ inc p T' ∧
      H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g.edge ∧
      ∀ c : (fiber p T) _⦋0⦌, IsCocartesianEdge p (lift (SSet.const c) (𝟙 _) ≫ H)
  let isTensor {X O : SSet.{u}} (p : X ⟶ O) {N : FinitePointed.{u}}
      {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {T U : O _⦋0⦌} (g : ∀ i, Edge T (T' i)) (f : Edge T U)
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∃ (F : ∀ i, fiber p T ⟶ fiber p (T' i)) (L : fiber p T ⟶ fiber p U),
      (∀ i, induced p (g i) (F i)) ∧ induced p f L ∧ AreHomotopic (Pi.lift F ≫ G) L
  let forTensor {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (Q : ∀ {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌},
        ((∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) → Prop) : Prop :=
    ∀ (N : FinitePointed.{u}) (T' : ULift.{u} (Fin N.arity) → O _⦋0⦌) (T U : O _⦋0⦌)
      (g : ∀ i, Edge T (T' i)) (f : Edge T U), isSum r T' T g →
        r.app (op ⦋1⦌) f.edge = ComposableArrows.mk₁ (β N) → ∃ G, isTensor p g f G ∧ Q G
  let carries {X O : SSet.{u}} {p : X ⟶ O} (A : ∀ T, ObjectProperty (fiber p T).HomotopyCategory)
      {N : FinitePointed.{u}} {T' : ULift.{u} (Fin N.arity) → O _⦋0⦌} {U : O _⦋0⦌}
      (G : (∏ᶜ fun i ↦ fiber p (T' i)) ⟶ fiber p U) : Prop :=
    ∀ c : (∏ᶜ fun i ↦ fiber p (T' i)) _⦋0⦌,
      (∀ i, A (T' i) (HomotopyCategory.mk ((Pi.π (fun i ↦ fiber p (T' i)) i).app (op ⦋0⦌) c))) →
        A U (HomotopyCategory.mk (G.app (op ⦋0⦌) c))
  let vertex {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) : C _⦋0⦌ :=
    σ.app (op ⦋0⦌) (squareShapeVertex i j)
  let FiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPullbackSquare σ
  let CofiberSequence {C : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Prop :=
    IsZero C (vertex σ 0 1) ∧ IsPushoutSquare σ
  let Stable (C : SSet.{u}) : Prop :=
    IsPointed C ∧
    (∀ f : Δ[1] ⟶ C, (∃ σ, FiberSequence σ ∧ squareRightEdge σ = f) ∧
      ∃ σ, CofiberSequence σ ∧ squareTopEdge σ = f) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZero C (vertex σ 0 1) →
      (FiberSequence σ ↔ CofiberSequence σ)
  let Suspension {C : SSet.{u}} (x y : C _⦋0⦌) : Prop :=
    ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, CofiberSequence σ ∧ IsZero C (vertex σ 1 0) ∧
      vertex σ 0 0 = x ∧ vertex σ 1 1 = y
  let shift {C : SSet.{u}} (P : ObjectProperty C.HomotopyCategory) (n : ℤ) :
      ObjectProperty C.HomotopyCategory := fun X ↦
    ∃ s : ℤ → C _⦋0⦌, (∀ k, Suspension (s k) (s (k + 1))) ∧
      P (HomotopyCategory.mk (s 0)) ∧ HomotopyCategory.mk (s n) = X
  let IsTStructure {C : SSet.{u}} (P Q : ObjectProperty C.HomotopyCategory) : Prop :=
    P.IsClosedUnderIsomorphisms ∧ Q.IsClosedUnderIsomorphisms ∧
    (∀ X Y, P X → shift Q (-1) Y → Subsingleton (X ⟶ Y)) ∧
    (shift P 1 ≤ P ∧ shift Q (-1) ≤ Q) ∧
    ∀ x : C _⦋0⦌, ∃ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ ∧ vertex σ 1 0 = x ∧
      P (HomotopyCategory.mk (vertex σ 0 0)) ∧ shift Q (-1) (HomotopyCategory.mk (vertex σ 1 1))
  let Exact {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
    (∀ x : C _⦋0⦌, IsZero C x → IsZero D (F.app (op ⦋0⦌) x)) ∧
    ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, FiberSequence σ → FiberSequence (σ ≫ F)
  let exactInEach {J : Type u} {C : J → SSet.{u}} {E : SSet.{u}} (G : ∏ᶜ C ⟶ E) : Prop :=
    ∀ (i : J) (s : C i ⟶ ∏ᶜ C), s ≫ Pi.π C i = 𝟙 _ →
      (∀ j, j ≠ i → ∃ c, s ≫ Pi.π C j = SSet.const c) → Exact (s ≫ G)
  let compatible {X O : SSet.{u}} (r : O ⟶ FinitePointed.nerve.{u}) (p : X ⟶ O)
      (A B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory) : Prop :=
    (∀ T, r.app (op ⦋0⦌) T = one → Stable (fiber p T) ∧ IsTStructure (A T) (B T)) ∧
      (forTensor r p fun G ↦ exactInEach G) ∧ forTensor r p fun G ↦ carries A G
  -- The associative ∞-operad `assoc : nerve Obj ⟶ N(Fin∗)` of Definition 4.1.1.3.
  let Ord (S : FinitePointed.{u}) : Type u := ULift.{u} (Fin S.arity)
  let IsOrdering {S S' : FinitePointed.{u}} (α : S ⟶ S') (le : Ord S → Ord S → Prop) : Prop :=
    (∀ a b, le a b → ∃ j, α.toFun (some a) = some j ∧ α.toFun (some b) = some j) ∧
    (∀ a j, α.toFun (some a) = some j → le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧
    ∀ a b j, α.toFun (some a) = some j → α.toFun (some b) = some j → le a b ∨ le b a
  let Obj : Type u := Σ S : FinitePointed.{u}, Ord S → PUnit.{u + 1}
  let Hom (S S' : Obj) : Type u :=
    {f : (S.1 ⟶ S'.1) × (Ord S.1 → Ord S.1 → Prop) // IsOrdering f.1 f.2}
  let idHom (S : Obj) : Hom S S := ⟨(𝟙 S.1, fun a b ↦ a = b),
    fun a _ h ↦ ⟨a, rfl, h ▸ rfl⟩, fun _ _ _ ↦ rfl, fun _ _ _ h h' ↦ h.trans h', fun _ _ h _ ↦ h,
    fun _ _ _ ha hb ↦ .inl (Option.some.inj (ha.trans hb.symm))⟩
  let compHom {S S' S'' : Obj} (f : Hom S S') (g : Hom S' S'') : Hom S S'' :=
    ⟨(f.1.1 ≫ g.1.1, fun a b ↦ ∃ i j, f.1.1.toFun (some a) = some i ∧
        f.1.1.toFun (some b) = some j ∧ g.1.2 i j ∧ (i = j → f.1.2 a b)), by
      obtain ⟨⟨α, le⟩, h₁, h₂, h₃, h₄, h₅⟩ := f
      obtain ⟨⟨α', le'⟩, h₁', h₂', h₃', h₄', h₅'⟩ := g
      have lift (a : Ord S.1) (k) (h : α'.toFun (α.toFun (some a)) = some k) :
          ∃ i, α.toFun (some a) = some i ∧ α'.toFun (some i) = some k := by
        cases hi : α.toFun (some a) with
        | none => rw [hi, α'.map_point] at h; cases h
        | some i => exact ⟨i, rfl, hi ▸ h⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro a b ⟨i, j, hi, hj, h, -⟩
        obtain ⟨k, hk, hk'⟩ := h₁' i j h
        exact ⟨k, (congrArg α'.toFun hi).trans hk, (congrArg α'.toFun hj).trans hk'⟩
      · intro a k h
        obtain ⟨i, hi, hk⟩ := lift a k h
        exact ⟨i, i, hi, hi, h₂' i k hk, fun _ ↦ h₂ a i hi⟩
      · rintro a b c ⟨i, j, hi, hj, h, h'⟩ ⟨j', l, hj', hl, k, k'⟩
        obtain rfl := Option.some.inj (hj.symm.trans hj')
        refine ⟨i, l, hi, hl, h₃' i j l h k, fun e ↦ ?_⟩
        subst e
        obtain rfl := h₄' _ _ h k
        exact h₃ a b c (h' rfl) (k' rfl)
      · rintro a b ⟨i, j, hi, hj, h, h'⟩ ⟨j', i', hj', hi', k, k'⟩
        obtain rfl := Option.some.inj (hj.symm.trans hj')
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        obtain rfl := h₄' _ _ h k
        exact h₄ a b (h' rfl) (k' rfl)
      · intro a b k ha hb
        obtain ⟨i, hi, hk⟩ := lift a k ha
        obtain ⟨j, hj, hk'⟩ := lift b k hb
        by_cases e : i = j
        · subst e
          exact (h₅ a b i hi hj).imp (fun h ↦ ⟨i, i, hi, hj, h₂' i k hk, fun _ ↦ h⟩)
            fun h ↦ ⟨i, i, hj, hi, h₂' i k hk, fun _ ↦ h⟩
        · exact (h₅' i j k hk hk').imp (fun h ↦ ⟨i, j, hi, hj, h, fun h' ↦ (e h').elim⟩)
            fun h ↦ ⟨j, i, hj, hi, h, fun h' ↦ (e h'.symm).elim⟩⟩
  have hom_ext {S S' : Obj} {f g : Hom S S'} (h : f.1.1 = g.1.1)
      (h' : ∀ a b, f.1.2 a b ↔ g.1.2 a b) : f = g :=
    Subtype.ext (Prod.ext h (funext fun a ↦ funext fun b ↦ propext (h' a b)))
  letI : SmallCategory Obj :=
    { Hom := Hom
      id := idHom
      comp := compHom
      id_comp f := hom_ext rfl fun a b ↦ by
        constructor
        · rintro ⟨i, j, hi, hj, h, -⟩
          obtain rfl := Option.some.inj hi
          obtain rfl := Option.some.inj hj
          exact h
        · exact fun h ↦ ⟨a, b, rfl, rfl, h, fun e ↦ e⟩
      comp_id f := hom_ext rfl fun a b ↦ by
        constructor
        · rintro ⟨i, j, -, -, h, h'⟩
          exact h' h
        · intro h
          obtain ⟨j, ha, hb⟩ := f.2.1 a b h
          exact ⟨j, j, ha, hb, rfl, fun _ ↦ h⟩
      assoc f g h := hom_ext rfl fun a b ↦ by
        constructor
        · rintro ⟨k, l, hk, hl, hh, h'⟩
          cases hi : f.1.1.toFun (some a) with
          | none =>
            have : g.1.1.toFun (f.1.1.toFun (some a)) = some k := hk
            rw [hi, g.1.1.map_point] at this; cases this
          | some i =>
            cases hj : f.1.1.toFun (some b) with
            | none =>
              have : g.1.1.toFun (f.1.1.toFun (some b)) = some l := hl
              rw [hj, g.1.1.map_point] at this; cases this
            | some j =>
              have key (e : k = l) : g.1.2 i j ∧ (i = j → f.1.2 a b) := by
                obtain ⟨i', j', hi', hj', H⟩ := h' e
                obtain rfl := Option.some.inj (hi.symm.trans hi')
                obtain rfl := Option.some.inj (hj.symm.trans hj')
                exact H
              refine ⟨i, j, hi, hj, ⟨k, l, (congrArg g.1.1.toFun hi).symm.trans hk,
                (congrArg g.1.1.toFun hj).symm.trans hl, hh, fun e ↦ (key e).1⟩, fun e ↦ ?_⟩
              subst e
              exact (key (Option.some.inj (hk.symm.trans
                ((congrArg g.1.1.toFun (hi.trans hj.symm)).trans hl)))).2 rfl
        · rintro ⟨i, j, hi, hj, ⟨k, l, hk, hl, hh, h'⟩, h''⟩
          exact ⟨k, l, (congrArg g.1.1.toFun hi).trans hk, (congrArg g.1.1.toFun hj).trans hl, hh,
            fun e ↦ ⟨i, j, hi, hj, h' e, h''⟩⟩ }
  let assoc : nerve Obj ⟶ FinitePointed.nerve.{u} :=
    nerveMap { obj S := S.1, map f := f.1.1 : Obj ⥤ FinitePointed.{u} }
  isInfinityOperad (nerve Obj) assoc ∧
  ∀ (X : SSet.{u}) [X.Quasicategory] (p : X ⟶ nerve Obj), isOperadCocartesianFibration assoc p →
    ∀ A B : ∀ T, ObjectProperty (fiber p T).HomotopyCategory, compatible assoc p A B →
      let c (n : ℕ) : Obj := ⟨FinitePointed.obj n, fun _ ↦ ⟨⟩⟩
      let C : SSet.{u} := fiber p (ComposableArrows.mk₀ (c 1))
      let above (n : ℤ) : ObjectProperty C.HomotopyCategory := shift (A _) n
      ∀ (g : ULift.{u} (Fin 2) → (c 2 ⟶ c 1)) (f : c 2 ⟶ c 1), (∀ i, (g i).1.1 = ρ _ i) →
        f.1.1 = β _ → ∀ G : C ⊗ C ⟶ C,
          isTensor p (T' := fun _ ↦ ComposableArrows.mk₀ (c 1)) (fun i ↦ nerve.edgeMk (g i))
            (nerve.edgeMk f) (lift (Pi.π (fun _ ↦ C) ⟨0⟩) (Pi.π (fun _ ↦ C) ⟨1⟩) ≫ G) →
            ∀ (m n : ℤ) (x y : C _⦋0⦌), above m (HomotopyCategory.mk x) →
              above n (HomotopyCategory.mk y) →
                above (n + m) (HomotopyCategory.mk (G.app (op ⦋0⦌) (x, y)))

end HASpec
