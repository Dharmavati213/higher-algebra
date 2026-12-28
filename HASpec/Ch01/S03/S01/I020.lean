module

public import HigherToposTheory.Chapter2.JoyalModelCategory
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Ring.NegOnePow

@[expose] public section

open CategoryTheory Finset HomotopicalAlgebra

universe u

namespace HASpec

/-- Higher Algebra, Proposition 1.3.1.20. Let `k` be a commutative ring. The differential graded
nerve is a right Quillen functor from the category of differential graded categories over `k`,
with the model structure of Proposition 1.3.1.19, to simplicial sets with the Joyal model
structure.

The category `DG` and the conditions `IsW` and `IsF` are the same as in the statement of
Proposition 1.3.1.19. There `C` in `DG` has objects `Ob C`, mapping complexes `Map C X Y`,
composites `comp C h g f` of `g` and `f`, and identities `one C X`. A morphism `F` is a
differential graded functor, with `F.1.1` on objects and `F.1.2` on mapping complexes. `Hty` is
the relation of being homotopic, and `IsInv f` says that `f` represents an isomorphism in the
homotopy category. `IsW F` says that `F` is an equivalence on homotopy categories and a
quasi-isomorphism on mapping complexes. `IsF F` says that `F` lifts isomorphisms of homotopy
categories with given source and is surjective in each degree on mapping complexes.

The nerve is that of Construction 1.3.1.6.
* `IsSub I a b m` says that the subset `I` of `[n]` has least element `a`, greatest element `b` and
  `m` elements between them, with `a < b`.
* `Fam Map n` consists of the families of objects `X_i` and of elements `f_I` of degree `m` in the
  mapping complex from `X_a` to `X_b`. `Eqn Map comp x` is equation (1.1).
* `op Map one α x` is the printed action of a monotone map `α`.

The statement gives a functor `N` from `DG` to simplicial sets with the following properties.
* The bijections `e C n` identify the `n`-simplices of `N C` with the families that satisfy (1.1),
  and the simplicial operators are given by `op`. A differential graded functor `F` sends a family
  `X_i`, `f_I` to the family `F X_i`, `F f_I`. This determines `N` up to isomorphism.
* `N` is right Quillen. This means that `N` has a left adjoint, sends fibrations to fibrations, and
  sends trivial fibrations to trivial fibrations.

A model structure on `DG` is not a hypothesis. By Proposition 1.3.1.19 there is exactly one model
structure whose weak equivalences and fibrations are the maps with `IsW` and `IsF`. Its fibrations
and trivial fibrations are therefore the maps with `IsF` and with both conditions, and the
statement is written with these conditions. So it does not depend on Proposition 1.3.1.19 to be
meaningful. On simplicial sets the classes are those of the library's Joyal model structure.

The ring, the sets of objects and the modules lie in one universe `u`, as in Proposition
1.3.1.19. -/
def dgNerveRightQuillen : Prop :=
  ∀ (k : Type u) [CommRing k],
    let IsSub {n : ℕ} (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) : Prop :=
      a ∈ I ∧ b ∈ I ∧ a < b ∧ (∀ i ∈ I, a ≤ i ∧ i ≤ b) ∧ #I = m + 2
    let Fam {C : Type u} (Map : C → C → ChainComplex (ModuleCat.{u} k) ℤ) (n : ℕ) : Type u :=
      Σ X : Fin (n + 1) → C, ∀ (I : Finset (Fin (n + 1))) {a b : Fin (n + 1)} {m : ℤ},
        IsSub I a b m → (Map (X a) (X b)).X m
    let Eqn {C : Type u} (Map : C → C → ChainComplex (ModuleCat.{u} k) ℤ)
        (comp : ∀ {X Y Z : C} {p q n : ℤ}, p + q = n →
          (Map Y Z).X p → (Map X Y).X q → (Map X Z).X n)
        {n : ℕ} (x : Fam Map n) : Prop :=
      ∀ (I : Finset (Fin (n + 1))) (a b : Fin (n + 1)) (m : ℤ) (h : IsSub I a b m),
        (Map (x.1 a) (x.1 b)).d m (m - 1) (x.2 I h) =
          ∑ i : {i // i ∈ I ∧ a < i ∧ i < b}, (-1 : ℤ) ^ #{j ∈ I | i.1 < j} •
            (x.2 (I.erase i) (by grind : IsSub _ a b (m - 1)) -
              comp (by
                  grind [card_union_add_card_inter,
                    show {j ∈ I | i.1 ≤ j} ∪ {j ∈ I | j ≤ i.1} = I by grind,
                    show {j ∈ I | i.1 ≤ j} ∩ {j ∈ I | j ≤ i.1} = {i.1} by grind] :
                  (#{j ∈ I | i.1 ≤ j} - 2 : ℤ) + (#{j ∈ I | j ≤ i.1} - 2) = m - 1)
                (x.2 {j ∈ I | i.1 ≤ j} (by grind : IsSub _ i b _))
                (x.2 {j ∈ I | j ≤ i.1} (by grind : IsSub _ a i _)))
    let op {C : Type u} (Map : C → C → ChainComplex (ModuleCat.{u} k) ℤ)
        (one : ∀ X : C, (Map X X).X 0) {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1))
        (x : Fam Map n) : Fam Map m :=
      ⟨fun j => x.1 (α j), fun J {a b} {q} h =>
        open Classical in
        if hα : Set.InjOn α J then
          x.2 (J.image α) (by
            grind [card_image_of_injOn, Set.InjOn, α.monotone h.2.2.1.le, OrderHom.monotone,
              Monotone] : IsSub _ (α a) (α b) q)
        else if hJ : #J = 2 ∧ α a = α b then cast (by grind) (one (x.1 (α a)))
        else 0⟩
    let Data : Type (u + 1) :=
      Σ (C : Type u) (Map : C → C → ChainComplex (ModuleCat.{u} k) ℤ),
        (∀ (X Y Z : C) ⦃p q n : ℤ⦄, p + q = n →
          ((Map Y Z).X p →ₗ[k] (Map X Y).X q →ₗ[k] (Map X Z).X n)) × (∀ X : C, (Map X X).X 0)
    let IsDG : Data → Prop := fun ⟨C, Map, comp, one⟩ =>
      (∀ (X Y Z : C) (p q n : ℤ) (h : p + q = n) (g : (Map Y Z).X p) (f : (Map X Y).X q),
        (Map X Z).d n (n - 1) (comp X Y Z h g f) =
          comp X Y Z (by lia : p - 1 + q = n - 1) ((Map Y Z).d p (p - 1) g) f +
            p.negOnePow •
              comp X Y Z (by lia : p + (q - 1) = n - 1) g ((Map X Y).d q (q - 1) f)) ∧
      (∀ (X Y : C) (p : ℤ),
        (∀ g : (Map X Y).X p, comp X X Y (add_zero p) g (one X) = g) ∧
        ∀ f : (Map X Y).X p, comp X Y Y (zero_add p) (one Y) f = f) ∧
      ∀ (W X Y Z : C) (p q r a b n : ℤ) (hrq : r + q = a) (hqp : q + p = b)
        (ha : a + p = n) (hb : r + b = n)
        (f : (Map W X).X p) (g : (Map X Y).X q) (h : (Map Y Z).X r),
        comp W X Z ha (comp X Y Z hrq h g) f = comp W Y Z hb h (comp W X Y hqp g f)
    let DG : Type (u + 1) := {S : Data // IsDG S}
    let Ob (C : DG) : Type u := C.1.1
    let Map (C : DG) (X Y : Ob C) : ChainComplex (ModuleCat.{u} k) ℤ := C.1.2.1 X Y
    let comp (C : DG) {X Y Z : Ob C} {p q n : ℤ} (h : p + q = n) (g : (Map C Y Z).X p)
        (f : (Map C X Y).X q) : (Map C X Z).X n := C.1.2.2.1 X Y Z h g f
    let one (C : DG) (X : Ob C) : (Map C X X).X 0 := C.1.2.2.2 X
    let Fun (C D : DG) : Type u :=
      {F : Σ F₀ : Ob C → Ob D, ∀ X Y : Ob C, Map C X Y ⟶ Map D (F₀ X) (F₀ Y) //
        (∀ X : Ob C, (F.2 X X).f 0 (one C X) = one D (F.1 X)) ∧
        ∀ (X Y Z : Ob C) (p q n : ℤ) (h : q + p = n) (f : (Map C X Y).X p) (g : (Map C Y Z).X q),
          (F.2 X Z).f n (comp C h g f) = comp D h ((F.2 Y Z).f q g) ((F.2 X Y).f p f)}
    letI : Category.{u} DG :=
      { Hom := Fun
        id := fun _ => ⟨⟨fun X => X, fun _ _ => 𝟙 _⟩, fun _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
        comp := fun F G => ⟨⟨fun X => G.1.1 (F.1.1 X), fun X Y => F.1.2 X Y ≫ G.1.2 _ _⟩,
          fun X => (congrArg _ (F.2.1 X)).trans (G.2.1 _),
          fun X Y Z p q n h f g =>
            (congrArg _ (F.2.2 X Y Z p q n h f g)).trans (G.2.2 _ _ _ p q n h _ _)⟩
        id_comp := fun _ => Subtype.ext (Sigma.ext rfl (heq_of_eq (by ext; rfl)))
        comp_id := fun _ => Subtype.ext (Sigma.ext rfl (heq_of_eq (by ext; rfl)))
        assoc := fun _ _ _ => rfl }
    let Hty {C : DG} {X Y : Ob C} (f g : (Map C X Y).X 0) : Prop :=
      ∃ z : (Map C X Y).X 1, (Map C X Y).d 1 0 z = f - g
    let IsInv {C : DG} {X Y : Ob C} (f : (Map C X Y).X 0) : Prop :=
      (Map C X Y).d 0 (-1) f = 0 ∧ ∃ g : (Map C Y X).X 0, (Map C Y X).d 0 (-1) g = 0 ∧
        Hty (comp C (add_zero 0) g f) (one C X) ∧ Hty (comp C (add_zero 0) f g) (one C Y)
    let IsW {C D : DG} (F : C ⟶ D) : Prop :=
      (∀ (X Y : Ob C) (f g : (Map C X Y).X 0),
        (Map C X Y).d 0 (-1) f = 0 → (Map C X Y).d 0 (-1) g = 0 →
          Hty ((F.1.2 X Y).f 0 f) ((F.1.2 X Y).f 0 g) → Hty f g) ∧
      (∀ (X Y : Ob C) (h : (Map D (F.1.1 X) (F.1.1 Y)).X 0),
        (Map D (F.1.1 X) (F.1.1 Y)).d 0 (-1) h = 0 →
          ∃ f : (Map C X Y).X 0, (Map C X Y).d 0 (-1) f = 0 ∧ Hty ((F.1.2 X Y).f 0 f) h) ∧
      (∀ Y : Ob D, ∃ (X : Ob C) (f : (Map D (F.1.1 X) Y).X 0), IsInv f) ∧
      ∀ X Y : Ob C, QuasiIso (F.1.2 X Y)
    let IsF {C D : DG} (F : C ⟶ D) : Prop :=
      (∀ (X : Ob C) (Y : Ob D) (b : (Map D (F.1.1 X) Y).X 0), IsInv b →
        ∃ (Y' : Ob C) (a : (Map C X Y').X 0) (b' : (Map D (F.1.1 X) (F.1.1 Y')).X 0),
          IsInv a ∧ Hty ((F.1.2 X Y').f 0 a) b' ∧
            (⟨F.1.1 Y', b'⟩ : Σ Z : Ob D, (Map D (F.1.1 X) Z).X 0) = ⟨Y, b⟩) ∧
      ∀ (X Y : Ob C) (n : ℤ), Function.Surjective ((F.1.2 X Y).f n)
    open scoped Simplicial in
    ∃ (N : DG ⥤ SSet.{u})
      (e : ∀ (C : DG) (n : ℕ), (N.obj C) _⦋n⦌ ≃ {x : Fam (Map C) n // Eqn (Map C) (comp C) x}),
      (∀ (C : DG) (m n : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : (N.obj C) _⦋n⦌),
        (e C m ((N.obj C).map α.op s)).1 = op (Map C) (one C) α.toOrderHom (e C n s).1) ∧
      (∀ (C D : DG) (F : C ⟶ D) (n : ℕ) (s : (N.obj C) _⦋n⦌),
        (e D n ((N.map F).app _ s)).1 =
          ⟨fun i => F.1.1 ((e C n s).1.1 i),
            fun I _ _ m h => (F.1.2 _ _).f m ((e C n s).1.2 I h)⟩) ∧
      N.IsRightAdjoint ∧
      letI := HigherToposTheory.joyalModelCategory.{u}
      (∀ ⦃C D : DG⦄ (F : C ⟶ D), IsF F → Fibration (N.map F)) ∧
      ∀ ⦃C D : DG⦄ (F : C ⟶ D), IsF F → IsW F → Fibration (N.map F) ∧ WeakEquivalence (N.map F)

end HASpec
