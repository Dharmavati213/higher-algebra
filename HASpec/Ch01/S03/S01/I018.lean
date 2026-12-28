module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Category.Cat

@[expose] public section

open CategoryTheory

universe w v u

namespace HASpec

/-- Higher Algebra, Definition 1.3.1.18. Differential graded functors and the category of
differential graded categories over `k`. The source takes a field `k` here, but a commutative ring
in the neighbouring items, such as Proposition 1.3.1.19. Here `k` is a commutative ring, which
includes the case of a field.

`DG` is the type of differential graded categories over `k`, written as in Definition 1.3.1.1. For
`C` in `DG` the objects are `Ob C`, the mapping complexes are `Map C X Y`, and `comp C h g f` is the
composite of `g` and `f`, with a proof `h` that the degrees add up. The identities are `one C X`.

`Fun C D` is the type of differential graded functors in the printed form. The data are a function
`F.1` on objects and chain maps `F.2 X Y` of `k`-modules. The conditions say that identities go to
identities and that composites go to composites, for `f` of degree `p` and `g` of degree `q`.

There are two claims.
* There is a category with objects `DG` whose morphisms are the differential graded functors. The
  bijection `e` identifies the morphisms. The identity of `C` is the identity on objects and on
  mapping complexes. Composites are taken on objects and on mapping complexes. This is the printed
  category of differential graded categories over `k`.
* The passage to homotopy categories in Remark 1.3.1.5 is a functor `h` from this category to the
  category of categories. This claim is an addition to the source, as a check of the definition.
  The bijection `ob C` identifies the objects. The morphisms of `h.obj C` are the classes `cls f` of
  the elements `f` of degree `0` with `d f = 0`. Two of them are equal exactly when `d z = f - g` for
  some `z` of degree `1`. Identities and composites are those of `C`. A differential graded functor
  `F` sends the class of `f` to the class of `F f`. The last clause is an equality of triples of two
  objects and a morphism, because the objects agree only up to equality.

The objects of all categories lie in one universe, and the modules in another. Mathlib writes the
composite of `g` and `f` as `f ≫ g`. -/
def dgFunctor : Prop :=
  ∀ (k : Type u) [CommRing k],
    let Data : Type (max (w + 1) (v + 1) u) :=
      Σ (C : Type w) (Map : C → C → ChainComplex (ModuleCat.{v} k) ℤ),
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
    let DG : Type (max (w + 1) (v + 1) u) := {S : Data // IsDG S}
    let Ob (C : DG) : Type w := C.1.1
    let Map (C : DG) (X Y : Ob C) : ChainComplex (ModuleCat.{v} k) ℤ := C.1.2.1 X Y
    let comp (C : DG) {X Y Z : Ob C} {p q n : ℤ} (h : p + q = n) (g : (Map C Y Z).X p)
        (f : (Map C X Y).X q) : (Map C X Z).X n := C.1.2.2.1 X Y Z h g f
    let one (C : DG) (X : Ob C) : (Map C X X).X 0 := C.1.2.2.2 X
    let Fun (C D : DG) : Type (max w v) :=
      {F : Σ F₀ : Ob C → Ob D, ∀ X Y : Ob C, Map C X Y ⟶ Map D (F₀ X) (F₀ Y) //
        (∀ X : Ob C, (F.2 X X).f 0 (one C X) = one D (F.1 X)) ∧
        ∀ (X Y Z : Ob C) (p q n : ℤ) (h : q + p = n) (f : (Map C X Y).X p) (g : (Map C Y Z).X q),
          (F.2 X Z).f n (comp C h g f) = comp D h ((F.2 Y Z).f q g) ((F.2 X Y).f p f)}
    ∃ (_ : Category.{max w v} DG) (e : ∀ {C D : DG}, (C ⟶ D) ≃ Fun C D),
      (∀ C : DG, (e (𝟙 C)).1 = ⟨fun X => X, fun _ _ => 𝟙 _⟩) ∧
      (∀ (B C D : DG) (F : B ⟶ C) (G : C ⟶ D),
        (e (F ≫ G)).1 = ⟨fun X => (e G).1.1 ((e F).1.1 X),
          fun X Y => (e F).1.2 X Y ≫ (e G).1.2 ((e F).1.1 X) ((e F).1.1 Y)⟩) ∧
      ∃ (h : DG ⥤ Cat.{v, w}) (ob : ∀ C : DG, Ob C ≃ h.obj C)
        (cls : ∀ {C : DG} {X Y : Ob C},
          {f : (Map C X Y).X 0 // (Map C X Y).d 0 (-1) f = 0} → (ob C X ⟶ ob C Y)),
        (∀ (C : DG) (X Y : Ob C), Function.Surjective (cls (X := X) (Y := Y))) ∧
        (∀ (C : DG) (X Y : Ob C) (f g : {f : (Map C X Y).X 0 // (Map C X Y).d 0 (-1) f = 0}),
          cls f = cls g ↔ ∃ z : (Map C X Y).X 1, (Map C X Y).d 1 0 z = f.1 - g.1) ∧
        (∀ (C : DG) (X : Ob C) (f : {f : (Map C X X).X 0 // (Map C X X).d 0 (-1) f = 0}),
          f.1 = one C X → cls f = 𝟙 (ob C X)) ∧
        (∀ (C : DG) (X Y Z : Ob C)
          (f : {f : (Map C X Y).X 0 // (Map C X Y).d 0 (-1) f = 0})
          (g : {f : (Map C Y Z).X 0 // (Map C Y Z).d 0 (-1) f = 0})
          (c : {f : (Map C X Z).X 0 // (Map C X Z).d 0 (-1) f = 0}),
          c.1 = comp C (add_zero 0) g.1 f.1 → cls c = cls f ≫ cls g) ∧
        ∀ (C D : DG) (F : C ⟶ D) (X Y : Ob C)
          (f : {f : (Map C X Y).X 0 // (Map C X Y).d 0 (-1) f = 0})
          (f' : {f : (Map D ((e F).1.1 X) ((e F).1.1 Y)).X 0 //
            (Map D ((e F).1.1 X) ((e F).1.1 Y)).d 0 (-1) f = 0}),
          f'.1 = ((e F).1.2 X Y).f 0 f.1 →
            (⟨_, _, (h.map F).toFunctor.map (cls f)⟩ : Σ A B : h.obj D, A ⟶ B) =
              ⟨ob D ((e F).1.1 X), ob D ((e F).1.1 Y), cls f'⟩

end HASpec
