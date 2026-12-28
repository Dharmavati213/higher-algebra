module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

open CategoryTheory MonoidalCategory

universe u v w

/-- Higher Algebra, Example 2.1.1.5. A symmetric monoidal category `C` is regarded as a colored
operad. The operations from a finite family `X` to `Y` are the maps from the tensor product of the
`X i` to `Y`. The symmetric monoidal structure can be recovered from the colored operad.

`IsColoredOperad` is the definition of 2.1.1.1 and `IsMorphism` is the notion of morphism used in
2.1.1.4. A symmetric monoidal category is Mathlib's.

A finite set has no order. `order l` says that the list `l` is an order of its index set, and `T X l`
is the tensor product along `l`, bracketed to the right and with a unit at the end. `IsOperadOf`
describes the colored operad of `C`. For every order `l` of `I`, `κ l` identifies the maps
`T X l ⟶ Y` with the operations. Two orders that differ by an exchange of neighbours are related by
the symmetry, which is `swap`. So an operation is a map out of the unordered tensor product. The
unit of `X` is the unitor `X ⊗ 𝟙 ⟶ X`. For a composition, orders `o j` of the fibers and an order `l`
of `J` give an order of `I`, and `join` is the tensor product of the maps `φ j` after the brackets
are moved. The hypothesis `h` in this clause always holds. These clauses determine units and
composition.

There are three claims.
* Every symmetric monoidal category has such a colored operad.
* The underlying category of the colored operad is `C`. The tensor product of a pair corepresents
  the functor `Z ↦ Mul({X, Y}, Z)`, and this characterizes it up to a unique isomorphism. The
  corepresenting operation is written out. The same holds for the unit, with the operations that
  have no input, and for all finite families.
* The structure is recovered. Let `F` be a functor between symmetric monoidal categories. Morphisms
  of colored operads that are `F` on colors and on unary operations are the same as lax symmetric
  monoidal structures `ε`, `μ` on `F`. The bijection is given by a formula, in which `lax` is the
  map from the tensor product of the `F (X i)` to `F` of the tensor product. If `F` is an
  equivalence, the morphism is bijective on operations if and only if `ε` and `μ` are isomorphisms.

The main case of the last claim is the identity functor, for two symmetric monoidal structures on
one category. If their colored operads are isomorphic by an isomorphism that is the identity on
objects and maps, then there is exactly one symmetric monoidal isomorphism between the structures
that has the identity as underlying functor and induces the given isomorphism. It respects the
associativity, unit and symmetry isomorphisms, so these are determined by the colored operad. This
is our reading of the recovery up to canonical isomorphism, and of the last sentence, by which
symmetric monoidal categories are special colored operads. The source does not say which colored
operads arise. -/
@[expose] public def HASpec.symmetricMonoidalColoredOperad : Prop :=
  -- The definition, with fibers given up to bijection.
  let IsColoredOperad (O : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z) :
      Prop :=
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (one Y) = φ) ∧
    (∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (Equiv.sigmaPUnit I) (fun _ _ ↦ rfl) (fun i ↦ one (X i)) φ = φ) ∧
    ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] {G : J → Type w} {F H : K → Type w}
      [∀ j, Finite (G j)] [∀ k, Finite (F k)] [∀ k, Finite (H k)]
      (g : (Σ j, G j) ≃ I) (f : (Σ k, F k) ≃ J) (h : (Σ k, H k) ≃ I)
      (r : ∀ k, (Σ a : F k, G (f ⟨k, a⟩)) ≃ H k)
      (hr : ∀ k a x, g ⟨f ⟨k, a⟩, x⟩ = h ⟨k, r k ⟨a, x⟩⟩)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul (G j) (fun x ↦ W (g ⟨j, x⟩)) (X j))
      (ψ : ∀ k, Mul (F k) (fun a ↦ X (f ⟨k, a⟩)) (Y k)) (χ : Mul K Y Z),
      comp h (fun _ _ ↦ rfl) (fun k ↦
        comp (r k) (fun a x ↦ congrArg W (hr k a x)) (fun a ↦ φ (f ⟨k, a⟩)) (ψ k)) χ =
      comp g (fun _ _ ↦ rfl) φ (comp f (fun _ _ ↦ rfl) ψ χ)
  -- `F` and `Φ` form a morphism of colored operads.
  let IsMorphism (O O' : Type u) (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v)
      (Mul' : ∀ (I : Type w) [Finite I], (I → O') → O' → Type v)
      (one : ∀ X : O, Mul PUnit (fun _ ↦ X) X) (one' : ∀ X : O', Mul' PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (comp' : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → O'} {W : ∀ j, F j → O'} {Y : J → O'} {Z : O'},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul' (F j) (W j) (Y j)) → Mul' J Y Z → Mul' I X Z)
      (F : O → O') (Φ : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O},
        Mul I X Y → Mul' I (fun i ↦ F (X i)) (F Y)) : Prop :=
    (∀ X, Φ (one X) = one' (F X)) ∧
    ∀ {I J : Type w} [Finite I] [Finite J] {G : J → Type w} [∀ j, Finite (G j)]
      (e : (Σ j, G j) ≃ I) {X : I → O} {W : ∀ j, G j → O} {Y : J → O} {Z : O}
      (h : ∀ j a, W j a = X (e ⟨j, a⟩)) (φ : ∀ j, Mul (G j) (W j) (Y j)) (ψ : Mul J Y Z),
      Φ (comp e h φ ψ) = comp' e (fun j a ↦ congrArg F (h j a)) (fun j ↦ Φ (φ j)) (Φ ψ)
  -- The list `l` is an order of the set `I`.
  let order {I : Type w} (l : List I) : Prop := l.Nodup ∧ ∀ i, i ∈ l
  -- The tensor product along a list, and the exchange of two neighbours `x` and `y`.
  let T {C : Type u} [Category.{v} C] [MonoidalCategory C] {I : Type w} (X : I → C) (l : List I) :
      C := l.foldr (fun i t ↦ X i ⊗ t) (𝟙_ C)
  let swap {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {I : Type w}
      (X : I → C) (p : List I) (x y : I) (r : List I) :
      T X (p ++ x :: y :: r) ⟶ T X (p ++ y :: x :: r) :=
    List.rec ((α_ _ _ _).inv ≫ (β_ (X x) (X y)).hom ▷ T X r ≫ (α_ _ _ _).hom)
      (fun i _ f ↦ X i ◁ f) p
  -- The tensor product of the maps `φ j` for `j` in `l`, after the brackets are moved.
  let split {C : Type u} [Category.{v} C] [MonoidalCategory C] {A I : Type w} (g : A → I)
      (X : I → C) (l : List A) (r : List I) :
      T X (l.map g ++ r) ⟶ T (fun a ↦ X (g a)) l ⊗ T X r :=
    List.rec (λ_ _).inv (fun a _ f ↦ X (g a) ◁ f ≫ (α_ _ _ _).inv) l
  let join {C : Type u} [Category.{v} C] [MonoidalCategory C] {I J : Type w} {F : J → Type w}
      (g : ∀ j, F j → I) (X : I → C) (Y : J → C) (o : ∀ j, List (F j))
      (φ : ∀ j, T (fun a ↦ X (g j a)) (o j) ⟶ Y j) (l : List J) :
      T X (l.flatMap fun j ↦ (o j).map (g j)) ⟶ T Y l :=
    List.rec (𝟙 _) (fun j _ f ↦ split (g j) X (o j) _ ≫ (φ j ⊗ₘ f)) l
  -- The colored operad of the symmetric monoidal category `C`.
  let IsOperadOf (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
      (Mul : ∀ (I : Type w) [Finite I], (I → C) → C → Type v)
      (one : ∀ X : C, Mul PUnit (fun _ ↦ X) X)
      (comp : ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
        (e : (Σ j, F j) ≃ I) {X : I → C} {W : ∀ j, F j → C} {Y : J → C} {Z : C},
        (∀ j a, W j a = X (e ⟨j, a⟩)) → (∀ j, Mul (F j) (W j) (Y j)) → Mul J Y Z → Mul I X Z)
      (κ : ∀ {I : Type w} [Finite I] (l : List I), order l → ∀ (X : I → C) (Y : C),
        (T X l ⟶ Y) ≃ Mul I X Y) : Prop :=
    IsColoredOperad C Mul one comp ∧
    (∀ {I : Type w} [Finite I] (X : I → C) (Y : C) (p : List I) (x y : I) (r : List I) (h) (h')
      (f : T X (p ++ y :: x :: r) ⟶ Y),
      κ (p ++ x :: y :: r) h X Y (swap X p x y r ≫ f) = κ (p ++ y :: x :: r) h' X Y f) ∧
    (∀ (X : C) (h), one X = κ [PUnit.unit] h (fun _ ↦ X) X (ρ_ X).hom) ∧
    ∀ {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
      (e : (Σ j, F j) ≃ I) (X : I → C) (Y : J → C) (Z : C) (o : ∀ j, List (F j))
      (ho : ∀ j, order (o j)) (l : List J) (hl : order l)
      (h : order (l.flatMap fun j ↦ (o j).map fun a ↦ e ⟨j, a⟩))
      (φ : ∀ j, T (fun a ↦ X (e ⟨j, a⟩)) (o j) ⟶ Y j) (ψ : T Y l ⟶ Z),
      comp e (fun _ _ ↦ rfl) (fun j ↦ κ (o j) (ho j) (fun a ↦ X (e ⟨j, a⟩)) (Y j) (φ j))
        (κ l hl Y Z ψ) = κ _ h X Z (join (fun j a ↦ e ⟨j, a⟩) X Y o φ l ≫ ψ)
  have h₁ : order [PUnit.unit.{w + 1}] := ⟨List.nodup_singleton _, fun _ ↦ List.mem_singleton.2 rfl⟩
  -- Every symmetric monoidal category has such a colored operad.
  (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C],
    ∃ Mul one comp κ, IsOperadOf C Mul one comp κ) ∧
  -- The underlying category is `C`, and tensor products corepresent the operations.
  (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (Mul) (one) (comp)
    (κ), IsOperadOf C Mul one comp κ →
    let unary {X Y : C} (f : X ⟶ Y) : Mul PUnit (fun _ ↦ X) Y :=
      κ [PUnit.unit] h₁ (fun _ ↦ X) Y ((ρ_ X).hom ≫ f)
    let post {I : Type w} [Finite I] {X : I → C} {Y Z : C} (φ : Mul I X Y) (f : Y ⟶ Z) :
        Mul I X Z :=
      comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) (fun _ _ ↦ rfl) (fun _ ↦ φ) (unary f)
    -- The operation `u` corepresents `Z ↦ Mul I X Z`.
    let IsUniversal {I : Type w} [Finite I] {X : I → C} {P : C} (u : Mul I X P) : Prop :=
      ∀ Z : C, Function.Bijective fun f : P ⟶ Z ↦ post u f
    let Characterizes {I : Type w} [Finite I] {X : I → C} {P : C} (u : Mul I X P) : Prop :=
      IsUniversal u ∧ ∀ (Q : C) (u' : Mul I X Q), IsUniversal u' → ∃! g : P ≅ Q, post u g.hom = u'
    ((∀ X Y : C, Function.Bijective (unary : (X ⟶ Y) → _)) ∧ (∀ X : C, unary (𝟙 X) = one X) ∧
      ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        comp (Equiv.sigmaPUnit PUnit) (fun _ _ ↦ rfl) (fun _ ↦ unary f) (unary g) =
          unary (f ≫ g)) ∧
    (∀ (I : Type w) [Finite I] (a b : I) (h : order [a, b]) (X : I → C),
      Characterizes (κ [a, b] h X (X a ⊗ X b) (X a ◁ (ρ_ (X b)).hom))) ∧
    (∀ (I : Type w) [Finite I] (h : order ([] : List I)) (X : I → C),
      Characterizes (κ [] h X (𝟙_ C) (𝟙 _))) ∧
    ∀ (I : Type w) [Finite I] (l : List I) (h : order l) (X : I → C),
      Characterizes (κ l h X (T X l) (𝟙 _))) ∧
  -- Morphisms of the colored operads are lax symmetric monoidal functors.
  ∀ (C D : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (Mul) (one) (comp) (κ) (Mul')
    (one') (comp') (κ'), IsOperadOf C Mul one comp κ → IsOperadOf D Mul' one' comp' κ' →
    ∀ F : C ⥤ D,
    let lax (L : F.LaxBraided) {I : Type w} (X : I → C) (l : List I) :
        T (fun i ↦ F.obj (X i)) l ⟶ F.obj (T X l) :=
      List.rec L.ε (fun i l f ↦ F.obj (X i) ◁ f ≫ L.μ (X i) (T X l)) l
    -- The morphism `Φ` is induced by the monoidal structure `L`.
    let Induced (L : F.LaxBraided) (Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
        Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)) : Prop :=
      ∀ {I : Type w} [Finite I] (l : List I) (h : order l) (X : I → C) (Y : C) (f : T X l ⟶ Y),
        Φ (κ l h X Y f) = κ' l h (fun i ↦ F.obj (X i)) (F.obj Y) (lax L X l ≫ F.map f)
    let IsOver (Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
        Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)) : Prop :=
      IsMorphism C D Mul Mul' one one' comp comp' F.obj Φ ∧
      ∀ {X Y : C} (f : X ⟶ Y), Φ (κ [PUnit.unit] h₁ (fun _ ↦ X) Y ((ρ_ X).hom ≫ f)) =
        κ' [PUnit.unit] h₁ (fun _ ↦ F.obj X) (F.obj Y) ((ρ_ (F.obj X)).hom ≫ F.map f)
    (∀ L : F.LaxBraided, ∃! Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
        Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y), IsOver Φ ∧ Induced L Φ) ∧
    (∀ Φ, IsOver Φ → ∃! L : F.LaxBraided, Induced L Φ) ∧
    ∀ (L : F.LaxBraided) (Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
        Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)), Induced L Φ → F.IsEquivalence →
      ((∀ (I : Type w) [Finite I] (X : I → C) (Y : C), Function.Bijective
        (Φ : Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y))) ↔
      IsIso L.ε ∧ ∀ X Y : C, IsIso (L.μ X Y))
