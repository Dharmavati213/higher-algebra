module

public import HigherAlgebra.ColoredOperad.LaxBraided

/-!
# The lax symmetric monoidal structure of a morphism of colored operads

Let `E` and `E'` be the colored operads of symmetric monoidal categories `C` and `D`, and let `Φ` be
a morphism from `E` to `E'` that is a functor `F` on colors and on operations with one input. The
main result is that `Φ` is induced by exactly one lax symmetric monoidal structure on `F`
(`IsHomOver.existsUnique_isInducedBy`).

The image of the universal operation with inputs `X i` gives a map `comparison` from the tensor
product of the `F.obj (X i)` to `F.obj` of the tensor product. For no input it is the unit, and for
two inputs it is, up to unitors, the multiplication. The maps `comparison` are compatible with
composition and with the order of the inputs. The axioms are these compatibilities for types with at
most three elements. An induction on the number of inputs shows that the structure induces `Φ`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe w v₁ v₂ v₁' v₂' u₁ u₂

namespace HigherAlgebra

open ListTensor

namespace ColoredOperad

namespace IsOfSymmetricMonoidal

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  {Mul : ∀ (I : Type w) [Finite I], (I → C) → C → Type v₁'}
  {Mul' : ∀ (I : Type w) [Finite I], (I → D) → D → Type v₂'}
  {E : ColoredOperad C Mul} {E' : ColoredOperad D Mul'}
  {κ : ∀ {I : Type w} [Finite I] (l : List I), IsOrder l → ∀ (X : I → C) (Y : C),
    (listTensor X l ⟶ Y) ≃ Mul I X Y}
  {κ' : ∀ {I : Type w} [Finite I] (l : List I), IsOrder l → ∀ (X : I → D) (Y : D),
    (listTensor X l ⟶ Y) ≃ Mul' I X Y}
  {F : C ⥤ D}

/-! ### Coherence computations -/

section Coherence

omit [SymmetricCategory C] [SymmetricCategory D]

private lemma append_clean {P₀ P₁ Z : D} {Q₀ Q₁ W Y₀ Y₁ : C} {S : Z ⟶ P₀ ⊗ P₁} {r₀ : P₀ ⟶ P₀}
    {r₁ : P₁ ⟶ P₁} {a : P₀ ⟶ F.obj Y₀} {b : P₁ ⟶ F.obj Y₁}
    {m : F.obj Y₀ ⊗ F.obj Y₁ ⟶ F.obj (Y₀ ⊗ Y₁)} {t : Z ⟶ F.obj W} {s : W ⟶ Q₀ ⊗ Q₁}
    {q₀ : Q₀ ⟶ Q₀} {q₁ : Q₁ ⟶ Q₁} {φ₀ : Q₀ ⟶ Y₀} {φ₁ : Q₁ ⟶ Y₁} (hr₀ : r₀ = 𝟙 _) (hr₁ : r₁ = 𝟙 _)
    (hq₀ : q₀ = 𝟙 _) (hq₁ : q₁ = 𝟙 _)
    (h : S ≫ (r₀ ≫ a ⊗ₘ r₁ ≫ b) ≫ m = t ≫ F.map (s ≫ (q₀ ≫ φ₀ ⊗ₘ q₁ ≫ φ₁))) :
    S ≫ (a ⊗ₘ b) ≫ m = t ≫ F.map (s ≫ (φ₀ ⊗ₘ φ₁)) := by
  subst hr₀ hr₁ hq₀ hq₁
  simpa only [Category.id_comp] using h

private lemma split_singleton {I : Type w} (X : I → C) (a : I) (l : List I) {Z : C}
    (g : listTensor X l ⟶ Z) : split X [a] l ≫ ((ρ_ (X a)).hom ⊗ₘ g) = X a ◁ g := by
  change (X a ◁ (λ_ (listTensor X l)).inv ≫ (α_ (X a) (𝟙_ C) (listTensor X l)).inv) ≫ _ = _
  rw [tensorHom_def, Category.assoc, triangle_assoc_comp_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

private lemma cons_aux {P : C} {Q R W : C} {Z T : D} {S : Z ⟶ (F.obj P ⊗ 𝟙_ D) ⊗ T}
    {r : F.obj P ⊗ 𝟙_ D ⟶ F.obj P ⊗ 𝟙_ D} {c : T ⟶ F.obj R} {m : F.obj P ⊗ F.obj R ⟶ F.obj (P ⊗ R)}
    {t : Z ⟶ F.obj W} {s : W ⟶ (P ⊗ 𝟙_ C) ⊗ Q} {r' : P ⊗ 𝟙_ C ⟶ P ⊗ 𝟙_ C} {q : Q ⟶ R}
    {S' : Z ⟶ F.obj P ⊗ F.obj R} {s' : W ⟶ P ⊗ R}
    (hS : S ≫ ((ρ_ (F.obj P)).hom ⊗ₘ c) = S') (hs : s ≫ ((ρ_ P).hom ⊗ₘ q) = s') (hr : r = 𝟙 _)
    (hr' : r' = 𝟙 _) (h : S ≫ (r ≫ (ρ_ (F.obj P)).hom ⊗ₘ c) ≫ m =
      t ≫ F.map (s ≫ (r' ≫ (ρ_ P).hom ⊗ₘ q))) : t ≫ F.map s' = S' ≫ m := by
  subst hS hs hr hr'
  simpa only [Category.id_comp, Category.assoc] using h.symm

private lemma cons_clean {P R : C} {T : D} {t : F.obj P ⊗ T ⟶ F.obj (P ⊗ R)}
    {q : R ⟶ R} {c : T ⟶ T} {θ : T ⟶ F.obj R} {m : F.obj P ⊗ F.obj R ⟶ F.obj (P ⊗ R)}
    (hq : q = 𝟙 _) (hc : c = 𝟙 _) (h : t ≫ F.map (P ◁ q) = F.obj P ◁ (c ≫ θ) ≫ m) :
    t = F.obj P ◁ θ ≫ m := by
  subst hq hc
  simpa using h

private lemma split_pair_singleton (P Q R : C) :
    (P ◁ (Q ◁ (λ_ (R ⊗ 𝟙_ C)).inv ≫ (α_ Q (𝟙_ C) (R ⊗ 𝟙_ C)).inv) ≫
      (α_ P (Q ⊗ 𝟙_ C) (R ⊗ 𝟙_ C)).inv) ≫ (P ◁ (ρ_ Q).hom ⊗ₘ (ρ_ R).hom) =
      P ◁ Q ◁ (ρ_ R).hom ≫ (α_ P Q R).inv := by
  monoidal

private lemma exchange_rightUnitor [SymmetricCategory C] (P Q : C) :
    exchange P Q (𝟙_ C) ≫ Q ◁ (ρ_ P).hom = P ◁ (ρ_ Q).hom ≫ (β_ P Q).hom := by
  have e1 : (α_ Q P (𝟙_ C)).hom ≫ Q ◁ (ρ_ P).hom = (ρ_ (Q ⊗ P)).hom := by monoidal
  have e2 : (α_ P Q (𝟙_ C)).inv ≫ (ρ_ (P ⊗ Q)).hom = P ◁ (ρ_ Q).hom := by monoidal
  simp only [exchange, Category.assoc]
  rw [e1, rightUnitor_naturality, reassoc_of% e2]

private lemma nat_aux {P P' Q Q' : C} (A : F.obj P ⊗ 𝟙_ D ⟶ F.obj (P ⊗ 𝟙_ C))
    (B : F.obj Q ⊗ 𝟙_ D ⟶ F.obj (Q ⊗ 𝟙_ C)) (hA : A ≫ F.map (ρ_ P).hom = (ρ_ (F.obj P)).hom)
    (hB : B ≫ F.map (ρ_ Q).hom = (ρ_ (F.obj Q)).hom) {Z : D} {W : C}
    (S : Z ⟶ (F.obj P ⊗ 𝟙_ D) ⊗ (F.obj Q ⊗ 𝟙_ D)) (hS : IsIso S) (t : Z ⟶ F.obj W)
    (s : W ⟶ (P ⊗ 𝟙_ C) ⊗ (Q ⊗ 𝟙_ C)) (m : F.obj P ⊗ F.obj Q ⟶ F.obj (P ⊗ Q))
    (m' : F.obj P' ⊗ F.obj Q' ⟶ F.obj (P' ⊗ Q')) (f : P ⟶ P') (g : Q ⟶ Q')
    (k0 : S ≫ (A ≫ F.map ((ρ_ P).hom ≫ 𝟙 P) ⊗ₘ B ≫ F.map ((ρ_ Q).hom ≫ 𝟙 Q)) ≫ m =
      t ≫ F.map (s ≫ ((ρ_ P).hom ≫ 𝟙 P ⊗ₘ (ρ_ Q).hom ≫ 𝟙 Q)))
    (k1 : S ≫ (A ≫ F.map ((ρ_ P).hom ≫ f) ⊗ₘ B ≫ F.map ((ρ_ Q).hom ≫ g)) ≫ m' =
      t ≫ F.map (s ≫ ((ρ_ P).hom ≫ f ⊗ₘ (ρ_ Q).hom ≫ g))) :
    (F.map f ⊗ₘ F.map g) ≫ m' = m ≫ F.map (f ⊗ₘ g) := by
  rw [Category.comp_id, Category.comp_id, hA, hB] at k0
  rw [F.map_comp (ρ_ P).hom, F.map_comp (ρ_ Q).hom, reassoc_of% hA, reassoc_of% hB,
    ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, ← Category.assoc s, F.map_comp _
      (f ⊗ₘ g),
    ← reassoc_of% k0, Category.assoc, cancel_epi, cancel_epi] at k1
  exact k1

private lemma left_aux {P : C} (A : F.obj P ⊗ 𝟙_ D ⟶ F.obj (P ⊗ 𝟙_ C))
    (hA : A ≫ F.map (ρ_ P).hom = (ρ_ (F.obj P)).hom) (ε : 𝟙_ D ⟶ F.obj (𝟙_ C))
    (m : F.obj (𝟙_ C) ⊗ F.obj P ⟶ F.obj (𝟙_ C ⊗ P))
    (k : (λ_ (F.obj P ⊗ 𝟙_ D)).inv ≫ (ε ⊗ₘ (ρ_ (F.obj P)).hom) ≫ m =
      A ≫ F.map ((λ_ (P ⊗ 𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ρ_ P).hom))) :
    (λ_ (F.obj P)).hom = ε ▷ F.obj P ≫ m ≫ F.map (λ_ P).hom := by
  rw [id_tensorHom, ← leftUnitor_inv_naturality, F.map_comp, reassoc_of% hA,
    tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, cancel_epi] at k
  rw [← cancel_epi (λ_ (F.obj P)).inv, reassoc_of% k, ← F.map_comp, Iso.inv_hom_id, Iso.inv_hom_id,
    F.map_id]

private lemma assoc_aux {P Q R : C} (A : F.obj Q ⊗ F.obj R ⊗ 𝟙_ D ⟶ F.obj (Q ⊗ R ⊗ 𝟙_ C))
    (mQR : F.obj Q ⊗ F.obj R ⟶ F.obj (Q ⊗ R))
    (hA : A ≫ F.map (Q ◁ (ρ_ R).hom) = F.obj Q ◁ (ρ_ (F.obj R)).hom ≫ mQR)
    (m1 : F.obj P ⊗ F.obj (Q ⊗ R ⊗ 𝟙_ C) ⟶ F.obj (P ⊗ Q ⊗ R ⊗ 𝟙_ C))
    (m2 : F.obj P ⊗ F.obj (Q ⊗ R) ⟶ F.obj (P ⊗ Q ⊗ R))
    (hm : F.obj P ◁ F.map (Q ◁ (ρ_ R).hom) ≫ m2 = m1 ≫ F.map (P ◁ Q ◁ (ρ_ R).hom))
    (mPQ : F.obj P ⊗ F.obj Q ⟶ F.obj (P ⊗ Q))
    (m3 : F.obj (P ⊗ Q) ⊗ F.obj R ⟶ F.obj ((P ⊗ Q) ⊗ R))
    (S : F.obj P ⊗ F.obj Q ⊗ F.obj R ⊗ 𝟙_ D ⟶ (F.obj P ⊗ F.obj Q ⊗ 𝟙_ D) ⊗ F.obj R ⊗ 𝟙_ D)
    (s : P ⊗ Q ⊗ R ⊗ 𝟙_ C ⟶ (P ⊗ Q ⊗ 𝟙_ C) ⊗ R ⊗ 𝟙_ C)
    (c2 : S ≫ (F.obj P ◁ (ρ_ (F.obj Q)).hom ⊗ₘ (ρ_ (F.obj R)).hom) =
      F.obj P ◁ F.obj Q ◁ (ρ_ (F.obj R)).hom ≫ (α_ _ _ _).inv)
    (c1 : s ≫ (P ◁ (ρ_ Q).hom ⊗ₘ (ρ_ R).hom) = P ◁ Q ◁ (ρ_ R).hom ≫ (α_ P Q R).inv)
    (k : S ≫ (F.obj P ◁ (ρ_ (F.obj Q)).hom ≫ mPQ ⊗ₘ (ρ_ (F.obj R)).hom) ≫ m3 =
      (F.obj P ◁ A ≫ m1) ≫ F.map (s ≫ (P ◁ (ρ_ Q).hom ⊗ₘ (ρ_ R).hom))) :
    mPQ ▷ F.obj R ≫ m3 ≫ F.map (α_ P Q R).hom =
      (α_ (F.obj P) (F.obj Q) (F.obj R)).hom ≫ F.obj P ◁ mQR ≫ m2 := by
  have c3 : (F.obj P ◁ (ρ_ (F.obj Q)).hom ≫ mPQ ⊗ₘ (ρ_ (F.obj R)).hom) =
      (F.obj P ◁ (ρ_ (F.obj Q)).hom ⊗ₘ (ρ_ (F.obj R)).hom) ≫ mPQ ▷ F.obj R := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [c1, F.map_comp, Category.assoc, ← reassoc_of% hm, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hA, MonoidalCategory.whiskerLeft_comp_assoc, c3, Category.assoc, reassoc_of% c2,
      cancel_epi] at k
  rw [← cancel_epi (α_ (F.obj P) (F.obj Q) (F.obj R)).inv, reassoc_of% k, Iso.inv_hom_id_assoc,
    ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

private lemma braid_aux [SymmetricCategory C] [SymmetricCategory D] {P Q : C}
    (A : F.obj P ⊗ F.obj Q ⊗ 𝟙_ D ⟶ F.obj (P ⊗ Q ⊗ 𝟙_ C))
    (B : F.obj Q ⊗ F.obj P ⊗ 𝟙_ D ⟶ F.obj (Q ⊗ P ⊗ 𝟙_ C))
    (m : F.obj P ⊗ F.obj Q ⟶ F.obj (P ⊗ Q)) (m' : F.obj Q ⊗ F.obj P ⟶ F.obj (Q ⊗ P))
    (hA : A ≫ F.map (P ◁ (ρ_ Q).hom) = F.obj P ◁ (ρ_ (F.obj Q)).hom ≫ m)
    (hB : B ≫ F.map (Q ◁ (ρ_ P).hom) = F.obj Q ◁ (ρ_ (F.obj P)).hom ≫ m')
    (k : exchange (F.obj P) (F.obj Q) (𝟙_ D) ≫ B = A ≫ F.map (exchange P Q (𝟙_ C))) :
    m ≫ F.map (β_ P Q).hom = (β_ (F.obj P) (F.obj Q)).hom ≫ m' := by
  have k2 := congrArg (· ≫ F.map (Q ◁ (ρ_ P).hom)) k
  simp only [Category.assoc] at k2
  rw [hB, ← F.map_comp, exchange_rightUnitor, F.map_comp, reassoc_of% hA, reassoc_of%
    (exchange_rightUnitor (F.obj P) (F.obj Q)),
    cancel_epi] at k2
  exact k2.symm

end Coherence

/-! ### The structure maps of a morphism -/

section Comparison

variable {Φ : ∀ {I : Type w} [Finite I] {X : I → C} {Y : C},
  Mul I X Y → Mul' I (fun i ↦ F.obj (X i)) (F.obj Y)}

variable (κ κ' Φ) in
/-- The map from the tensor product of the `F.obj (X i)` to `F.obj` of the tensor product that
represents the image of the universal operation. -/
def comparison {I : Type w} [Finite I] (l : List I) (hl : IsOrder l) (X : I → C) :
    listTensor (fun i ↦ F.obj (X i)) l ⟶ F.obj (listTensor X l) :=
  (κ' l hl (fun i ↦ F.obj (X i)) (F.obj (listTensor X l))).symm
    (Φ (κ l hl X (listTensor X l) (𝟙 _)))

variable (κ κ' Φ) in
/-- The map `F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)` given by a morphism of colored operads. -/
def comparisonμ (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) :=
  F.obj X ◁ (ρ_ (F.obj Y)).inv ≫ comparison κ κ' Φ _ isOrder_pair.{w} (pair X Y) ≫
    F.map (X ◁ (ρ_ Y).hom)

variable (κ κ' Φ) in
/-- The map `𝟙_ D ⟶ F.obj (𝟙_ C)` given by a morphism of colored operads. -/
def comparisonε : 𝟙_ D ⟶ F.obj (𝟙_ C) :=
  comparison κ κ' Φ ([] : List PEmpty.{w + 1}) isOrder_nil PEmpty.elim

omit [SymmetricCategory C] [SymmetricCategory D] in
/-- The comparison maps for equal lists agree. -/
private theorem comparison_congr {I : Type w} [Finite I] {l l' : List I} (e : l = l')
    (hl : IsOrder l) (hl' : IsOrder l') (X : I → C) (h₁ h₂) :
    comparison κ κ' Φ l hl X = eqToHom h₁ ≫ comparison κ κ' Φ l' hl' X ≫ F.map (eqToHom h₂) := by
  subst e; simp

/-- If the morphism is induced by a lax symmetric monoidal structure, the comparison maps are those
of the structure. -/
theorem IsInducedBy.comparison_eq {L : F.LaxBraided} (h : IsInducedBy κ κ' L Φ) {I : Type w}
    [Finite I] {l : List I} (hl : IsOrder l) (X : I → C) :
    comparison κ κ' Φ l hl X = laxMap L.toLaxMonoidal X l :=
  (Equiv.symm_apply_eq _).2 ((h.apply l hl X _ (𝟙 _)).trans (by rw [F.map_id, Category.comp_id]))

namespace IsHomOver

variable (h : IsHomOver E E' κ κ' F Φ) (H : IsOfSymmetricMonoidal E κ)
  (H' : IsOfSymmetricMonoidal E' κ')
include h H H'

/-- A morphism is determined by the comparison maps. -/
theorem apply_eq {I : Type w} [Finite I] {l : List I} (hl : IsOrder l) (X : I → C) {Y : C}
    (f : listTensor X l ⟶ Y) :
    Φ (κ l hl X Y f) = κ' l hl _ _ (comparison κ κ' Φ l hl X ≫ F.map f) := by
  have e1 := H.post_apply hl X (𝟙 _) f
  rw [Category.id_comp] at e1
  refine (congrArg Φ e1.symm).trans ((h.isHom.comp _ _ _ _).trans ?_)
  refine Eq.trans ?_ (H'.post_apply hl (fun i ↦ F.obj (X i)) _ (F.map f))
  exact congrArg₂ (E'.comp (Equiv.uniqueSigma fun _ : PUnit ↦ I) fun _ _ ↦ rfl)
    (funext fun _ ↦ (Equiv.apply_symm_apply _ _).symm) (h.unary f)

/-- The comparison maps are compatible with an exchange of two neighbours. -/
private theorem comparison_swap {I : Type w} [Finite I] {l l' : List I} (hl : IsOrder l)
    (hl' : IsOrder l') (X : I → C) (s : AdjSwap l l') :
    swap (fun i ↦ F.obj (X i)) s ≫ comparison κ κ' Φ l' hl' X =
      comparison κ κ' Φ l hl X ≫ F.map (swap X s) := by
  have e := congrArg Φ (H.apply_swap hl hl' X s (𝟙 _))
  rw [h.apply_eq H H', h.apply_eq H H', ← H'.apply_swap hl hl' _ s] at e
  simpa using ((κ' l hl _ _).injective e).symm

/-- For one input, the comparison map is given by unitors. -/
private theorem comparison_punit (X : PUnit.{w + 1} → C) :
    comparison κ κ' Φ [PUnit.unit] .punit X ≫ F.map (ρ_ (X ⟨⟩)).hom = (ρ_ (F.obj (X ⟨⟩))).hom := by
  have e := (h.apply_eq H H' .punit (fun _ ↦ X ⟨⟩) ((ρ_ (X ⟨⟩)).hom ≫ 𝟙 _)).symm.trans
    (h.unary (𝟙 (X ⟨⟩)))
  simpa using (κ' _ _ _ _).injective e

/-- The comparison maps are compatible with joining blocks. -/
private theorem comparison_comp {I J : Type w} [Finite I] [Finite J] {G : J → Type w}
    [∀ j, Finite (G j)] (e : (Σ j, G j) ≃ I) (X : I → C) (Y : J → C) {o : ∀ j, List (G j)}
    (ho : ∀ j, IsOrder (o j)) {l : List J} (hl : IsOrder l)
    (φ : ∀ j, listTensor (fun a ↦ X (e ⟨j, a⟩)) (o j) ⟶ Y j) :
    join (fun i ↦ F.obj (X i)) (Y := fun j ↦ F.obj (Y j))
      (fun j ↦ rename (X := fun i ↦ F.obj (X i)) (g := fun a ↦ e ⟨j, a⟩) (fun _ ↦ rfl) (o j) ≫
        comparison κ κ' Φ (o j) (ho j) (fun a ↦ X (e ⟨j, a⟩)) ≫ F.map (φ j)) l ≫
        comparison κ κ' Φ l hl Y =
      comparison κ κ' Φ _ (.flatMap e ho hl) X ≫
        F.map (join X (fun j ↦ rename (X := X) (g := fun a ↦ e ⟨j, a⟩) (fun _ ↦ rfl) (o j) ≫
          φ j) l) := by
  have e1 := congrArg Φ (H.comp_apply e X Y _ ho hl φ (𝟙 _))
  rw [h.apply_eq H H', Category.comp_id] at e1
  have e2 := H'.comp_apply e (fun i ↦ F.obj (X i)) (fun j ↦ F.obj (Y j)) (F.obj (listTensor Y l))
    ho hl (fun j ↦ comparison κ κ' Φ (o j) (ho j) (fun a ↦ X (e ⟨j, a⟩)) ≫ F.map (φ j))
    (comparison κ κ' Φ l hl Y)
  refine (κ' _ (.flatMap e ho hl) _ _).injective (e2.symm.trans (Eq.trans ?_ e1))
  refine Eq.trans ?_ (h.isHom.comp e _ _ _).symm
  refine congrArg₂ (E'.comp e fun _ _ ↦ rfl) (funext fun j ↦ (h.apply_eq H H' _ _ _).symm) ?_
  exact Equiv.apply_symm_apply (κ' l hl (fun j ↦ F.obj (Y j)) (F.obj (listTensor Y l))) _

omit [SymmetricCategory C] [SymmetricCategory D] h H H' in
private theorem comparison_append_aux {P Q W : D} {R S Y₀ Y₁ : C} (e₁ : P = Q) (e₂ : R = S)
    (a : Q ⟶ W) (b : W ⟶ F.obj Y₀ ⊗ F.obj Y₁)
    (θ : F.obj Y₀ ⊗ F.obj Y₁ ⊗ 𝟙_ D ⟶ F.obj (Y₀ ⊗ Y₁ ⊗ 𝟙_ C)) (t : Q ⟶ F.obj S) (c : S ⟶ Y₀ ⊗ Y₁)
    (h : (eqToHom e₁ ≫ a ≫ b ≫ F.obj Y₀ ◁ (ρ_ (F.obj Y₁)).inv) ≫ θ =
      (eqToHom e₁ ≫ t ≫ F.map (eqToHom e₂.symm)) ≫
        F.map (eqToHom e₂ ≫ c ≫ Y₀ ◁ (ρ_ Y₁).inv)) :
    a ≫ b ≫ F.obj Y₀ ◁ (ρ_ (F.obj Y₁)).inv ≫ θ ≫ F.map (Y₀ ◁ (ρ_ Y₁).hom) = t ≫ F.map c := by
  subst e₁ e₂
  have := congrArg (· ≫ F.map (Y₀ ◁ (ρ_ Y₁).hom)) h
  simp only [eqToHom_refl, Category.id_comp, F.map_id, Category.comp_id, Category.assoc,
    ← F.map_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id] at this
  exact this

/-- The comparison map for an order that consists of two blocks. -/
private theorem comparison_append {A B I : Type w} [Finite A] [Finite B] [Finite I] (e : A ⊕ B ≃ I)
    (X : I → C) {Y₀ Y₁ : C} {o₀ : List A} (h₀ : IsOrder o₀) {o₁ : List B} (h₁ : IsOrder o₁)
    (hI : IsOrder ((o₀.map fun a ↦ e (.inl a)) ++ o₁.map fun b ↦ e (.inr b)))
    (φ₀ : listTensor (fun a ↦ X (e (.inl a))) o₀ ⟶ Y₀)
    (φ₁ : listTensor (fun b ↦ X (e (.inr b))) o₁ ⟶ Y₁) :
    split (fun i ↦ F.obj (X i)) (o₀.map fun a ↦ e (.inl a)) (o₁.map fun b ↦ e (.inr b)) ≫
      (rename (X := fun i ↦ F.obj (X i)) (fun _ ↦ rfl) o₀ ≫
          comparison κ κ' Φ o₀ h₀ (fun a ↦ X (e (.inl a))) ≫ F.map φ₀ ⊗ₘ
        rename (X := fun i ↦ F.obj (X i)) (fun _ ↦ rfl) o₁ ≫
          comparison κ κ' Φ o₁ h₁ (fun b ↦ X (e (.inr b))) ≫ F.map φ₁) ≫
        comparisonμ κ κ' Φ Y₀ Y₁ =
      comparison κ κ' Φ _ hI X ≫ F.map (split X _ _ ≫
        (rename (X := X) (fun _ ↦ rfl) o₀ ≫ φ₀ ⊗ₘ rename (X := X) (fun _ ↦ rfl) o₁ ≫ φ₁)) := by
  let G : PUnit.{w + 1} ⊕ PUnit.{w + 1} → Type w := pair A B
  have : ∀ j, Finite (G j) := fun
    | .inl _ => inferInstanceAs (Finite A)
    | .inr _ => inferInstanceAs (Finite B)
  let e' : (Σ j, G j) ≃ I := Equiv.trans
    { toFun := fun
        | ⟨.inl _, a⟩ => .inl a
        | ⟨.inr _, b⟩ => .inr b
      invFun := fun
        | .inl a => ⟨.inl ⟨⟩, a⟩
        | .inr b => ⟨.inr ⟨⟩, b⟩
      left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
      right_inv := by rintro (_ | _) <;> rfl } e
  let o : ∀ j, List (G j) := fun
    | .inl _ => o₀
    | .inr _ => o₁
  have ho : ∀ j, IsOrder (o j) := fun
    | .inl _ => h₀
    | .inr _ => h₁
  let φ : ∀ j, listTensor (fun a ↦ X (e' ⟨j, a⟩)) (o j) ⟶ pair Y₀ Y₁ j := fun
    | .inl _ => φ₀
    | .inr _ => φ₁
  have key := h.comparison_comp H H' e' X (pair Y₀ Y₁) ho isOrder_pair φ
  have hl : ([.inl ⟨⟩, .inr ⟨⟩].flatMap fun j ↦ (o j).map fun a ↦ e' ⟨j, a⟩) =
      (o₀.map fun a ↦ e (.inl a)) ++ o₁.map fun b ↦ e (.inr b) :=
    congrArg ((o₀.map fun a ↦ e (.inl a)) ++ ·) (List.append_nil _)
  have e₁ := congrArg (listTensor fun i ↦ F.obj (X i)) hl
  have e₂ := congrArg (listTensor X) hl
  rw [join_pair _ _ _ _ e₁, join_pair _ _ _ _ e₂, comparison_congr hl _ hI X e₁ e₂.symm] at key
  exact comparison_append_aux e₁ e₂ _ _ _ _ _
    (key.trans (congrArg (fun t ↦ _ ≫ F.map (eqToHom e₂ ≫ t)) (Category.assoc _ _ _).symm))

/-- The multiplication is natural. -/
private theorem comparisonμ_natural {P P' Q Q' : C} (f : P ⟶ P') (g : Q ⟶ Q') :
    (F.map f ⊗ₘ F.map g) ≫ comparisonμ κ κ' Φ P' Q' =
      comparisonμ κ κ' Φ P Q ≫ F.map (f ⊗ₘ g) := by
  have key {P' Q' : C} (f : P ⟶ P') (g : Q ⟶ Q') := append_clean rfl rfl rfl rfl
    (h.comparison_append H H' (Equiv.refl _) (pair P Q) .punit .punit isOrder_pair
      ((ρ_ P).hom ≫ f) ((ρ_ Q).hom ≫ g))
  exact nat_aux _ _ (h.comparison_punit H H' fun _ ↦ P) (h.comparison_punit H H' fun _ ↦ Q) _
    (isIso_split _ _ _) _ _ _ _ f g (key (𝟙 P) (𝟙 Q)) (key f g)

/-- The multiplication is natural in the second variable. -/
theorem comparisonμ_natural_right (P : C) {Q Q' : C} (g : Q ⟶ Q') :
    F.obj P ◁ F.map g ≫ comparisonμ κ κ' Φ P Q' = comparisonμ κ κ' Φ P Q ≫ F.map (P ◁ g) := by
  simpa only [F.map_id, id_tensorHom] using h.comparisonμ_natural H H' (𝟙 P) g

/-- The multiplication is natural in the first variable. -/
theorem comparisonμ_natural_left {P P' : C} (f : P ⟶ P') (Q : C) :
    F.map f ▷ F.obj Q ≫ comparisonμ κ κ' Φ P' Q = comparisonμ κ κ' Φ P Q ≫ F.map (f ▷ Q) := by
  simpa only [F.map_id, tensorHom_id] using h.comparisonμ_natural H H' f (𝟙 Q)

/-- The comparison map for an order with a given first element. The other elements are given by a
type `B` with an order. -/
private theorem comparison_cons {B I : Type w} [Finite B] [Finite I] (e : PUnit.{w + 1} ⊕ B ≃ I)
    (X : I → C) {o : List B} (ho : IsOrder o)
    (hI : IsOrder (e (.inl ⟨⟩) :: o.map fun b ↦ e (.inr b))) :
    comparison κ κ' Φ _ hI X ≫ F.map (X (e (.inl ⟨⟩)) ◁ rename (X := X) (fun _ ↦ rfl) o) =
      F.obj (X (e (.inl ⟨⟩))) ◁ (rename (X := fun i ↦ F.obj (X i)) (fun _ ↦ rfl) o ≫
        comparison κ κ' Φ o ho fun b ↦ X (e (.inr b))) ≫ comparisonμ κ κ' Φ _ _ := by
  have k := h.comparison_append H H' e X .punit ho hI (ρ_ _).hom (𝟙 _)
  rw [h.comparison_punit H H' fun _ ↦ X (e (.inl ⟨⟩)), F.map_id, Category.comp_id,
    Category.comp_id] at k
  exact cons_aux (split_singleton _ _ _ _) (split_singleton _ _ _ _) rfl rfl k

/-- The comparison map for a type with two elements. -/
private theorem comparison_pair {I : Type w} [Finite I] (e : PUnit.{w + 1} ⊕ PUnit.{w + 1} ≃ I)
    (X : I → C) (hI : IsOrder [e (.inl ⟨⟩), e (.inr ⟨⟩)]) :
    comparison κ κ' Φ _ hI X ≫ F.map (X (e (.inl ⟨⟩)) ◁ (ρ_ (X (e (.inr ⟨⟩)))).hom) =
      F.obj (X (e (.inl ⟨⟩))) ◁ (ρ_ (F.obj (X (e (.inr ⟨⟩))))).hom ≫
        comparisonμ κ κ' Φ (X (e (.inl ⟨⟩))) (X (e (.inr ⟨⟩))) := by
  have k := cons_clean rfl rfl (h.comparison_cons H H' e X .punit hI)
  refine (congrArg (· ≫ F.map _) k).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (h.comparisonμ_natural_right H H' _ (ρ_ _).hom).symm).trans ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  exact congrArg (fun t ↦ _ ◁ t ≫ _) (h.comparison_punit H H' _)

/-- The comparison map for an empty type. -/
private theorem comparison_nil {I : Type w} [Finite I] (hI : IsOrder ([] : List I)) (X : I → C) :
    comparison κ κ' Φ [] hI X = comparisonε κ κ' Φ := by
  have : IsEmpty I := ⟨fun i ↦ List.not_mem_nil (hI.2 i)⟩
  have k := h.comparison_comp H H' (G := fun _ : PEmpty.{w + 1} ↦ PEmpty.{w + 1})
    (Equiv.equivOfIsEmpty _ I) X PEmpty.elim (fun _ ↦ isOrder_nil) isOrder_nil fun j ↦ j.elim
  refine Eq.trans ?_ (k.symm.trans (Category.id_comp _))
  exact ((congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)).symm

/-- The left unit axiom. -/
theorem comparison_left_unitality (P : C) : (λ_ (F.obj P)).hom =
    comparisonε κ κ' Φ ▷ F.obj P ≫ comparisonμ κ κ' Φ (𝟙_ C) P ≫ F.map (λ_ P).hom := by
  have k := append_clean rfl rfl rfl rfl (h.comparison_append H H'
    (Equiv.emptySum PEmpty.{w + 1} PUnit.{w + 1}) (fun _ ↦ P) isOrder_nil .punit .punit
      (𝟙 (𝟙_ C)) (ρ_ P).hom)
  have e := h.comparison_punit H H' fun _ ↦ P
  refine left_aux _ e _ _ (Eq.trans ?_ k)
  refine congrArg₂ (fun a b ↦ _ ≫ (a ⊗ₘ b) ≫ _) ?_ e.symm
  rw [F.map_id, Category.comp_id, h.comparison_nil H H']

/-- The right unit axiom. -/
theorem comparison_right_unitality (P : C) : (ρ_ (F.obj P)).hom =
    F.obj P ◁ comparisonε κ κ' Φ ≫ comparisonμ κ κ' Φ P (𝟙_ C) ≫ F.map (ρ_ P).hom := by
  have k := cons_clean rfl rfl (h.comparison_cons H H'
    (Equiv.sumEmpty PUnit.{w + 1} PEmpty.{w + 1}) (fun _ ↦ P) isOrder_nil .punit)
  rw [h.comparison_nil H H'] at k
  refine (h.comparison_punit H H' fun _ ↦ P).symm.trans ?_
  exact (congrArg (· ≫ F.map (ρ_ P).hom) k).trans (Category.assoc _ _ _)

/-- The associativity axiom. -/
theorem comparison_associativity (P Q R : C) :
    comparisonμ κ κ' Φ P Q ▷ F.obj R ≫ comparisonμ κ κ' Φ (P ⊗ Q) R ≫ F.map (α_ P Q R).hom =
      (α_ (F.obj P) (F.obj Q) (F.obj R)).hom ≫ F.obj P ◁ comparisonμ κ κ' Φ Q R ≫
        comparisonμ κ κ' Φ P (Q ⊗ R) := by
  let X : PUnit.{w + 1} ⊕ PUnit.{w + 1} ⊕ PUnit.{w + 1} → C := Sum.elim (fun _ ↦ P) (pair Q R)
  have hI : IsOrder [(.inl ⟨⟩ : PUnit.{w + 1} ⊕ PUnit.{w + 1} ⊕ PUnit.{w + 1}),
      .inr (.inl ⟨⟩), .inr (.inr ⟨⟩)] := ⟨by simp, by rintro (_ | _ | _) <;> simp⟩
  have k₁ := append_clean rfl rfl rfl rfl (h.comparison_append H H' (Equiv.sumAssoc _ _ _) X
    isOrder_pair .punit hI (P ◁ (ρ_ Q).hom) (ρ_ R).hom)
  have k₂ := cons_clean rfl rfl (h.comparison_cons H H' (Equiv.refl _) X isOrder_pair hI)
  have t (X) := h.comparison_pair H H' (Equiv.refl _) X isOrder_pair
  refine assoc_aux _ _ (t (pair Q R)) _ _ (h.comparisonμ_natural_right H H' _ _) _ _ _ _
    (split_pair_singleton _ _ _) (split_pair_singleton _ _ _)
    (Eq.trans ?_ (k₁.trans (congrArg (· ≫ _) k₂)))
  exact congrArg₂ (fun a b ↦ _ ≫ (a ⊗ₘ b) ≫ _) (t fun a ↦ X (Equiv.sumAssoc _ _ _ (.inl a))).symm
    (h.comparison_punit H H' fun _ ↦ R).symm

/-- The multiplication is compatible with the braidings. -/
theorem comparisonμ_braiding (P Q : C) : comparisonμ κ κ' Φ P Q ≫ F.map (β_ P Q).hom =
    (β_ (F.obj P) (F.obj Q)).hom ≫ comparisonμ κ κ' Φ Q P := by
  have o : IsOrder [(.inr ⟨⟩ : PUnit.{w + 1} ⊕ PUnit.{w + 1}), .inl ⟨⟩] :=
    ⟨by simp, by rintro (_ | _) <;> simp⟩
  exact braid_aux _ _ _ _ (h.comparison_pair H H' (Equiv.refl _) (pair P Q) isOrder_pair)
    (h.comparison_pair H H' (Equiv.sumComm _ _) (pair P Q) o)
    (h.comparison_swap H H' isOrder_pair o (pair P Q) (.head _ _ _))

/-- The lax symmetric monoidal structure on `F` that is given by a morphism of colored operads. -/
abbrev laxBraided : F.LaxBraided where
  ε := comparisonε κ κ' Φ
  μ := comparisonμ κ κ' Φ
  μ_natural_left f X := h.comparisonμ_natural_left H H' f X
  μ_natural_right X f := h.comparisonμ_natural_right H H' X f
  associativity := h.comparison_associativity H H'
  left_unitality := h.comparison_left_unitality H H'
  right_unitality := h.comparison_right_unitality H H'
  braided := h.comparisonμ_braiding H H'

omit h H H' in
/-- An order with a first element comes from an order of the other elements. -/
private theorem exists_equiv_cons {I : Type w} [Finite I] {a : I} {t : List I}
    (hl : IsOrder (a :: t)) :
    ∃ (B : Type w) (_ : Finite B) (e : PUnit.{w + 1} ⊕ B ≃ I) (o : List B), IsOrder o ∧
      e (.inl ⟨⟩) = a ∧ (o.map fun b ↦ e (.inr b)) = t := by
  have ha := List.nodup_cons.1 hl.1
  refine ⟨{i // i ∈ t}, Subtype.finite, Equiv.ofBijective (Sum.elim (fun _ ↦ a) Subtype.val)
    ⟨?_, fun i ↦ ?_⟩, t.attach, ⟨List.nodup_attach.2 ha.2, List.mem_attach t⟩, rfl,
    List.attach_map_subtype_val t⟩
  · rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) hij
    · rfl
    · exact absurd ((show a = j from hij) ▸ hj) ha.1
    · exact absurd ((show i = a from hij) ▸ hi) ha.1
    · exact congrArg _ (Subtype.ext hij)
  · obtain rfl | hi := List.mem_cons.1 (hl.2 i)
    exacts [⟨.inl ⟨⟩, rfl⟩, ⟨.inr ⟨i, hi⟩, rfl⟩]

/-- The comparison maps are those of the lax symmetric monoidal structure. The proof is by induction
on the number of elements. -/
theorem comparison_eq_laxMap {I : Type w} [Finite I] {l : List I} (hl : IsOrder l) (X : I → C) :
    comparison κ κ' Φ l hl X = laxMap (h.laxBraided H H').toLaxMonoidal X l := by
  obtain ⟨n, hn⟩ : ∃ n, l.length = n := ⟨_, rfl⟩
  induction n generalizing I with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    exact h.comparison_nil H H' hl X
  | succ n ih =>
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    obtain ⟨B, _, e, o, ho, rfl, rfl⟩ := exists_equiv_cons hl
    have k := h.comparison_cons H H' e X ho hl
    rw [ih ho _ (by simpa using hn), laxMap_rename, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, h.comparisonμ_natural_right H H', ← Category.assoc] at k
    exact (cancel_mono _).1 k

/-- The morphism is induced by its lax symmetric monoidal structure. -/
theorem isInducedBy_laxBraided : IsInducedBy κ κ' (h.laxBraided H H') Φ := by
  refine ⟨fun l hl X Y f ↦ ?_⟩
  rw [h.apply_eq H H', h.comparison_eq_laxMap H H']

end IsHomOver

/-- A morphism is induced by at most one lax symmetric monoidal structure. -/
theorem IsInducedBy.laxBraided_unique {L L' : F.LaxBraided} (h : IsInducedBy κ κ' L Φ)
    (h' : IsInducedBy κ κ' L' Φ) : L = L' := by
  have e {I : Type w} [Finite I] {l : List I} (hl : IsOrder l) (X : I → C) :
      laxMap L.toLaxMonoidal X l = laxMap L'.toLaxMonoidal X l :=
    (h.comparison_eq hl X).symm.trans (h'.comparison_eq hl X)
  have e₁ : L.ε = L'.ε := e isOrder_nil.{w} PEmpty.elim
  have m (L : F.LaxBraided) (P Q : C) :
      laxMap L.toLaxMonoidal (pair.{w} P Q) [.inl ⟨⟩, .inr ⟨⟩] ≫ F.map (P ◁ (ρ_ Q).hom) =
        F.obj P ◁ (ρ_ (F.obj Q)).hom ≫ L.μ P Q := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (μ_whiskerLeft L.toLaxMonoidal (ρ_ Q).hom).symm).trans ?_
    refine (MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _).symm.trans ?_
    exact congrArg (fun t ↦ F.obj P ◁ t ≫ L.μ P Q)
      (laxMap_singleton L.toLaxMonoidal (pair.{w} P Q) (.inr ⟨⟩))
  have e₂ : L.μ = L'.μ := by
    funext P Q
    rw [← cancel_epi (F.obj P ◁ (ρ_ (F.obj Q)).hom), ← m L, ← m L', e isOrder_pair]
  obtain @⟨⟨⟩⟩ := L
  obtain @⟨⟨⟩⟩ := L'
  cases e₁
  cases e₂
  rfl

/-- A morphism of colored operads that is `F` on colors and on operations with one input is induced
by exactly one lax symmetric monoidal structure on `F`. Conversely, `existsUnique_isHomOver` says
that every lax symmetric monoidal structure induces exactly one such morphism. By
`IsInducedBy.bijective_iff`, if `F` is an equivalence, the morphism is bijective on operations if
and only if the structure consists of isomorphisms. -/
theorem IsHomOver.existsUnique_isInducedBy (h : IsHomOver E E' κ κ' F Φ)
    (H : IsOfSymmetricMonoidal E κ) (H' : IsOfSymmetricMonoidal E' κ') :
    ∃! L : F.LaxBraided, IsInducedBy κ κ' L Φ :=
  ⟨h.laxBraided H H', h.isInducedBy_laxBraided H H', fun _ hL ↦
    hL.laxBraided_unique (h.isInducedBy_laxBraided H H')⟩

end Comparison

end IsOfSymmetricMonoidal

end ColoredOperad

end HigherAlgebra
