module

public import HigherAlgebra.ColoredOperad.Basic

/-!
# Colored operads with composition along maps

In `ColoredOperad` the fibers of a map of finite types are given up to bijection. This file has a
second form of the definition, `FiberwiseColoredOperad`. There composition is taken along a map
`f : I → J`, and the inner operations are indexed by the actual fibers `{i // f i = j}`. This form
also needs an operation that changes the index type along a bijection.

The two forms are equivalent for fixed colors and operations. In one direction relabelling
is composition with units. In the other direction the inner operations are relabelled along the
bijections with the actual fibers.
-/

@[expose] public section

universe u v w

namespace HigherAlgebra

/-- A colored operad whose composition uses the actual fibers of a map. Change of the index set is
part of the data. -/
@[ext]
structure FiberwiseColoredOperad (O : Type u)
    (Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v) where
  /-- The unit of a color. -/
  one : ∀ X : O, Mul PUnit (fun _ ↦ X) X
  /-- Change of the index set along a bijection. -/
  relabel : ∀ {I I' : Type w} [Finite I] [Finite I'] (σ : I ≃ I') {X : I → O} {X' : I' → O}
      {Y : O}, (∀ i, X i = X' (σ i)) → Mul I' X' Y → Mul I X Y
  /-- Composition along a map `f`. -/
  comp : ∀ {I J : Type w} [Finite I] [Finite J] (f : I → J) {X : I → O} {Y : J → O} {Z : O},
      (∀ j, Mul {i // f i = j} (fun i ↦ X i) (Y j)) → Mul J Y Z → Mul I X Z
  /-- Relabelling along the identity does nothing. -/
  relabel_refl : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      relabel (Equiv.refl I) (fun _ ↦ rfl) φ = φ
  /-- Relabelling is functorial. -/
  relabel_trans : ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] (σ : I ≃ J) (τ : J ≃ K)
      {X : K → O} {Y : O} (φ : Mul K X Y),
      relabel (X := fun i ↦ X (τ (σ i))) (σ.trans τ) (fun _ ↦ rfl) φ =
        relabel σ (fun _ ↦ rfl) (relabel (X := fun j ↦ X (τ j)) τ (fun _ ↦ rfl) φ)
  /-- Relabelling commutes with composition. -/
  relabel_comp : ∀ {I I' J J' : Type w} [Finite I] [Finite I'] [Finite J] [Finite J'] (σ : I ≃ I')
      (τ : J ≃ J') (f : I → J) (f' : I' → J') (h : ∀ i, f' (σ i) = τ (f i)) {X : I' → O}
      {Y : J' → O} {Z : O}
      (φ : ∀ j, Mul {i // f' i = j} (fun i ↦ X i) (Y j)) (ψ : Mul J' Y Z),
      comp f (X := fun i ↦ X (σ i)) (fun j ↦
        relabel (σ.subtypeEquiv fun i ↦ by rw [h, τ.apply_eq_iff_eq]) (fun _ ↦ rfl) (φ (τ j)))
        (relabel τ (fun _ ↦ rfl) ψ) = relabel σ (fun _ ↦ rfl) (comp f' φ ψ)
  /-- The unit law for a unit on the outside. -/
  comp_one : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (fun _ : I ↦ PUnit.unit)
        (fun _ ↦ relabel (Equiv.subtypeUnivEquiv fun _ ↦ rfl) (fun _ ↦ rfl) φ) (one Y) = φ
  /-- The unit law for units on the inside. -/
  one_comp : ∀ {I : Type w} [Finite I] {X : I → O} {Y : O} (φ : Mul I X Y),
      comp (fun i : I ↦ i) (fun i ↦ relabel (Equiv.ofUnique {i' // i' = i} PUnit)
        (fun i' ↦ congrArg X i'.2) (one (X i))) φ = φ
  /-- Associativity for `g : I → J` and `f : J → K`. -/
  assoc : ∀ {I J K : Type w} [Finite I] [Finite J] [Finite K] (g : I → J) (f : J → K)
      {W : I → O} {X : J → O} {Y : K → O} {Z : O} (φ : ∀ j, Mul {i // g i = j} (fun i ↦ W i) (X j))
      (ψ : ∀ k, Mul {j // f j = k} (fun j ↦ X j) (Y k)) (χ : Mul K Y Z),
      comp (fun i ↦ f (g i)) (fun k ↦
        comp (fun i : {i // f (g i) = k} ↦ (⟨g i, i.2⟩ : {j // f j = k})) (fun j ↦
          relabel ⟨fun i ↦ (⟨i.1.1, congrArg Subtype.val i.2⟩ : {i // g i = j}),
            fun i ↦ ⟨⟨i.1, by rw [i.2, j.2]⟩, Subtype.ext i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
            (fun _ ↦ rfl) (φ j)) (ψ k)) χ = comp g φ (comp f ψ χ)

namespace FiberwiseColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  (L : FiberwiseColoredOperad O Mul)

private theorem relabel_relabel {I J K : Type w} [Finite I] [Finite J] [Finite K] (σ : I ≃ J)
    (τ : J ≃ K) (ρ : I ≃ K) (hρ : ∀ i, ρ i = τ (σ i)) {X : I → O} {X' : J → O} {X'' : K → O} {Y : O}
    (h : ∀ i, X i = X' (σ i)) (h' : ∀ j, X' j = X'' (τ j)) (h'' : ∀ i, X i = X'' (ρ i))
    (φ : Mul K X'' Y) : L.relabel σ h (L.relabel τ h' φ) = L.relabel ρ h'' φ := by
  obtain rfl : ρ = σ.trans τ := Equiv.ext hρ
  obtain rfl : X' = fun j ↦ X'' (τ j) := by ext; apply h'
  obtain rfl : X = fun j ↦ X'' (τ (σ j)) := by ext; apply h
  exact (L.relabel_trans σ τ φ).symm

private theorem comp_relabel_of_heq {I I' J J' : Type w} [Finite I] [Finite I'] [Finite J]
    [Finite J'] (σ : I ≃ I')
    (τ : J ≃ J') (f : I → J) (f' : I' → J') (h : ∀ i, f' (σ i) = τ (f i)) {X : I → O} {X' : I' → O}
    {Y : J → O} {Y' : J' → O} {Z : O} (hX : ∀ i, X i = X' (σ i)) (hY : ∀ j, Y j = Y' (τ j))
    (φ : ∀ j, Mul {i // f' i = j} (fun i ↦ X' i) (Y' j)) (ψ : Mul J' Y' Z)
    (φ' : ∀ j, Mul {i // f i = j} (fun i ↦ X i) (Y j))
    (hφ : ∀ j, HEq (φ' j) (L.relabel (X := fun i : {i // f i = j} ↦ X i) (σ.subtypeEquiv fun i ↦
      by rw [h, τ.apply_eq_iff_eq]) (fun i ↦ hX i) (φ (τ j)))) :
    L.comp f φ' (L.relabel τ hY ψ) = L.relabel σ hX (L.comp f' φ ψ) := by
  obtain rfl : Y = fun j ↦ Y' (τ j) := by ext; apply hY
  obtain rfl : X = fun j ↦ X' (σ j) := by ext; apply hX
  rw [← L.relabel_comp σ τ f f' h]
  congr 1
  ext j
  exact eq_of_heq (hφ j)

/-- A bijection `e` from a disjoint union to `I` gives a map from `I` to the index type. This is the
bijection from a fiber of that map to the corresponding summand. -/
def fiberEquiv {I J : Type w} {F : J → Type w} (e : (Σ j, F j) ≃ I) (j : J) :
    {i // (e.symm i).1 = j} ≃ F j where
  toFun i := cast (congrArg F i.2) (e.symm i.1).2
  invFun a := ⟨e ⟨j, a⟩, by simp⟩
  left_inv i := by
    obtain ⟨i, rfl⟩ := i
    simp
  right_inv a := by
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    rw [e.symm_apply_apply]

/-- `fiberEquiv` is compatible with `e`. -/
theorem fiberEquiv_spec {I J : Type w} {F : J → Type w} (e : (Σ j, F j) ≃ I) (j : J) (i) :
    e ⟨j, fiberEquiv e j i⟩ = i.1 := congrArg Subtype.val ((fiberEquiv e j).symm_apply_apply i)

/-- Composition along a map whose fibers are given up to bijection. It is defined by relabelling the
inner operations. -/
def compSigma {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
    (hW : ∀ j a, W j a = X (e ⟨j, a⟩)) (φ : ∀ j, Mul (F j) (W j) (Y j)) (ψ : Mul J Y Z) :
    Mul I X Z :=
  L.comp (fun i ↦ (e.symm i).1) (fun j ↦ L.relabel (fiberEquiv e j)
    (fun i ↦ by rw [hW, fiberEquiv_spec]) (φ j)) ψ

/-- `compSigma` can be computed with any map and any identification of its fibers. -/
theorem compSigma_eq {I J : Type w} [Finite I] [Finite J] {F : J → Type w} [∀ j, Finite (F j)]
    (e : (Σ j, F j) ≃ I) {X : I → O} {W : ∀ j, F j → O} {Y : J → O} {Z : O}
    (hW : ∀ j a, W j a = X (e ⟨j, a⟩)) (φ : ∀ j, Mul (F j) (W j) (Y j)) (ψ : Mul J Y Z)
    (f : I → J) (k : ∀ j, {i // f i = j} ≃ F j) (hk : ∀ j i, e ⟨j, k j i⟩ = i.1) :
    L.compSigma e hW φ ψ = L.comp f (fun j ↦ L.relabel (k j) (fun i ↦ by rw [hW, hk]) (φ j)) ψ := by
  obtain rfl : f = fun i ↦ (e.symm i).1 := by
    ext i
    simpa using congrArg (fun x ↦ (e.symm x).1) (hk (f i) ⟨i, rfl⟩)
  obtain rfl : k = fiberEquiv e := by
    ext j i
    have := (hk j i).trans (fiberEquiv_spec e j i).symm
    simpa using this
  rfl

private theorem relabel_heq {A J : Type w} [Finite A] {G : J → Type w} [∀ j, Finite (G j)]
    {WG : ∀ j, G j → O}
    {X : J → O} (φ : ∀ j, Mul (G j) (WG j) (X j)) {j j' : J} (hj : j = j') (a : A ≃ G j)
    (b : A ≃ G j') (hab : ∀ x, HEq (a x) (b x)) {V : A → O} (h : ∀ i, V i = WG j (a i))
    (h' : ∀ i, V i = WG j' (b i)) : HEq (L.relabel a h (φ j)) (L.relabel b h' (φ j')) := by
  subst hj
  obtain rfl : a = b := by ext x; exact eq_of_heq (hab x)
  rfl

private theorem relabel_relabel_heq {A B B' I J : Type w} [Finite A] [Finite B] [Finite B']
    {G : J → Type w} [∀ j, Finite (G j)] (g : (Σ j, G j) ≃ I) {WG : ∀ j, G j → O} {X : J → O}
    (φ : ∀ j, Mul (G j) (WG j) (X j)) {j j' : J} (hj : j = j') (a : A ≃ B) (a' : B ≃ G j)
    (b : A ≃ B') (b' : B' ≃ G j') (hab : ∀ x, g ⟨j, a' (a x)⟩ = g ⟨j', b' (b x)⟩) {V : A → O}
    {V₁ : B → O} {V₂ : B' → O} (h₁ : ∀ i, V i = V₁ (a i)) (h₂ : ∀ i, V₁ i = WG j (a' i))
    (h₃ : ∀ i, V i = V₂ (b i)) (h₄ : ∀ i, V₂ i = WG j' (b' i)) :
    HEq (L.relabel a h₁ (L.relabel a' h₂ (φ j))) (L.relabel b h₃ (L.relabel b' h₄ (φ j'))) := by
  rw [L.relabel_relabel _ _ (a.trans a') (fun _ ↦ rfl) _ _ (fun i ↦ by simp [h₁, h₂]),
    L.relabel_relabel _ _ (b.trans b') (fun _ ↦ rfl) _ _ (fun i ↦ by simp [h₃, h₄])]
  refine L.relabel_heq φ hj _ _ (fun x ↦ ?_) _ _
  exact (Sigma.mk.inj_iff.1 (g.injective (hab x))).2

/-- The colored operad with the composition `compSigma`. -/
def toColoredOperad : ColoredOperad O Mul where
  one := L.one
  comp := L.compSigma
  comp_one {I _ X Y} φ := by
    exact (L.compSigma_eq _ _ _ _ (fun _ ↦ PUnit.unit) (fun _ ↦ Equiv.subtypeUnivEquiv fun _ ↦ rfl)
      (fun _ _ ↦ rfl)).trans (L.comp_one φ)
  one_comp {I _ X Y} φ := by
    exact (L.compSigma_eq _ _ _ _ (fun i ↦ i) (fun i ↦ Equiv.ofUnique {i' // i' = i} PUnit)
      (fun _ i ↦ i.2.symm)).trans (L.one_comp φ)
  assoc {I J K _ _ _ G F H _ _ _} g f h r hr {W X Y Z} φ ψ χ := by
    have e1 : ∀ i, f (⟨(f.symm (g.symm i).1).1, (f.symm (g.symm i).1).2⟩) = (g.symm i).1 := by simp
    have hfst : ∀ i, (h.symm i).1 = (f.symm (g.symm i).1).1 := by
      intro i
      have := hr _ (f.symm (g.symm i).1).2 (cast (congrArg G (e1 i).symm) (g.symm i).2)
      have h2 : g ⟨f ⟨(f.symm (g.symm i).1).1, (f.symm (g.symm i).1).2⟩,
          cast (congrArg G (e1 i).symm) (g.symm i).2⟩ = i := by
        rw [← Equiv.eq_symm_apply]
        exact Sigma.ext (e1 i) (cast_heq _ _)
      rw [h2] at this
      conv_lhs => rw [this]
      simp
    let kh (k : K) : {i // (f.symm (g.symm i).1).1 = k} ≃ H k :=
      (Equiv.subtypeEquivRight fun i ↦ by rw [hfst]).trans (fiberEquiv h k)
    have hkh : ∀ k i, h ⟨k, kh k i⟩ = i.1 := fun k i ↦ fiberEquiv_spec h k _
    rw [L.compSigma_eq h _ _ _ (fun i ↦ (f.symm (g.symm i).1).1) kh hkh]
    refine Eq.trans ?_ (L.assoc (fun i ↦ (g.symm i).1) (fun j ↦ (f.symm j).1) _ _ χ)
    congr 1
    ext k
    refine (L.comp_relabel_of_heq (kh k) (fiberEquiv f k) _ _ ?_ _
      (fun j ↦ by rw [fiberEquiv_spec]) _ _ _ ?_).symm
    · rintro ⟨i, hi⟩
      have h1 := hr k ((r k).symm (kh k ⟨i, hi⟩)).1 ((r k).symm (kh k ⟨i, hi⟩)).2
      simp only [Sigma.eta, Equiv.apply_symm_apply, hkh] at h1
      apply (Equiv.injective f).comp (sigma_mk_injective (i := k))
      simp only [Function.comp_apply, fiberEquiv_spec]
      simpa using congrArg (fun x ↦ (g.symm x).1) h1
    · intro j
      refine L.relabel_relabel_heq g φ (fiberEquiv_spec f k j).symm _ _ _ _ (fun x ↦ ?_) _ _ _ _
      rw [fiberEquiv_spec]
      refine Eq.trans ?_ (hr k _ _).symm
      rw [fiberEquiv_spec]
      exact (hkh k _).symm

end FiberwiseColoredOperad

namespace ColoredOperad

variable {O : Type u} {Mul : ∀ (I : Type w) [Finite I], (I → O) → O → Type v}
  (C : ColoredOperad O Mul)

/-- The fiberwise colored operad of a colored operad. Relabelling is composition with units. -/
def toFiberwise : FiberwiseColoredOperad O Mul where
  one := C.one
  relabel := C.relabel
  comp f _ _ _ φ ψ := C.comp (Equiv.sigmaFiberEquiv f) (fun _ _ ↦ rfl) φ ψ
  relabel_refl φ := C.relabel_eq_self _ (fun _ ↦ rfl) _ φ
  relabel_trans σ τ _ _ φ :=
    (C.relabel_relabel σ τ (σ.trans τ) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      φ).symm
  relabel_comp {I I' J J' _ _ _ _} σ τ f f' h {X Y Z} φ ψ := by
    let e' : (Σ j, {i // f' i = j}) ≃ I := (Equiv.sigmaFiberEquiv f').trans σ.symm
    let e : (Σ j, {i // f' i = τ j}) ≃ I :=
      (Equiv.sigmaCongrLeft (β := fun j ↦ {i // f' i = j}) τ).trans e'
    refine Eq.trans ?_ (C.relabel_comp σ (Equiv.sigmaFiberEquiv f') e' (fun _ ↦ by simp [e']) _ _
      (fun j a ↦ by simp [e', Equiv.sigmaFiberEquiv]) _ _).symm
    refine Eq.trans ?_ (C.comp_relabel_right τ e e' (fun _ _ ↦ rfl)
      (fun j a ↦ by simp [e, e', Equiv.sigmaFiberEquiv, Equiv.sigmaCongrLeft]) _ φ ψ)
    exact C.comp_relabel_left e _ _ (fun j a ↦ by
      simp [e, e', Equiv.sigmaFiberEquiv, Equiv.sigmaCongrLeft]) _ _ _ _ _
  comp_one {I _ X Y} φ :=
    (C.comp_relabel_left (Equiv.uniqueSigma fun _ : PUnit ↦ I) _ _ (fun _ _ ↦ rfl) _ _ _ _ _).trans
      (C.comp_one φ)
  one_comp {I _ X Y} φ :=
    (C.comp_relabel_left (Equiv.sigmaPUnit I) (Equiv.sigmaFiberEquiv fun i : I ↦ i) _
      (fun _ a ↦ a.2.symm) (fun _ _ ↦ rfl) _ _ _ _).trans (C.one_comp φ)
  assoc {I J K _ _ _} g f {W X Y Z} φ ψ χ := by
    let r (k : K) : (Σ a : {j // f j = k}, {i // g i = a.1}) ≃ {i // f (g i) = k} :=
      ⟨fun p ↦ ⟨p.2.1, by rw [p.2.2, p.1.2]⟩, fun i ↦ ⟨⟨g i.1, i.2⟩, ⟨i.1, rfl⟩⟩,
        by rintro ⟨⟨j, h⟩, ⟨i, hi⟩⟩; dsimp at hi; subst hi; rfl, fun _ ↦ rfl⟩
    refine Eq.trans ?_ (C.assoc (Equiv.sigmaFiberEquiv g) (Equiv.sigmaFiberEquiv f)
      (Equiv.sigmaFiberEquiv fun i ↦ f (g i)) r (fun _ _ _ ↦ rfl) φ ψ χ)
    congr 1
    ext k
    exact C.comp_relabel_left (r k) _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _ _ _

/-- A colored operad is determined by its fiberwise form. -/
theorem toColoredOperad_toFiberwise : C.toFiberwise.toColoredOperad = C := by
  refine ColoredOperad.ext rfl ?_
  funext I J _ _ F _ e X V Y Z hV φ ψ
  exact C.comp_relabel_left e (Equiv.sigmaFiberEquiv _) (FiberwiseColoredOperad.fiberEquiv e)
    (fun j a ↦ FiberwiseColoredOperad.fiberEquiv_spec e j a) hV (fun _ _ ↦ rfl)
    (fun j a ↦ ((hV _ _).trans (congrArg X
      (FiberwiseColoredOperad.fiberEquiv_spec e j a))).symm) φ ψ

/-- Every fiberwise colored operad comes from a colored operad. -/
theorem toFiberwise_toColoredOperad (L : FiberwiseColoredOperad O Mul) :
    L.toColoredOperad.toFiberwise = L := by
  refine FiberwiseColoredOperad.ext rfl ?_ ?_
  · funext I I' _ _ σ X X' Y h φ
    refine (L.compSigma_eq _ (fun i _ ↦ by simp [h]) _ _ σ
      (fun j ↦ (σ.subtypeEquiv (q := fun i' ↦ i' = j) fun _ ↦ Iff.rfl).trans (Equiv.ofUnique _ _))
      (fun j i ↦ by simp [← i.2])).trans ?_
    have := L.comp_relabel_of_heq σ (Equiv.refl I') σ (fun i ↦ i) (fun _ ↦ rfl) h (fun _ ↦ rfl)
      (fun i ↦ L.relabel (Equiv.ofUnique {i' // i' = i} PUnit)
        (fun i' ↦ congrArg X' i'.2) (L.one (X' i))) φ
      (fun i ↦ L.relabel ((σ.subtypeEquiv (q := fun i' ↦ i' = i) fun _ ↦ Iff.rfl).trans
        (Equiv.ofUnique _ PUnit))
        (fun i' ↦ (h i'.1).trans (congrArg X' i'.2)) (L.one (X' i))) (fun j ↦ ?_)
    · exact ((congrArg (L.comp σ _) (L.relabel_refl φ)).symm.trans this).trans
        (congrArg (L.relabel σ h) (L.one_comp φ))
    · exact heq_of_eq (L.relabel_relabel _ _ _ (fun _ ↦ rfl) _ _ _ _).symm
  · funext I J _ _ f X Y Z φ ψ
    refine (L.compSigma_eq _ (fun _ _ ↦ rfl) _ _ f (fun _ ↦ Equiv.refl _) (fun _ _ ↦ rfl)).trans ?_
    congr 1
    ext j
    exact L.relabel_refl _

/-- The two forms of the definition of a colored operad are equivalent. -/
def equivFiberwise : ColoredOperad O Mul ≃ FiberwiseColoredOperad O Mul where
  toFun C := C.toFiberwise
  invFun L := L.toColoredOperad
  left_inv C := C.toColoredOperad_toFiberwise
  right_inv L := toFiberwise_toColoredOperad L

/-- Every fiberwise colored operad is the fiberwise form of exactly one colored operad. -/
theorem toFiberwise_bijective :
    Function.Bijective (toFiberwise : ColoredOperad O Mul → FiberwiseColoredOperad O Mul) :=
  equivFiberwise.bijective

end ColoredOperad

end HigherAlgebra
