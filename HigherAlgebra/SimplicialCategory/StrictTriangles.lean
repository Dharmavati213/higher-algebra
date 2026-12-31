module

public import HigherAlgebra.SimplicialCategory.NerveLowSimplices
public import HigherToposTheory.Chapter1.StrictNerveSimplices
-- The description of the maps of a triangle on mapping spaces in terms of the edge `filler` is
-- private. So are the description of the target of this edge and the statement that a triangle is
-- determined by its objects, its short edges and its edge `filler`.
import all HigherAlgebra.SimplicialCategory.NerveLowSimplices
import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone

/-!
# Strict triangles in the nerve of a simplicial category

A triangle of the homotopy coherent nerve of a simplicial category consists of two short edges, a
long edge, and an edge `filler` of a mapping space from the long edge to the composite of the short
edges. The triangle is strict if the edge `filler` is degenerate (`IsStrictTriangle`). Then its long
edge is the composite of the short edges.

* The strict triangles are the triangles `HigherToposTheory.ordinaryChainSimplex c` for a chain `c`
  of two composable morphisms (`isStrictTriangle_iff_exists_ordinaryChainSimplex`). This uses the
  description of these simplices in `HigherToposTheory.Chapter1.StrictNerveSimplices`.
* The edge `filler` and the morphisms `arrow` are natural in the simplex (`filler_map`,
  `arrow_map`). It follows that degenerate triangles are strict (`isStrictTriangle_map`).
* Simplicial functors preserve strict triangles. They reflect them if they are injective on mapping
  spaces (`IsStrictTriangle.map`, `IsStrictTriangle.of_map`).
* Two composable morphisms are the short edges of exactly one strict triangle
  (`exists_isStrictTriangle`, `IsStrictTriangle.ext`).
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherAlgebra.CoherentNerve

variable {C D : SmallSimplicialCategory.{u}} {l : ℕ}

/-! ### Naturality of the data of a simplex -/

/-- The inclusion of the path from `i` to `k` into the path through `j`. -/
abbrev detour (i j k : Fin (l + 1)) (h : i ≤ j) (h' : j ≤ k) :
    path.{u} i k (h.trans h') ⟶ path i j h ≫ path j k h' :=
  InducedCategory.homMk (homOfLE (by rintro _ (rfl | rfl) <;>
    simp [path, SimplicialThickening.comp_I, thickeningEndpointPath]))

/-- The edge `filler` of a face or degeneracy of a simplex of the nerve. -/
theorem filler_map (s : (simplicialNerveFunctor.obj C) _⦋l⦌) (θ : ⦋2⦌ ⟶ ⦋l⦌) :
    filler ((simplicialNerveFunctor.obj C).map θ.op s) =
      (s.map ⟨.up (θ.toOrderHom 0)⟩ ⟨.up (θ.toOrderHom 2)⟩).app (op ⦋1⦌) (ComposableArrows.mk₁
        (detour (θ.toOrderHom 0) (θ.toOrderHom 1) (θ.toOrderHom 2)
          (θ.toOrderHom.monotone (by decide)) (θ.toOrderHom.monotone (by decide)))) := by
  refine congrArg ((s.map ⟨.up (θ.toOrderHom 0)⟩ ⟨.up (θ.toOrderHom 2)⟩).app (op ⦋1⦌)) ?_
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun i ↦ ?_)
  fin_cases i
  · refine SimplicialThickening.Path.ext ?_
    change (fun a : ULift.{u} (Fin 3) ↦ (⟨θ.toOrderHom a.down⟩ : ULift.{u} (Fin (l + 1))))
      '' {⟨0⟩, ⟨2⟩} = {⟨θ.toOrderHom 0⟩, ⟨θ.toOrderHom 2⟩}
    simp only [Set.image_insert_eq, Set.image_singleton]
  · refine SimplicialThickening.Path.ext ?_
    change (fun a : ULift.{u} (Fin 3) ↦ (⟨θ.toOrderHom a.down⟩ : ULift.{u} (Fin (l + 1))))
      '' ({⟨0⟩, ⟨1⟩} ∪ {⟨1⟩, ⟨2⟩}) = {⟨θ.toOrderHom 0⟩, ⟨θ.toOrderHom 1⟩} ∪
        {⟨θ.toOrderHom 1⟩, ⟨θ.toOrderHom 2⟩}
    simp only [Set.image_insert_eq, Set.image_singleton, Set.image_union]

/-- The morphisms between the vertices of a face or degeneracy of a simplex of the nerve. -/
theorem arrow_map {l' : ℕ} (s : (simplicialNerveFunctor.obj C) _⦋l⦌) (θ : ⦋l'⦌ ⟶ ⦋l⦌)
    (i j : Fin (l' + 1)) (h : i ≤ j) : arrow ((simplicialNerveFunctor.obj C).map θ.op s) i j h =
      arrow s (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) := by
  refine congrArg ((s.map _ _).app (op ⦋0⦌)) ?_
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun a ↦ ?_)
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine SimplicialThickening.Path.ext ?_
  change (fun a : ULift.{u} (Fin (l' + 1)) ↦
    (⟨θ.toOrderHom a.down⟩ : ULift.{u} (Fin (l + 1)))) '' {⟨i⟩, ⟨j⟩} =
      {⟨θ.toOrderHom i⟩, ⟨θ.toOrderHom j⟩}
  simp only [Set.image_insert_eq, Set.image_singleton]

/-! ### Strict triangles -/

/-- A triangle of the nerve is strict if its edge `filler`, from the long edge to the composite of
the short edges, is degenerate. -/
@[expose]
def IsStrictTriangle (s : (simplicialNerveFunctor.obj C) _⦋2⦌) : Prop :=
  ∃ v, filler s = (obj s 0 ⟶[SSet.{u}] obj s 2).σ 0 v

/-- A triangle of the nerve is strict if and only if it is the simplex of a chain of two composable
morphisms. -/
theorem isStrictTriangle_iff_exists_ordinaryChainSimplex
    {s : (simplicialNerveFunctor.obj C) _⦋2⦌} : IsStrictTriangle s ↔
      ∃ c : ComposableArrows (ForgetEnrichment SSet.{u} C) 2, ordinaryChainSimplex c = s := by
  constructor
  · rintro ⟨v, hv⟩
    refine exists_ordinaryChainSimplex_eq (C := ForgetEnrichment SSet.{u} C) s ?_
    rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ m p q
    have h : i ≤ j := le_of_simplex p
    by_cases h' : ∀ k, i < k → ¬ k < j
    · exact (map_app_eq_arrow s h h' p).trans (map_app_eq_arrow s h h' q).symm
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 2 := by
        clear p q
        decide +revert
      refine (map_app_eq_filler s p).trans (Eq.trans ?_ (map_app_eq_filler s q).symm)
      rw [hv]
      refine (Functor.map_comp_apply (obj s 0 ⟶[SSet.{u}] obj s 2) (SimplexCategory.σ 0).op
        (characteristicMap p).op v).symm.trans (Eq.trans ?_ (Functor.map_comp_apply
          (obj s 0 ⟶[SSet.{u}] obj s 2) (SimplexCategory.σ 0).op (characteristicMap q).op v))
      have : characteristicMap p ≫ SimplexCategory.σ (0 : Fin 1) =
          characteristicMap q ≫ SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
      exact congrArg (fun a ↦ (obj s 0 ⟶[SSet.{u}] obj s 2).map (Quiver.Hom.op a) v) this
  · rintro ⟨c, rfl⟩
    let f := eHomEquiv SSet.{u} (c.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)))
    refine ⟨f.app _ PUnit.unit, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ordinaryChainSimplex_map c ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ (by decide)) (op ⦋1⦌)) _).trans ?_
    exact SSet.σ_naturality_apply f 0 _

private theorem mk₁_detour_eq (i j k : Fin (l + 1)) (h : i ≤ j) (h' : j ≤ k)
    (hj : j = i ∨ j = k) :
    (show (nerve ((⟨.up i⟩ : SimplicialThickening (ULift.{u} (Fin (l + 1)))) ⟶ ⟨.up k⟩)) _⦋1⦌ from
      ComposableArrows.mk₁ (detour i j k h h')) =
        (nerve ((⟨.up i⟩ : SimplicialThickening (ULift.{u} (Fin (l + 1)))) ⟶ ⟨.up k⟩)).σ 0
          (ComposableArrows.mk₀ (path i k (h.trans h'))) := by
  refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun a ↦ ?_)
  fin_cases a
  · rfl
  · refine SimplicialThickening.Path.ext ?_
    change ({⟨i⟩, ⟨j⟩} ∪ {⟨j⟩, ⟨k⟩} : Set (ULift.{u} (Fin (l + 1)))) = {⟨i⟩, ⟨k⟩}
    rcases hj with rfl | rfl <;> ext x <;> simp

/-- A triangle that repeats its first or its last vertex is strict. -/
theorem isStrictTriangle_map (s : (simplicialNerveFunctor.obj C) _⦋l⦌) (θ : ⦋2⦌ ⟶ ⦋l⦌)
    (hθ : θ.toOrderHom 1 = θ.toOrderHom 0 ∨ θ.toOrderHom 1 = θ.toOrderHom 2) :
    IsStrictTriangle ((simplicialNerveFunctor.obj C).map θ.op s) :=
  ⟨_, (filler_map s θ).trans ((congrArg ((s.map _ _).app (op ⦋1⦌))
    (mk₁_detour_eq _ _ _ _ _ hθ)).trans (SSet.σ_naturality_apply (s.map _ _) 0 _))⟩

private theorem eq_σ_δ {K : SSet.{u}} {x : K _⦋1⦌} (h : ∃ v, x = K.σ 0 v) :
    x = K.σ 0 (K.δ 0 x) := by
  obtain ⟨v, rfl⟩ := h
  exact congrArg _ (SSet.δ_comp_σ_self_apply (0 : Fin 1) v).symm

namespace IsStrictTriangle

/-- A simplicial functor sends strict triangles to strict triangles. -/
theorem map (F : C ⟶ D) {s : (simplicialNerveFunctor.obj C) _⦋2⦌} (hs : IsStrictTriangle s) :
    IsStrictTriangle ((simplicialNerveFunctor.map F).app _ s) := by
  obtain ⟨c, rfl⟩ := isStrictTriangle_iff_exists_ordinaryChainSimplex.1 hs
  exact isStrictTriangle_iff_exists_ordinaryChainSimplex.2 ⟨_, (ordinaryChainSimplex_comp
    (C₁ := ForgetEnrichment SSet.{u} C) (C₂ := ForgetEnrichment SSet.{u} D) F c).symm⟩

/-- A simplicial functor that is injective on mapping spaces reflects strict triangles. -/
theorem of_map (F : C ⟶ D) (hF : ∀ x y, Mono (F.map x y))
    {s : (simplicialNerveFunctor.obj C) _⦋2⦌}
    (hs : IsStrictTriangle ((simplicialNerveFunctor.map F).app _ s)) : IsStrictTriangle s := by
  refine ⟨(obj s 0 ⟶[SSet.{u}] obj s 2).δ 0 (filler s), ?_⟩
  have := hF (obj s 0) (obj s 2)
  have h : Mono ((F.map (obj s 0) (obj s 2)).app (op ⦋1⦌)) := inferInstance
  refine (mono_iff_injective _).1 h ((eq_σ_δ hs).trans ?_)
  exact ((SSet.σ_naturality_apply (F.map (obj s 0) (obj s 2)) 0 _).trans
    (congrArg _ (SSet.δ_naturality_apply (F.map (obj s 0) (obj s 2)) 0 _))).symm

private theorem filler_eq {s : (simplicialNerveFunctor.obj C) _⦋2⦌} (hs : IsStrictTriangle s) :
    filler s = (obj s 0 ⟶[SSet.{u}] obj s 2).σ 0 ((eComp SSet.{u} _ _ _).app (op ⦋0⦌)
      (arrow s 0 1 (by decide), arrow s 1 2 (by decide))) :=
  (eq_σ_δ hs).trans (congrArg _ (δ_zero_filler s))

private theorem comp_heq {A B D A' B' D' : C} (hA : A = A') (hB : B = B') (hD : D = D')
    {f : (A ⟶[SSet.{u}] B) _⦋0⦌} {f' : (A' ⟶[SSet.{u}] B') _⦋0⦌} (hf : f ≍ f')
    {g : (B ⟶[SSet.{u}] D) _⦋0⦌} {g' : (B' ⟶[SSet.{u}] D') _⦋0⦌} (hg : g ≍ g') :
    (A ⟶[SSet.{u}] D).σ 0 ((eComp SSet.{u} A B D).app (op ⦋0⦌) (f, g)) ≍
      (A' ⟶[SSet.{u}] D').σ 0 ((eComp SSet.{u} A' B' D').app (op ⦋0⦌) (f', g')) := by
  subst hA hB hD
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem heq_arrow_of_eq {s t : (simplicialNerveFunctor.obj C) _⦋1⦌} (h : s = t) :
    obj s 0 = obj t 0 ∧ obj s 1 = obj t 1 ∧
      arrow s 0 1 (by decide) ≍ arrow t 0 1 (by decide) := by
  subst h
  exact ⟨rfl, rfl, .rfl⟩

/-- Two strict triangles are equal if their short edges are equal. -/
theorem ext {s t : (simplicialNerveFunctor.obj C) _⦋2⦌} (hs : IsStrictTriangle s)
    (ht : IsStrictTriangle t)
    (h₂ : (simplicialNerveFunctor.obj C).δ 2 s = (simplicialNerveFunctor.obj C).δ 2 t)
    (h₀ : (simplicialNerveFunctor.obj C).δ 0 s = (simplicialNerveFunctor.obj C).δ 0 t) :
    s = t := by
  obtain ⟨h₁, h₃, h₄⟩ := heq_arrow_of_eq h₂
  obtain ⟨-, h₅, h₆⟩ := heq_arrow_of_eq h₀
  have a₁ (s : (simplicialNerveFunctor.obj C) _⦋2⦌) :
      arrow ((simplicialNerveFunctor.obj C).δ 2 s) 0 1 (by decide) = arrow s 0 1 (by decide) :=
    arrow_map s (SimplexCategory.δ 2) 0 1 _
  have a₂ (s : (simplicialNerveFunctor.obj C) _⦋2⦌) :
      arrow ((simplicialNerveFunctor.obj C).δ 0 s) 0 1 (by decide) = arrow s 1 2 (by decide) :=
    arrow_map s (SimplexCategory.δ 0) 0 1 _
  rw [a₁, a₁] at h₄
  rw [a₂, a₂] at h₆
  have ho : obj s = obj t := funext fun i ↦ by
    fin_cases i
    exacts [h₁, h₃, h₅]
  refine ext_two ho h₄ h₆ ?_
  rw [filler_eq hs, filler_eq ht]
  exact comp_heq h₁ h₃ h₅ h₄ h₆

/-- An edge of a mapping space that is equal to the edge `filler` of a strict triangle, up to
equalities of the two objects, is degenerate. -/
theorem exists_eq_σ_of_heq {s : (simplicialNerveFunctor.obj C) _⦋2⦌} (hs : IsStrictTriangle s)
    {A B : C} (hA : A = obj s 0) (hB : B = obj s 2) {t : (A ⟶[SSet.{u}] B) _⦋1⦌}
    (h : t ≍ filler s) : ∃ v, t = (A ⟶[SSet.{u}] B).σ 0 v := by
  subst hA hB
  exact eq_of_heq h ▸ hs

end IsStrictTriangle

/-- Two composable morphisms are the short edges of a strict triangle. -/
theorem exists_isStrictTriangle {A B D : C} (f : (A ⟶[SSet.{u}] B) _⦋0⦌)
    (g : (B ⟶[SSet.{u}] D) _⦋0⦌) :
    ∃ s : (simplicialNerveFunctor.obj C) _⦋2⦌, IsStrictTriangle s ∧ obj s 0 = A ∧ obj s 1 = B ∧
      obj s 2 = D ∧ arrow s 0 1 (by decide) ≍ f ∧ arrow s 1 2 (by decide) ≍ g := by
  let hom {A B : C} (f : (A ⟶[SSet.{u}] B) _⦋0⦌) :
      ForgetEnrichment.of SSet.{u} A ⟶ ForgetEnrichment.of SSet.{u} B :=
    ForgetEnrichment.homOf SSet.{u} (SSet.const f)
  let c : ComposableArrows (ForgetEnrichment SSet.{u} C) 2 := ComposableArrows.mk₂ (hom f) (hom g)
  have h (i j : Fin 3) (h : i ≤ j) := ConcreteCategory.congr_hom (NatTrans.congr_app
    (ordinaryChainSimplex_map c ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ h) (op ⦋0⦌)) (ComposableArrows.mk₀ (path i j h))
  exact ⟨ordinaryChainSimplex c, isStrictTriangle_iff_exists_ordinaryChainSimplex.2 ⟨c, rfl⟩, rfl,
    rfl, rfl, heq_of_eq ((h 0 1 (by decide)).trans (map_const_zero _ f)),
    heq_of_eq ((h 1 2 (by decide)).trans (map_const_zero _ g))⟩

end HigherAlgebra.CoherentNerve
