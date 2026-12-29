module

public import HigherToposTheory.Chapter1.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# Low-dimensional simplices of the nerve of a simplicial category

Let `C` be a simplicial category. The file describes the simplices of dimension at most two of its
homotopy coherent nerve.

* A vertex is an object of `C`.
* An edge is given by two objects and a vertex of the mapping space between them.
* A triangle is given by three objects, vertices `f` and `g` of the mapping spaces for the two short
  edges, and an edge of the third mapping space whose target is the composite of `f` and `g`. The
  source of this edge belongs to the long edge of the triangle.

An `n`-simplex of the nerve is a simplicial functor from the thickening of `{0, ..., n}` to `C`. The
data are the values of this functor on the paths `{i, j}` and, for a triangle, on the inclusion of
the path `{0, 2}` into `{0, 1, 2}`. All mapping spaces of the thickening of `{0, 1}` are points or
empty. For `{0, 1, 2}` there is one further mapping space. It is a standard 1-simplex: a path from
`0` to `2` belongs to the vertex `1` if it contains `1`, and to the vertex `0` otherwise.

The equivalences `coherentNerveVertexEquiv` and `coherentNerveEdgeEquiv` of HigherToposTheory
describe vertices and edges too. They do not suffice here, because their definitions are not exposed
and the second one is only for edges with fixed endpoints.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace HigherAlgebra

namespace CoherentNerve

variable {C : SmallSimplicialCategory.{u}} {n : ℕ}

/-! ### The data of a simplex -/

/-- The path `{i, j}` as a morphism of the thickening. -/
abbrev path {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) :
    (⟨.up i⟩ : SimplicialThickening (ULift.{u} (Fin (n + 1)))) ⟶ ⟨.up j⟩ :=
  thickeningEndpointPath _ _ h

/-- The inclusion of the path `{0, 2}` into the path `{0, 1, 2}`. -/
abbrev step : path.{u} (n := 2) 0 2 (by decide) ⟶ path 0 1 (by decide) ≫ path 1 2 (by decide) :=
  InducedCategory.homMk (homOfLE (by rintro _ (rfl | rfl) <;>
    simp [path, SimplicialThickening.comp_I, thickeningEndpointPath]))

/-- The vertex with index `i` of a simplex of the nerve, as an object of `C`. -/
abbrev obj (s : (simplicialNerveFunctor.obj C) _⦋n⦌) (i : Fin (n + 1)) : C := s.obj ⟨.up i⟩

/-- The morphism between two vertices of a simplex of the nerve. -/
abbrev arrow (s : (simplicialNerveFunctor.obj C) _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) :
    (obj s i ⟶[SSet.{u}] obj s j) _⦋0⦌ :=
  (s.map _ _).app _ (ComposableArrows.mk₀ (path i j h))

/-- The edge of the mapping space from the first to the last vertex that belongs to a triangle. -/
abbrev filler (s : (simplicialNerveFunctor.obj C) _⦋2⦌) : (obj s 0 ⟶[SSet.{u}] obj s 2) _⦋1⦌ :=
  (s.map _ _).app _ (ComposableArrows.mk₁ step)

/-! ### Composition of simplices of mapping spaces -/

private abbrev Th (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 1)))

section

variable {C : Type u} [EnrichedCategory SSet.{u} C]

private abbrev cmp {X Y Z : C} {n : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{u}] Y).obj n)
    (g : (Y ⟶[SSet.{u}] Z).obj n) : (X ⟶[SSet.{u}] Z).obj n := (eComp SSet.{u} X Y Z).app n (f, g)

private abbrev idn (X : C) (n : SimplexCategoryᵒᵖ) : (X ⟶[SSet.{u}] X).obj n :=
  (eId SSet.{u} X).app n PUnit.unit

private theorem id_cmp {X Y : C} {n : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{u}] Y).obj n) :
    cmp (idn X n) f = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{u} X Y) n) f

private theorem cmp_id {X Y : C} {n : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{u}] Y).obj n) :
    cmp f (idn Y n) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{u} X Y) n) f

private theorem map_idn (X : C) {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n) :
    (X ⟶[SSet.{u}] X).map s (idn X m) = idn X n :=
  (NatTrans.naturality_apply (eId SSet.{u} X) s PUnit.unit).symm

private theorem map_cmp {X Y Z : C} {m n : SimplexCategoryᵒᵖ} (s : m ⟶ n)
    (f : (X ⟶[SSet.{u}] Y).obj m) (g : (Y ⟶[SSet.{u}] Z).obj m) :
    (X ⟶[SSet.{u}] Z).map s (cmp f g) =
      cmp ((X ⟶[SSet.{u}] Y).map s f) ((Y ⟶[SSet.{u}] Z).map s g) := by
  let p : ((X ⟶[SSet.{u}] Y) ⊗ (Y ⟶[SSet.{u}] Z)).obj m := (f, g)
  exact (NatTrans.naturality_apply (eComp SSet.{u} X Y Z) s p).symm

end

/-- The constant operator from `⦋0⦌` to itself acts as the identity on vertices. -/
theorem map_const_zero (K : SSet.{u}) (x : K _⦋0⦌) :
    K.map ((unop (op ⦋0⦌)).const ⦋0⦌ 0).op x = x := by
  have : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  exact (congrArg (fun a ↦ K.map (Quiver.Hom.op a) x) this).trans
    (Functor.map_id_apply K (op ⦋0⦌) x)

/-! ### Mapping spaces of the thickening -/

private abbrev pt (i : Fin 3) : Th.{u} 2 := ⟨⟨i⟩⟩

private instance isThin_hom {J : Type u} [LinearOrder J] (x y : SimplicialThickening J) :
    Quiver.IsThin (x ⟶ y) :=
  inferInstanceAs (Quiver.IsThin (SimplicialThickening.Path x.as y.as))

private theorem eq_of_forall_not_lt {J : Type u} [LinearOrder J] {x y : SimplicialThickening J}
    (h : ∀ k, x.as < k → ¬ k < y.as) (n : SimplexCategoryᵒᵖ) (p q : (nerve (x ⟶ y)).obj n) :
    p = q :=
  have : Subsingleton (SimplicialThickening.Path x.as y.as) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt h
  nerve.ext_of_isThin (C := x ⟶ y) (funext fun _ ↦
    Subsingleton.elim (α := SimplicialThickening.Path x.as y.as) _ _)

private theorem eq_idn {m : SimplexCategoryᵒᵖ} {x : Th.{u} n} (p : (nerve (x ⟶ x)).obj m) :
    p = idn (C := Th.{u} n) x m := eq_of_forall_not_lt (fun _ h h' ↦ lt_asymm h h') m _ _

private theorem le_of_simplex {i j : Fin (n + 1)} {m}
    (p : (nerve ((⟨.up i⟩ : Th.{u} n) ⟶ ⟨.up j⟩)).obj m) : i ≤ j := by
  have h : (⟨i⟩ : ULift.{u} (Fin (n + 1))) ≤ ⟨j⟩ := SimplicialThickening.Path.le (p.obj 0)
  exact h

open Classical in
/-- A path from `0` to `2` goes to `1` if it contains `1`, and to `0` otherwise. -/
private noncomputable def characteristicMap {n : SimplexCategoryᵒᵖ}
    (p : (nerve (pt.{u} 0 ⟶ pt 2)).obj n) : n.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
  { toFun k := if (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (p.obj k).I then 1 else 0
    monotone' a b h := by
      have hs : (p.obj a).I ⊆ (p.obj b).I := (p.map (homOfLE h)).1.1.1
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hs h1) h2
      · exact Fin.zero_le _
      · exact le_rfl }

private theorem notMem_source_step :
    (⟨1⟩ : ULift.{u} (Fin 3)) ∉ (path.{u} (n := 2) 0 2 (by decide)).I := by
  simp [thickeningEndpointPath, ULift.ext_iff]

private theorem mem_target_step (x : ULift.{u} (Fin 3)) :
    x ∈ (path.{u} (n := 2) 0 1 (by decide) ≫ path 1 2 (by decide)).I := by
  obtain ⟨x⟩ := x
  fin_cases x <;> simp [SimplicialThickening.comp_I, thickeningEndpointPath, ULift.ext_iff]

private theorem map_characteristicMap {n : SimplexCategoryᵒᵖ}
    (p : (nerve (pt.{u} 0 ⟶ pt 2)).obj n) :
    (nerve (pt.{u} 0 ⟶ pt 2)).map (characteristicMap p).op (ComposableArrows.mk₁ step) = p := by
  refine nerve.ext_of_isThin (C := pt.{u} 0 ⟶ pt 2) (funext fun k ↦ ?_)
  change (ComposableArrows.mk₁ step.{u}).obj ((characteristicMap p).toOrderHom k) = p.obj k
  by_cases h : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (p.obj k).I
  · have h1 : (characteristicMap p).toOrderHom k = 1 := ite_eq_left h
    rw [h1]
    change path.{u} (n := 2) 0 1 (by decide) ≫ path 1 2 (by decide) = p.obj k
    apply SimplicialThickening.Path.ext
    refine Set.ext fun x ↦ ⟨fun _ ↦ ?_, fun _ ↦ mem_target_step x⟩
    obtain ⟨x⟩ := x
    fin_cases x
    · exact (p.obj k).left
    · exact h
    · exact (p.obj k).right
  · have h1 : (characteristicMap p).toOrderHom k = 0 := ite_eq_right h
    rw [h1]
    change path.{u} (n := 2) 0 2 (by decide) = p.obj k
    apply SimplicialThickening.Path.ext
    refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
    · rintro (rfl | rfl)
      · exact (p.obj k).left
      · exact (p.obj k).right
    obtain ⟨x⟩ := x
    fin_cases x
    · exact Or.inl rfl
    · exact absurd hx h
    · exact Or.inr rfl

private theorem characteristicMap_eq {n : SimplexCategoryᵒᵖ} (p : (nerve (pt.{u} 0 ⟶ pt 2)).obj n)
    (a : n.unop ⟶ ⦋1⦌)
    (h : ∀ k, a.toOrderHom k = 1 ↔ (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (p.obj k).I) :
    characteristicMap p = a := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))
  by_cases h' : (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (p.obj k).I
  · exact (ite_eq_left h').trans ((h k).2 h').symm
  · refine (ite_eq_right h').trans ?_
    have := mt (h k).1 h'
    revert this
    generalize a.toOrderHom k = y
    fin_cases y <;> simp

/-! ### A simplex is determined by its data -/

private theorem map_idn_eq (s : EnrichedFunctor SSet.{u} (Th.{u} n) C) (x : Th.{u} n) (m) :
    (s.map x x).app m (idn x m) = idn (s.obj x) m :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (s.map_id x) m) PUnit.unit

private theorem map_cmp_eq (s : EnrichedFunctor SSet.{u} (Th.{u} n) C) {x y z : Th.{u} n} {m}
    (p : (x ⟶[SSet.{u}] y).obj m) (q : (y ⟶[SSet.{u}] z).obj m) :
    (s.map x z).app m (cmp p q) = cmp ((s.map x y).app m p) ((s.map y z).app m q) := by
  let a : ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)).obj m := (p, q)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (s.map_comp x y z) m) a

/-- If there is no vertex between `i` and `j`, then a simplex of the nerve sends all simplices of
the mapping space from `i` to `j` to degenerate simplices on the morphism `arrow s i j h`. -/
theorem map_app_eq_arrow (s : (simplicialNerveFunctor.obj C) _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j)
    (h' : ∀ k, i < k → ¬ k < j) {m : SimplexCategoryᵒᵖ}
    (p : (nerve ((⟨.up i⟩ : SimplicialThickening (ULift.{u} (Fin (n + 1)))) ⟶ ⟨.up j⟩)).obj m) :
    (s.map ⟨.up i⟩ ⟨.up j⟩).app m p =
      (obj s i ⟶[SSet.{u}] obj s j).map (m.unop.const ⦋0⦌ 0).op (arrow s i j h) := by
  have hp : p = (nerve ((⟨.up i⟩ : Th.{u} n) ⟶ ⟨.up j⟩)).map (m.unop.const ⦋0⦌ 0).op
      (ComposableArrows.mk₀ (path i j h)) :=
    eq_of_forall_not_lt (fun k h₁ h₂ ↦ h' k.down h₁ h₂) m _ _
  refine (congrArg _ hp).trans ?_
  exact NatTrans.naturality_apply (s.map ⟨.up i⟩ ⟨.up j⟩) (m.unop.const ⦋0⦌ 0).op _

private theorem map_app_eq_filler (s : (simplicialNerveFunctor.obj C) _⦋2⦌) {m}
    (p : (nerve (pt.{u} 0 ⟶ pt 2)).obj m) : (s.map (pt 0) (pt 2)).app m p =
      (obj s 0 ⟶[SSet.{u}] obj s 2).map (characteristicMap p).op (filler s) := by
  refine (congrArg _ (map_characteristicMap p).symm).trans ?_
  exact NatTrans.naturality_apply (s.map (pt 0) (pt 2)) (characteristicMap p).op _

/-- The target of the edge `filler s` is the composite of the two short edges. -/
private theorem δ_zero_filler (s : (simplicialNerveFunctor.obj C) _⦋2⦌) :
    (obj s 0 ⟶[SSet.{u}] obj s 2).δ 0 (filler s) = (eComp SSet.{u} _ _ _).app (op ⦋0⦌)
      (arrow s 0 1 (by decide), arrow s 1 2 (by decide)) := by
  refine (NatTrans.naturality_apply (s.map (pt 0) (pt 2)) (SimplexCategory.δ 0).op _).symm.trans ?_
  refine Eq.trans ?_ (map_cmp_eq s (x := pt 0) (y := pt 1) (z := pt 2) _ _)
  exact congrArg _ (nerve.ext_of_isThin (C := pt.{u} 0 ⟶ pt 2) (funext fun k ↦ by
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl))

/-- The source of the edge `filler s` is the long edge of the triangle. -/
theorem δ_one_filler (s : (simplicialNerveFunctor.obj C) _⦋2⦌) :
    (obj s 0 ⟶[SSet.{u}] obj s 2).δ 1 (filler s) = arrow s 0 2 (by decide) := by
  refine (NatTrans.naturality_apply (s.map (pt 0) (pt 2)) (SimplexCategory.δ 1).op _).symm.trans ?_
  exact congrArg _ (nerve.ext_of_isThin (C := pt.{u} 0 ⟶ pt 2) (funext fun k ↦ by
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl))

private theorem ext_of_lt {s t : (simplicialNerveFunctor.obj C) _⦋n⦌} (h : obj s = obj t)
    (h' : ∀ i j m p, i < j → (s.map (⟨.up i⟩ : Th.{u} n) ⟨.up j⟩).app m p ≍
      (t.map ⟨.up i⟩ ⟨.up j⟩).app m p) : s = t := by
  obtain ⟨o, s, si, sc⟩ := s
  obtain ⟨o', t, ti, tc⟩ := t
  obtain rfl : o = o' := funext fun ⟨⟨i⟩⟩ ↦ congrFun h i
  have : s = t := by
    funext ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    rcases (le_of_simplex p).eq_or_lt with rfl | hij
    · rw [eq_idn p]
      exact (map_idn_eq ⟨o, s, si, sc⟩ _ m).trans (map_idn_eq ⟨o, t, ti, tc⟩ _ m).symm
    · exact eq_of_heq (h' i j m p hij)
  subst this
  rfl

private theorem map_heq {A B A' B' : C} (hA : A = A') (hB : B = B') {m k : SimplexCategoryᵒᵖ}
    (a : m ⟶ k) {x : (A ⟶[SSet.{u}] B).obj m} {y : (A' ⟶[SSet.{u}] B').obj m} (h : x ≍ y) :
    (A ⟶[SSet.{u}] B).map a x ≍ (A' ⟶[SSet.{u}] B').map a y := by
  subst hA hB h
  rfl

/-- Two vertices of the nerve are equal if their objects are equal. -/
private theorem ext_zero {s t : (simplicialNerveFunctor.obj C) _⦋0⦌} (h : obj s 0 = obj t 0) :
    s = t :=
  ext_of_lt (funext fun i ↦ by obtain rfl := Subsingleton.elim (α := Fin 1) i 0; exact h)
    fun i j _ _ hij ↦ absurd (Subsingleton.elim (α := Fin 1) i j) hij.ne

/-- Two edges of the nerve are equal if their objects and morphisms are equal. -/
theorem ext_one {s t : (simplicialNerveFunctor.obj C) _⦋1⦌} (h : obj s = obj t)
    (h01 : arrow s 0 1 (by decide) ≍ arrow t 0 1 (by decide)) : s = t := by
  refine ext_of_lt h fun i j m p hij ↦ ?_
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
    clear p
    decide +revert
  rw [map_app_eq_arrow s (by decide) (by decide) p, map_app_eq_arrow t (by decide) (by decide) p]
  exact map_heq (congrFun h 0) (congrFun h 1) _ h01

/-- Two triangles of the nerve are equal if their objects, their short edges and the edges `filler`
are equal. -/
private theorem ext_two {s t : (simplicialNerveFunctor.obj C) _⦋2⦌} (h : obj s = obj t)
    (h01 : arrow s 0 1 (by decide) ≍ arrow t 0 1 (by decide))
    (h12 : arrow s 1 2 (by decide) ≍ arrow t 1 2 (by decide)) (hf : filler s ≍ filler t) :
    s = t := by
  refine ext_of_lt h fun i j m p hij ↦ ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by
    clear p
    decide +revert
  · rw [map_app_eq_arrow s (by decide) (by decide) p,
      map_app_eq_arrow t (by decide) (by decide) p]
    exact map_heq (congrFun h 0) (congrFun h 1) _ h01
  · rw [map_app_eq_arrow s (by decide) (by decide) p,
      map_app_eq_arrow t (by decide) (by decide) p]
    exact map_heq (congrFun h 1) (congrFun h 2) _ h12
  · rw [map_app_eq_filler s p, map_app_eq_filler t p]
    exact map_heq (congrFun h 0) (congrFun h 2) _ hf

/-! ### Construction of simplices -/

section

variable (o : Fin 3 → C) (f : (o 0 ⟶[SSet.{u}] o 1) _⦋0⦌) (g : (o 1 ⟶[SSet.{u}] o 2) _⦋0⦌)
  (t : (o 0 ⟶[SSet.{u}] o 2) _⦋1⦌)

private noncomputable def fromEmpty {i j : Fin 3} (h : j < i) (K : SSet.{u}) :
    nerve (pt.{u} i ⟶ pt j) ⟶ K :=
  (simplicialThickening_isInitial_of_lt (pt.{u} i) (pt j) h).to K

private noncomputable def triangleMap (i j : Fin 3) :
    nerve (pt.{u} i ⟶ pt j) ⟶ (o i ⟶[SSet.{u}] o j) :=
  match i, j with
  | 0, 0 => SSet.const (idn (o 0) _)
  | 1, 1 => SSet.const (idn (o 1) _)
  | 2, 2 => SSet.const (idn (o 2) _)
  | 0, 1 => SSet.const f
  | 1, 2 => SSet.const g
  | 0, 2 => { app n := ↾fun p ↦ (o 0 ⟶[SSet.{u}] o 2).map (characteristicMap p).op t
              naturality _ _ s := ConcreteCategory.hom_ext _ _ fun p ↦
                Functor.map_comp_apply (o 0 ⟶[SSet.{u}] o 2) (characteristicMap p).op s t }
  | 1, 0 => fromEmpty (by decide) _
  | 2, 0 => fromEmpty (by decide) _
  | 2, 1 => fromEmpty (by decide) _

private theorem triangleMap_self (i : Fin 3) (n) (p : (nerve (pt.{u} i ⟶ pt i)).obj n) :
    (triangleMap o f g t i i).app n p = idn (o i) n := by
  fin_cases i <;> exact map_idn _ _

private theorem triangleMap_cmp (ht : (o 0 ⟶[SSet.{u}] o 2).δ 0 t = cmp f g) (i j k : Fin 3) (n)
    (p : (pt.{u} i ⟶[SSet.{u}] pt j).obj n) (q : (pt.{u} j ⟶[SSet.{u}] pt k).obj n) :
    (triangleMap o f g t i k).app n (cmp p q) =
      cmp ((triangleMap o f g t i j).app n p) ((triangleMap o f g t j k).app n q) := by
  have hij : i ≤ j := le_of_simplex p
  have hjk : j ≤ k := le_of_simplex q
  by_cases h1 : i = j
  · subst h1
    rw [triangleMap_self, id_cmp, show p = _ from eq_idn p, id_cmp]
  by_cases h2 : j = k
  · subst h2
    rw [triangleMap_self, cmp_id, show q = _ from eq_idn q, cmp_id]
  obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ k = 2 := by omega
  have hc : characteristicMap (cmp p q) = n.unop.const ⦋1⦌ 1 := by
    refine characteristicMap_eq _ _ fun k ↦ ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    exact Or.inl (SimplicialThickening.Path.right (p.obj k))
  change (o 0 ⟶[SSet.{u}] o 2).map (characteristicMap (cmp p q)).op t =
    cmp ((o 0 ⟶[SSet.{u}] o 1).map (n.unop.const ⦋0⦌ 0).op f)
      ((o 1 ⟶[SSet.{u}] o 2).map (n.unop.const ⦋0⦌ 0).op g)
  rw [hc, ← map_cmp, ← ht]
  refine Eq.trans ?_ (Functor.map_comp_apply (o 0 ⟶[SSet.{u}] o 2) (SimplexCategory.δ 0).op
    (n.unop.const ⦋0⦌ 0).op t)
  congr 2

private noncomputable def triangle (ht : (o 0 ⟶[SSet.{u}] o 2).δ 0 t = cmp f g) :
    (simplicialNerveFunctor.obj C) _⦋2⦌ :=
  show EnrichedFunctor SSet.{u} (Th.{u} 2) C from
  { obj x := o x.as.down
    map x y := triangleMap o f g t x.as.down y.as.down
    map_id x := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      triangleMap_self o f g t x.as.down n _)
    map_comp x y z := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      triangleMap_cmp o f g t ht x.as.down y.as.down z.as.down n p.1 p.2) }

private theorem triangle_filler (ht : (o 0 ⟶[SSet.{u}] o 2).δ 0 t = cmp f g) :
    filler (triangle o f g t ht) = t := by
  have : characteristicMap (n := op ⦋1⦌) (ComposableArrows.mk₁ step.{u}) = 𝟙 _ := by
    refine characteristicMap_eq _ _ fun k ↦ ?_
    change k = 1 ↔ _
    fin_cases k
    · exact iff_of_false (by decide) notMem_source_step
    · exact iff_of_true rfl (mem_target_step _)
  exact (congrArg (fun a ↦ (o 0 ⟶[SSet.{u}] o 2).map (Quiver.Hom.op a) t) this).trans
    (Functor.map_id_apply (o 0 ⟶[SSet.{u}] o 2) (op ⦋1⦌) t)

end

/-- Every edge of a mapping space whose target is a composite of `f` and `g` comes from a triangle
of the nerve with short edges `f` and `g`. -/
theorem exists_triangle {A B D : C} (f : (A ⟶[SSet.{u}] B) _⦋0⦌) (g : (B ⟶[SSet.{u}] D) _⦋0⦌)
    (t : (A ⟶[SSet.{u}] D) _⦋1⦌)
    (ht : (A ⟶[SSet.{u}] D).δ 0 t = (eComp SSet.{u} A B D).app (op ⦋0⦌) (f, g)) :
    ∃ s : (simplicialNerveFunctor.obj C) _⦋2⦌,
      (⟨obj s 0, obj s 1, obj s 2, arrow s 0 1 (by decide), arrow s 1 2 (by decide), filler s⟩ :
        Σ A B D : C, (A ⟶[SSet.{u}] B) _⦋0⦌ × (B ⟶[SSet.{u}] D) _⦋0⦌ × (A ⟶[SSet.{u}] D) _⦋1⦌) =
      ⟨A, B, D, f, g, t⟩ := by
  let o : Fin 3 → C := ![A, B, D]
  refine ⟨triangle o f g t ht, ?_⟩
  have h1 : arrow (triangle o f g t ht) 0 1 (by decide) = f := map_const_zero _ f
  have h2 : arrow (triangle o f g t ht) 1 2 (by decide) = g := map_const_zero _ g
  have h3 := triangle_filler o f g t ht
  exact congrArg (fun x : (A ⟶[SSet.{u}] B) _⦋0⦌ × (B ⟶[SSet.{u}] D) _⦋0⦌ ×
    (A ⟶[SSet.{u}] D) _⦋1⦌ ↦ (⟨A, B, D, x⟩ : Σ A B D : C, (A ⟶[SSet.{u}] B) _⦋0⦌ ×
      (B ⟶[SSet.{u}] D) _⦋0⦌ × (A ⟶[SSet.{u}] D) _⦋1⦌)) (Prod.ext h1 (Prod.ext h2 h3))

/-- Every vertex of a mapping space comes from an edge of the nerve. -/
private theorem exists_edge {A B : C} (f : (A ⟶[SSet.{u}] B) _⦋0⦌) :
    ∃ s : (simplicialNerveFunctor.obj C) _⦋1⦌,
      (⟨obj s 0, obj s 1, arrow s 0 1 (by decide)⟩ : Σ A B : C, (A ⟶[SSet.{u}] B) _⦋0⦌) =
        ⟨A, B, f⟩ := by
  have ht : (A ⟶[SSet.{u}] B).δ 0 ((A ⟶[SSet.{u}] B).σ 0 f) = cmp f (idn B _) := by
    rw [cmp_id]
    exact ConcreteCategory.congr_hom ((A ⟶[SSet.{u}] B).δ_comp_σ_self (i := 0)) f
  obtain ⟨s, hs⟩ := exists_triangle f (idn B _) _ ht
  have h : (⟨obj s 0, obj s 1, arrow s 0 1 (by decide)⟩ : Σ A B : C, (A ⟶[SSet.{u}] B) _⦋0⦌) =
      ⟨A, B, f⟩ := congrArg (fun x : Σ A B D : C, (A ⟶[SSet.{u}] B) _⦋0⦌ ×
        (B ⟶[SSet.{u}] D) _⦋0⦌ × (A ⟶[SSet.{u}] D) _⦋1⦌ ↦
          (⟨x.1, x.2.1, x.2.2.2.1⟩ : Σ A B : C, (A ⟶[SSet.{u}] B) _⦋0⦌)) hs
  let i : EnrichedFunctor SSet.{u} (Th.{u} 1) (Th.{u} 2) :=
    SimplicialThickening.functor (J := ULift.{u} (Fin 2)) (K := ULift.{u} (Fin 3))
      ⟨fun i ↦ ULift.up i.down.castSucc, fun _ _ h ↦ h⟩
  refine ⟨show EnrichedFunctor SSet.{u} (Th.{u} 1) C from i.comp SSet.{u} s, Eq.trans ?_ h⟩
  refine congrArg (fun f ↦ (⟨obj s 0, obj s 1, f⟩ : Σ A B : C, (A ⟶[SSet.{u}] B) _⦋0⦌)) ?_
  exact (map_app_eq_arrow s (i := 0) (j := 1) (by decide) (by decide)
    ((i.map ⟨.up 0⟩ ⟨.up 1⟩).app (op ⦋0⦌) (ComposableArrows.mk₀ (path 0 1 (by decide))))).trans
      (map_const_zero _ _)

/-- Every object of `C` comes from a vertex of the nerve. -/
private theorem exists_vertex (A : C) : ∃ s : (simplicialNerveFunctor.obj C) _⦋0⦌, obj s 0 = A := by
  let F : EnrichedFunctor SSet.{u} (Th.{u} 0) C :=
    { obj _ := A
      map _ _ := SSet.const (idn A _)
      map_id _ := NatTrans.ext (funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ map_idn _ _)
      map_comp _ _ _ := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        refine (map_idn A (n.unop.const ⦋0⦌ 0).op).trans ?_
        refine (id_cmp _).symm.trans ?_
        exact congrArg₂ cmp (map_idn _ _).symm (map_idn _ _).symm) }
  exact ⟨F, rfl⟩

/-! ### The description of low-dimensional simplices -/

variable (C)

/-- The vertices of the nerve are the objects of `C`. -/
theorem bijective_vertex :
    Function.Bijective fun s : (simplicialNerveFunctor.obj C) _⦋0⦌ ↦ obj s 0 :=
  ⟨fun _ _ ↦ ext_zero, exists_vertex⟩

private theorem sigma_heq₂ {α : Type*} {P : α → α → Type*} {a b a' b' : α} {f : P a b}
    {f' : P a' b'} (h : (⟨a, b, f⟩ : Σ a b, P a b) = ⟨a', b', f'⟩) :
    a = a' ∧ b = b' ∧ f ≍ f' := by
  cases h
  exact ⟨rfl, rfl, .rfl⟩

private theorem sigma_heq₃ {α : Type*} {P Q R : α → α → Type*} {a b d a' b' d' : α} {f : P a b}
    {g : Q b d} {t : R a d} {f' : P a' b'} {g' : Q b' d'} {t' : R a' d'}
    (h : (⟨a, b, d, f, g, t⟩ : Σ a b d, P a b × Q b d × R a d) = ⟨a', b', d', f', g', t'⟩) :
    a = a' ∧ b = b' ∧ d = d' ∧ f ≍ f' ∧ g ≍ g' ∧ t ≍ t' := by
  cases h
  exact ⟨rfl, rfl, rfl, .rfl, .rfl, .rfl⟩

/-- The edges of the nerve are the vertices of the mapping spaces of `C`. -/
theorem bijective_edge :
    Function.Bijective fun s : (simplicialNerveFunctor.obj C) _⦋1⦌ ↦
      (⟨obj s 0, obj s 1, arrow s 0 1 (by decide)⟩ : Σ A B : C, (A ⟶[SSet.{u}] B) _⦋0⦌) := by
  refine ⟨fun s t h ↦ ?_, fun ⟨_, _, f⟩ ↦ exists_edge f⟩
  obtain ⟨h0, h1, h2⟩ := sigma_heq₂ (P := fun A B : C ↦ (A ⟶[SSet.{u}] B) _⦋0⦌) h
  refine ext_one (funext fun i ↦ ?_) h2
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    clear h h0 h1 h2
    decide +revert
  exacts [h0, h1]

/-- The triangles of the nerve are determined by their vertices, their short edges and the edge
`filler` of the third mapping space. -/
theorem injective_triangle :
    Function.Injective fun s : (simplicialNerveFunctor.obj C) _⦋2⦌ ↦
      (⟨obj s 0, obj s 1, obj s 2, arrow s 0 1 (by decide), arrow s 1 2 (by decide), filler s⟩ :
        Σ A B D : C, (A ⟶[SSet.{u}] B) _⦋0⦌ × (B ⟶[SSet.{u}] D) _⦋0⦌ ×
          (A ⟶[SSet.{u}] D) _⦋1⦌) := by
  intro s t h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sigma_heq₃ (P := fun A B : C ↦ (A ⟶[SSet.{u}] B) _⦋0⦌)
    (Q := fun A B : C ↦ (A ⟶[SSet.{u}] B) _⦋0⦌) (R := fun A B : C ↦ (A ⟶[SSet.{u}] B) _⦋1⦌) h
  refine ext_two (funext fun i ↦ ?_) h3 h4 h5
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
    clear h h0 h1 h2 h3 h4 h5
    decide +revert
  exacts [h0, h1, h2]

variable {C}

/-- Two short edges `f` and `g` and an edge `t` of the third mapping space belong to a triangle of
the nerve if and only if the target of `t` is the composite of `f` and `g`. -/
theorem mem_range_triangle_iff {A B D : C} (f : (A ⟶[SSet.{u}] B) _⦋0⦌)
    (g : (B ⟶[SSet.{u}] D) _⦋0⦌) (t : (A ⟶[SSet.{u}] D) _⦋1⦌) :
    (⟨A, B, D, f, g, t⟩ : Σ A B D : C, (A ⟶[SSet.{u}] B) _⦋0⦌ × (B ⟶[SSet.{u}] D) _⦋0⦌ ×
        (A ⟶[SSet.{u}] D) _⦋1⦌) ∈
      Set.range (fun s : (simplicialNerveFunctor.obj C) _⦋2⦌ ↦
        (⟨obj s 0, obj s 1, obj s 2, arrow s 0 1 (by decide), arrow s 1 2 (by decide),
          filler s⟩ : Σ A B D : C, (A ⟶[SSet.{u}] B) _⦋0⦌ × (B ⟶[SSet.{u}] D) _⦋0⦌ ×
            (A ⟶[SSet.{u}] D) _⦋1⦌)) ↔
      (A ⟶[SSet.{u}] D).δ 0 t = (eComp SSet.{u} A B D).app (op ⦋0⦌) (f, g) := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, exists_triangle f g t⟩
  have h (x : Σ A B D : C, (A ⟶[SSet.{u}] B) _⦋0⦌ × (B ⟶[SSet.{u}] D) _⦋0⦌ ×
      (A ⟶[SSet.{u}] D) _⦋1⦌) (hx : x = ⟨obj s 0, obj s 1, obj s 2, arrow s 0 1 (by decide),
        arrow s 1 2 (by decide), filler s⟩) : (x.1 ⟶[SSet.{u}] x.2.2.1).δ 0 x.2.2.2.2.2 =
      (eComp SSet.{u} x.1 x.2.1 x.2.2.1).app (op ⦋0⦌) (x.2.2.2.1, x.2.2.2.2.1) := by
    subst hx
    exact δ_zero_filler s
  exact h _ hs.symm

end CoherentNerve

end HigherAlgebra
