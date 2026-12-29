module

public import HigherAlgebra.DGCategory.HomotopyCategory
public import HigherAlgebra.DGCategory.Nerve.LowSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# The homotopy category of the differential graded nerve

Let `D` be a differential graded category with objects `C`. Suppose that `C` is a category whose
morphisms are identified with the classes of cycles of degree `0` modulo boundaries, compatibly
with identities and composites. We prove that `C` is isomorphic to the homotopy category of every
model `M` of the differential graded nerve.

A cycle `f` gives an edge `M.ofCycle f` of the nerve. The triangles of the nerve show that
composites of cycles go to composites, up to a boundary, and that two cycles with the same class
give the same morphism. This defines a functor from `C` to the homotopy category of `M`. In the
other direction, an edge goes to the class of its cycle. The two functors are inverse to each other
because every edge is given by its cycle.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe w v u

namespace HigherAlgebra.DGCategory

variable {k : Type u} [CommRing k] {C : Type w} {D : DGCategory.{w, v} k C}

/-- The class of a cycle of degree `0` modulo boundaries. -/
abbrev homotopyClass {X Y : C} (f : D.zeroCycles X Y) : D.HomotopyHom X Y :=
  Submodule.Quotient.mk f

/-- Functors are equal if they agree on arrows. -/
private theorem functor_ext_arrow {A : Type*} [Category* A] {B : Type*} [Category* B] {F G : A ⥤ B}
    (h : ∀ (X Y : A) (f : X ⟶ Y), Arrow.mk (F.map f) = Arrow.mk (G.map f)) : F = G := by
  have h1 : ∀ X, F.obj X = G.obj X := fun X => congrArg (fun a => a.left) (h X X (𝟙 X))
  refine CategoryTheory.Functor.ext h1 fun X Y f => ?_
  obtain ⟨_, _, h2⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h X Y f)
  exact h2

private theorem sigma_injective {X Y : C} {f g : (D.Map X Y).X 0}
    (h : (⟨X, Y, f⟩ : Σ X Y : C, (D.Map X Y).X 0) = ⟨X, Y, g⟩) : f = g := by
  simpa using h

namespace NerveModel

variable (M : D.NerveModel)

/-- The vertex of an object. -/
noncomputable def ofObject (X : C) : M.toSSet _⦋0⦌ :=
  (M.vertex_bijective.2 X).choose

/-- The object of the vertex of `X` is `X`. -/
theorem vertex_ofObject (X : C) : M.vertex (M.ofObject X) = X :=
  (M.vertex_bijective.2 X).choose_spec

/-- Every vertex is the vertex of its object. -/
theorem ofObject_vertex (s : M.toSSet _⦋0⦌) : M.ofObject (M.vertex s) = s :=
  M.vertex_bijective.1 (M.vertex_ofObject _)

/-- Every cycle of degree `0` comes from an edge. -/
theorem exists_edge_eq_cycle {X Y : C} (f : D.zeroCycles X Y) :
    ∃ s, M.edge s = ⟨X, Y, f.1⟩ :=
  (M.exists_edge_eq_iff X Y f.1).2 f.2

/-- The edge of a cycle of degree `0`. -/
noncomputable def ofCycle {X Y : C} (f : D.zeroCycles X Y) :
    M.toSSet.Edge (M.ofObject X) (M.ofObject Y) :=
  SSet.Edge.mk (M.exists_edge_eq_cycle f).choose
    (M.vertex_bijective.1 ((M.vertex_δ_of_edge_eq _ _ _ _
      (M.exists_edge_eq_cycle f).choose_spec).1.trans (M.vertex_ofObject X).symm))
    (M.vertex_bijective.1 ((M.vertex_δ_of_edge_eq _ _ _ _
      (M.exists_edge_eq_cycle f).choose_spec).2.trans (M.vertex_ofObject Y).symm))

/-- The data of the edge of a cycle. -/
theorem edge_ofCycle {X Y : C} (f : D.zeroCycles X Y) :
    M.edge (M.ofCycle f).edge = ⟨X, Y, f.1⟩ :=
  (M.exists_edge_eq_cycle f).choose_spec

variable {M}

/-- The ends of an edge are the objects of its data. -/
theorem vertex_of_edge_eq {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) {X Y : C}
    {f : (D.Map X Y).X 0} (h : M.edge E.edge = ⟨X, Y, f⟩) : M.vertex s = X ∧ M.vertex t = Y := by
  have := M.vertex_δ_of_edge_eq _ _ _ _ h
  rwa [E.src_eq, E.tgt_eq] at this

/-- An edge with the data of a cycle `f` gives the same arrow of the homotopy category as
`M.ofCycle f`. -/
theorem arrowMk_homMk_ofCycle {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) {X Y : C}
    (f : D.zeroCycles X Y) (h : M.edge E.edge = ⟨X, Y, f.1⟩) :
    Arrow.mk (SSet.HomotopyCategory.homMk (M.ofCycle f)) =
      Arrow.mk (SSet.HomotopyCategory.homMk E) := by
  obtain ⟨h1, h2⟩ := vertex_of_edge_eq E h
  obtain rfl : s = M.ofObject X := M.vertex_bijective.1 (h1.trans (M.vertex_ofObject X).symm)
  obtain rfl : t = M.ofObject Y := M.vertex_bijective.1 (h2.trans (M.vertex_ofObject Y).symm)
  congr 2
  exact SSet.Edge.ext (M.edge_injective ((M.edge_ofCycle f).trans h.symm))

/-- If the composite of `g` and `f` is homologous to `h`, then the morphism of `h` is the composite
of the morphisms of `f` and `g`. -/
theorem homMk_ofCycle_comp {X Y Z : C} (f : D.zeroCycles X Y) (g : D.zeroCycles Y Z)
    (h : D.zeroCycles X Z) (e : homotopyClass (compCycles g f) = homotopyClass h) :
    SSet.HomotopyCategory.homMk (M.ofCycle f) ≫ SSet.HomotopyCategory.homMk (M.ofCycle g) =
      SSet.HomotopyCategory.homMk (M.ofCycle h) := by
  obtain ⟨z, hz⟩ := (homotopyClass_eq_iff _ _).1 e
  obtain ⟨s, hs⟩ := (M.exists_triangle_eq_iff X Y Z f.1 g.1 h.1 z).2 ⟨f.2, g.2, h.2, hz⟩
  obtain ⟨h1, h2, h3⟩ := M.edge_δ_of_triangle_eq _ _ _ _ _ _ _ _ hs
  exact SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk s
    (M.edge_injective (h1.trans (M.edge_ofCycle f).symm))
    (M.edge_injective (h2.trans (M.edge_ofCycle g).symm))
    (M.edge_injective (h3.trans (M.edge_ofCycle h).symm)))

/-- The morphism of the identity cycle is the identity. -/
theorem homMk_ofCycle_oneCycle (X : C) :
    SSet.HomotopyCategory.homMk (M.ofCycle (D.oneCycle X)) = 𝟙 _ := by
  rw [← SSet.HomotopyCategory.homMk_id]
  congr 1
  refine SSet.Edge.ext (M.edge_injective ((M.edge_ofCycle _).trans ?_))
  rw [SSet.Edge.id_edge, M.edge_σ, vertex_ofObject]
  rfl

/-- Cycles with the same class give the same morphism of the homotopy category. -/
theorem homMk_ofCycle_congr {X Y : C} (f g : D.zeroCycles X Y)
    (h : homotopyClass f = homotopyClass g) :
    SSet.HomotopyCategory.homMk (M.ofCycle f) = SSet.HomotopyCategory.homMk (M.ofCycle g) := by
  have a := homMk_ofCycle_comp (M := M) (D.oneCycle X) f g (by
    rwa [show compCycles f (D.oneCycle X) = f from Subtype.ext (D.comp_one f.1)])
  rwa [homMk_ofCycle_oneCycle, Category.id_comp] at a

/-- The element of an edge is a cycle between the objects of its ends. -/
theorem exists_cycle {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) :
    ∃ f : D.zeroCycles (M.vertex s) (M.vertex t),
      M.edge E.edge = ⟨M.vertex s, M.vertex t, f.1⟩ := by
  rcases h : M.edge E.edge with ⟨X, Y, f⟩
  obtain ⟨rfl, rfl⟩ := vertex_of_edge_eq E h
  exact ⟨⟨f, (M.exists_edge_eq_iff _ _ f).1 ⟨_, h⟩⟩, rfl⟩

/-- The cycle of an edge. -/
noncomputable def cycle {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) :
    D.zeroCycles (M.vertex s) (M.vertex t) :=
  (exists_cycle E).choose

/-- The data of an edge in terms of its cycle. -/
theorem edge_eq_cycle {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) :
    M.edge E.edge = ⟨M.vertex s, M.vertex t, (cycle E).1⟩ :=
  (exists_cycle E).choose_spec

/-- The cycle of a degenerate edge is the identity. -/
theorem cycle_id (s : M.toSSet _⦋0⦌) : cycle (SSet.Edge.id s) = D.oneCycle (M.vertex s) :=
  Subtype.ext (sigma_injective ((edge_eq_cycle (SSet.Edge.id s)).symm.trans (M.edge_σ s)))

/-- A triangle of the nerve gives a composite of classes of cycles. -/
theorem homotopyClass_cycle_comp {s₀ s₁ s₂ : M.toSSet _⦋0⦌} {E₀ : M.toSSet.Edge s₀ s₁}
    {E₁ : M.toSSet.Edge s₁ s₂} {E₂ : M.toSSet.Edge s₀ s₂} (T : SSet.Edge.CompStruct E₀ E₁ E₂) :
    homotopyClass (compCycles (cycle E₁) (cycle E₀)) = homotopyClass (cycle E₂) := by
  rcases hs : M.triangle T.simplex with ⟨X, Y, Z, f, g, h, z⟩
  obtain ⟨k1, k2, k3⟩ := M.edge_δ_of_triangle_eq _ _ _ _ _ _ _ _ hs
  obtain ⟨k4, k5, k6, k7⟩ := (M.exists_triangle_eq_iff X Y Z f g h z).1 ⟨_, hs⟩
  rw [T.d₂] at k1; rw [T.d₀] at k2; rw [T.d₁] at k3
  obtain ⟨rfl, rfl⟩ := vertex_of_edge_eq _ k1
  obtain ⟨-, rfl⟩ := vertex_of_edge_eq _ k2
  rw [edge_eq_cycle] at k1 k2 k3
  have l1 := sigma_injective k1; have l2 := sigma_injective k2; have l3 := sigma_injective k3
  subst l1 l2 l3
  exact (homotopyClass_eq_iff _ _).2 ⟨z, k7⟩

variable [Category.{v} C] (ε : ∀ {X Y : C}, D.HomotopyHom X Y ≃ (X ⟶ Y))
  (hone : ∀ X : C, ε (homotopyClass (D.oneCycle X)) = 𝟙 X)
  (hcomp : ∀ (X Y Z : C) (f : D.zeroCycles X Y) (g : D.zeroCycles Y Z),
    ε (homotopyClass (compCycles g f)) = ε (homotopyClass f) ≫ ε (homotopyClass g))

/-- A triangle of the nerve gives a composite in the category `C`. -/
theorem map_cycle_comp (hcomp : ∀ (X Y Z : C) (f : D.zeroCycles X Y)
      (g : D.zeroCycles Y Z),
      ε (homotopyClass (compCycles g f)) = ε (homotopyClass f) ≫ ε (homotopyClass g))
    {s₀ s₁ s₂ : M.toSSet _⦋0⦌} {E₀ : M.toSSet.Edge s₀ s₁} {E₁ : M.toSSet.Edge s₁ s₂}
    {E₂ : M.toSSet.Edge s₀ s₂} (T : SSet.Edge.CompStruct E₀ E₁ E₂) :
    ε (homotopyClass (cycle E₀)) ≫ ε (homotopyClass (cycle E₁)) =
      ε (homotopyClass (cycle E₂)) :=
  (hcomp _ _ _ _ _).symm.trans (congrArg ε (homotopyClass_cycle_comp T))

variable (M)

/-- The functor from the homotopy category of the nerve that sends an edge to the class of its
cycle. -/
noncomputable def fromHomotopyCategory : M.toSSet.HomotopyCategory ⥤ C :=
  SSet.Truncated.HomotopyCategory.lift (V := (SSet.truncation 2).obj M.toSSet)
    (fun s => M.vertex s)
    (fun {_ _} E => ε (homotopyClass (cycle (SSet.Edge.ofTruncated E))))
    (fun s => (congrArg (fun f => ε (homotopyClass f)) (cycle_id s)).trans (hone _))
    (fun {_ _ _ E₀ E₁ E₂} T => map_cycle_comp ε hcomp (SSet.Edge.CompStruct.ofTruncated
      (e₀₁ := SSet.Edge.ofTruncated E₀) (e₁₂ := SSet.Edge.ofTruncated E₁)
      (e₀₂ := SSet.Edge.ofTruncated E₂) T))

/-- The functor `M.fromHomotopyCategory` sends the class of an edge with the cycle `f` to the class
of `f`. -/
theorem arrowMk_fromHomotopyCategory_map {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) {X Y : C}
    (f : D.zeroCycles X Y) (h : M.edge E.edge = ⟨X, Y, f.1⟩) :
    Arrow.mk ((M.fromHomotopyCategory ε hone hcomp).map (SSet.HomotopyCategory.homMk E)) =
      Arrow.mk (ε (homotopyClass f)) := by
  obtain ⟨rfl, rfl⟩ := vertex_of_edge_eq E h
  obtain rfl : f = cycle E := Subtype.ext (sigma_injective (h.symm.trans (edge_eq_cycle E)))
  refine congrArg Arrow.mk ?_
  unfold fromHomotopyCategory
  apply SSet.Truncated.HomotopyCategory.lift_map_homMk
  intro _ _ _ E₀ E₁ E₂ T
  exact map_cycle_comp ε hcomp (E₀ := SSet.Edge.ofTruncated E₀)
    (E₁ := SSet.Edge.ofTruncated E₁) (E₂ := SSet.Edge.ofTruncated E₂)
    (SSet.Edge.CompStruct.ofTruncated T)

/-- A cycle that represents a morphism. -/
noncomputable def representative {X Y : C} (h : X ⟶ Y) : D.zeroCycles X Y :=
  (Submodule.Quotient.mk_surjective _ (ε.symm h)).choose

/-- The class of the chosen representative is the given morphism. -/
theorem map_representative {X Y : C} (h : X ⟶ Y) : ε (homotopyClass (representative ε h)) = h :=
  (congrArg ε (Submodule.Quotient.mk_surjective _ (ε.symm h)).choose_spec).trans
    (Equiv.apply_symm_apply _ _)

/-- The functor to the homotopy category of the nerve that sends the class of a cycle to the
morphism of its edge. -/
noncomputable def toHomotopyCategory : C ⥤ M.toSSet.HomotopyCategory where
  obj X := .mk (M.ofObject X)
  map h := SSet.HomotopyCategory.homMk (M.ofCycle (representative ε h))
  map_id X := by
    rw [homMk_ofCycle_congr (representative ε (𝟙 X)) (D.oneCycle X)
      (ε.injective ((map_representative ε _).trans (hone X).symm))]
    exact homMk_ofCycle_oneCycle X
  map_comp f g :=
    (homMk_ofCycle_comp _ _ _ (ε.injective (by simp only [hcomp, map_representative]))).symm

/-- The functor `M.toHomotopyCategory` sends the class of `f` to the class of every edge with the
cycle `f`. The equality is one of arrows, since the ends agree only up to equality of objects. -/
theorem arrowMk_toHomotopyCategory_map {s t : M.toSSet _⦋0⦌} (E : M.toSSet.Edge s t) {X Y : C}
    (f : D.zeroCycles X Y) (h : M.edge E.edge = ⟨X, Y, f.1⟩) :
    Arrow.mk ((M.toHomotopyCategory ε hone hcomp).map (ε (homotopyClass f))) =
      Arrow.mk (SSet.HomotopyCategory.homMk E) := by
  rw [← arrowMk_homMk_ofCycle E f h]
  exact congrArg Arrow.mk (homMk_ofCycle_congr _ _ (ε.injective (map_representative ε _)))

/-- The functor `M.fromHomotopyCategory` is a left inverse of `M.toHomotopyCategory`. -/
theorem toHomotopyCategory_comp_fromHomotopyCategory :
    M.toHomotopyCategory ε hone hcomp ⋙ M.fromHomotopyCategory ε hone hcomp = 𝟭 C := by
  refine functor_ext_arrow fun X Y f => ?_
  refine (M.arrowMk_fromHomotopyCategory_map ε hone hcomp (M.ofCycle (representative ε f)) _
    (M.edge_ofCycle _)).trans ?_
  rw [map_representative]; rfl

/-- The functor `M.fromHomotopyCategory` is a right inverse of `M.toHomotopyCategory`. -/
theorem fromHomotopyCategory_comp_toHomotopyCategory :
    M.fromHomotopyCategory ε hone hcomp ⋙ M.toHomotopyCategory ε hone hcomp =
      𝟭 M.toSSet.HomotopyCategory := by
  refine SSet.Truncated.HomotopyCategory.functor_ext
    (fun s => congrArg SSet.HomotopyCategory.mk (M.ofObject_vertex s)) fun s t E => ?_
  have k1 := M.arrowMk_fromHomotopyCategory_map ε hone hcomp (SSet.Edge.ofTruncated E) _
    (edge_eq_cycle _)
  have k2 := M.arrowMk_toHomotopyCategory_map ε hone hcomp (SSet.Edge.ofTruncated E) _
    (edge_eq_cycle _)
  have k3 := (congrArg (fun a => (M.toHomotopyCategory ε hone hcomp).mapArrow.obj a) k1).trans k2
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 k3
  exact h

include hone hcomp in
/-- Let `C` be a category whose morphisms are identified by `ε` with the classes of cycles of
degree `0`, compatibly with identities and composites. There is exactly one isomorphism from `C` to
the homotopy category of the nerve that sends the object of a vertex to this vertex and the class of
the cycle of an edge to the class of this edge. -/
theorem existsUnique_functor_homotopyCategory :
    ∃! Φ : C ⥤ M.toSSet.HomotopyCategory,
      (∃ Ψ : M.toSSet.HomotopyCategory ⥤ C, Φ ⋙ Ψ = 𝟭 C ∧ Ψ ⋙ Φ = 𝟭 M.toSSet.HomotopyCategory) ∧
      (∀ s : M.toSSet _⦋0⦌, Φ.obj (M.vertex s) = .mk s) ∧
      ∀ (s t : M.toSSet _⦋0⦌) (E : M.toSSet.Edge s t) (X Y : C) (f : D.zeroCycles X Y),
        M.edge E.edge = ⟨X, Y, f.1⟩ →
          Arrow.mk (Φ.map (ε (homotopyClass f))) = Arrow.mk (SSet.HomotopyCategory.homMk E) := by
  refine ⟨M.toHomotopyCategory ε hone hcomp, ⟨⟨M.fromHomotopyCategory ε hone hcomp,
    M.toHomotopyCategory_comp_fromHomotopyCategory ε hone hcomp,
    M.fromHomotopyCategory_comp_toHomotopyCategory ε hone hcomp⟩,
    fun s => congrArg SSet.HomotopyCategory.mk (M.ofObject_vertex s),
    fun s t E X Y f h => M.arrowMk_toHomotopyCategory_map ε hone hcomp E f h⟩, ?_⟩
  rintro Φ ⟨-, -, h⟩
  refine functor_ext_arrow fun X Y f => ?_
  have k1 := h _ _ (M.ofCycle (representative ε f)) _ _ _ (M.edge_ofCycle _)
  have k2 := M.arrowMk_toHomotopyCategory_map ε hone hcomp (M.ofCycle (representative ε f)) _
    (M.edge_ofCycle _)
  rw [map_representative] at k1 k2
  exact k1.trans k2.symm

end NerveModel

end HigherAlgebra.DGCategory
