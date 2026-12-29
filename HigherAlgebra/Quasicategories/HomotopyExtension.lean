module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Extension of homotopies of diagrams

Diagrams in a quasicategory have the homotopy extension property along monomorphisms. If a diagram
is changed by a homotopy on a simplicial subset, then the whole diagram can be changed along with
it. As an application, one vertex of a diagram can be replaced by an isomorphic one, while the
diagram stays the same on a simplicial subset that does not contain this vertex.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.Quasicategories

variable {K L C : SSet.{u}} [C.Quasicategory]

private theorem areHomotopic_iff_exists_cylinder (f g : K ⟶ C) :
    AreHomotopic f g ↔ ∃ H : K ⊗ SSet.coherentIso.{u} ⟶ C,
      lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H = f ∧
        lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H = g :=
  let : SSet.coherentIso.{u}.KanComplex := coherentIso_kanComplex
  areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g

private theorem exists_extension_of_cylinder (i : K ⟶ L) [Mono i] (q : L ⟶ C)
    (H : K ⊗ SSet.coherentIso.{u} ⟶ C)
    (h₀ : lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ H = i ≫ q) :
    ∃ q' : L ⟶ C, i ≫ q' = lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ H ∧
      AreHomotopic q q' := by
  obtain ⟨M, hM, hr⟩ := exists_coherentCylinder_extension_of_mono i q H h₀
  refine ⟨lift (𝟙 L) (SSet.const SSet.coherentIso.x₁) ≫ M, ?_,
    (areHomotopic_iff_exists_cylinder _ _).2 ⟨M, hM, rfl⟩⟩
  rw [← hr, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Homotopy extension for diagrams in a quasicategory. If the restriction of `q` along a
monomorphism is homotopic to `d`, then `q` is homotopic to an extension of `d`. -/
theorem exists_areHomotopic_extension (i : K ⟶ L) [Mono i] (q : L ⟶ C) {d : K ⟶ C}
    (h : AreHomotopic (i ≫ q) d) : ∃ q' : L ⟶ C, i ≫ q' = d ∧ AreHomotopic q q' := by
  obtain ⟨H, h₀, rfl⟩ := (areHomotopic_iff_exists_cylinder _ _).1 h
  exact exists_extension_of_cylinder i q H h₀

/-- A simplicial set with an added disjoint vertex. -/
private def addPoint (K : SSet.{u}) : SSet.{u} where
  obj n := K.obj n ⊕ (Δ[0] : SSet.{u}).obj n
  map f := ↾(Sum.map (K.map f) ((Δ[0] : SSet.{u}).map f))
  map_id n := by ext (x | x) <;> simp
  map_comp f g := by ext (x | x) <;> simp

/-- Let `v` be a vertex of `L` outside the image of a monomorphism `i : K ⟶ L`. Up to homotopy, a
diagram on `L` can be changed to take a given isomorphic value at `v` without changing its
restriction along `i`. -/
theorem exists_areHomotopic_replace_vertex (i : K ⟶ L) [Mono i] {v : L _⦋0⦌}
    (hv : ∀ x : K _⦋0⦌, i.app (op ⦋0⦌) x ≠ v) (q : L ⟶ C) {z : C _⦋0⦌}
    (h : Nonempty (SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) v) ≅ SSet.HomotopyCategory.mk z)) :
    ∃ q' : L ⟶ C, q'.app (op ⦋0⦌) v = z ∧ i ≫ q' = i ≫ q ∧ AreHomotopic q q' := by
  obtain ⟨e⟩ := h
  obtain ⟨k, hk₀, hk₁⟩ := exists_coherentIso_of_isomorphic_vertices e
  let c : (Δ[0] : SSet.{u}) ⟶ L := SSet.const v
  let j : addPoint K ⟶ L :=
    { app := fun n => ↾(Sum.elim (i.app n) (c.app n))
      naturality := fun m n f => by
        ext (x | x)
        · exact ConcreteCategory.congr_hom (i.naturality f) x
        · exact ConcreteCategory.congr_hom (c.naturality f) x }
  have hc (n) (x : K.obj n) (y) : i.app n x ≠ c.app n y := by
    intro h
    let f : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop 0).op
    refine hv (K.map f x) ?_
    rw [NatTrans.naturality_apply, h, ← NatTrans.naturality_apply]
    simp [c]
  have : Mono j := by
    have hm (n) : Mono (j.app n) := by
      rw [CategoryTheory.mono_iff_injective]
      rintro (x | x) (y | y) hxy
      · exact congrArg _ ((CategoryTheory.mono_iff_injective _).1
          (inferInstance : Mono (i.app n)) hxy)
      · exact (hc n x y hxy).elim
      · exact (hc n y x hxy.symm).elim
      · exact congrArg _ (SSet.stdSimplex.ext _ _ fun k => Subsingleton.elim (α := Fin 1) _ _)
    exact NatTrans.mono_of_mono_app j
  -- The homotopy is constant on `K` and the given isomorphism on the added vertex.
  let H : addPoint K ⊗ SSet.coherentIso.{u} ⟶ C :=
    { app := fun n => ↾fun x => Sum.elim (fun s => (i ≫ q).app n s) (fun _ => k.app n x.2) x.1
      naturality := fun m n f => by
        ext ⟨x | x, t⟩
        · exact ConcreteCategory.congr_hom ((i ≫ q).naturality f) x
        · exact ConcreteCategory.congr_hom (k.naturality f) t }
  have hk {t : SSet.coherentIso.{u} _⦋0⦌} {w : C _⦋0⦌} (h : k.app (op ⦋0⦌) t = w) :
      SSet.const (X := (Δ[0] : SSet.{u})) t ≫ k = SSet.const w := by rw [SSet.const_comp, h]
  obtain ⟨q', h', H'⟩ := exists_extension_of_cylinder j q H (by
    ext n (x | x)
    · rfl
    · refine (ConcreteCategory.congr_hom (congr_app (hk hk₀) n) x).trans ?_
      exact (ConcreteCategory.congr_hom (congr_app (SSet.const_comp v q) n) x).symm)
  have hp (n) (x : (addPoint K).obj n) := ConcreteCategory.congr_hom (congr_app h' n) x
  refine ⟨q', ?_, ?_, H'⟩
  · let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    have h : q'.app (op ⦋0⦌) (c.app (op ⦋0⦌) o) = (SSet.const z).app (op ⦋0⦌) o :=
      (hp _ (Sum.inr o)).trans (ConcreteCategory.congr_hom (congr_app (hk hk₁) _) o)
    simpa [c] using h
  · ext n x
    exact hp n (Sum.inl x)

end HigherAlgebra.Quasicategories
