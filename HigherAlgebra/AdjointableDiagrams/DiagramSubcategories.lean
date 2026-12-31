module

public import HigherAlgebra.Quasicategories.AdjointableSquares
public import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories

/-!
# Subcategories of diagrams of ∞-categories given by conditions on edges and squares

Let `E` be a condition on functors between small ∞-categories, and let `Q` be a condition on squares
of such functors that commute up to a given isomorphism. For a simplicial set `S` we define the
subcomplex `admissibleDiagrams E Q S` of `Fun(S, Cat∞)`. Its vertices send every edge of `S` to a
functor with the property `E`, and its edges give, for every edge of `S`, a square that has a
representing isomorphism with the property `Q`. It is the intersection of the preimages of the
subcomplex `admissibleArrows E Q` of `Fun(Δ¹, Cat∞)` under the restrictions to the edges of `S`
(`admissibleDiagrams_eq_iInf`).

For functors with a left adjoint and left adjointable squares this is `leftAdjointableDiagrams`, and
for functors with a right adjoint and right adjointable squares it is `rightAdjointableDiagrams`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open HigherAlgebra.Quasicategories (LeftAdjointable RightAdjointable)
open HigherAlgebra.Quasicategories
open scoped Simplicial

universe u

namespace HigherAlgebra.AdjointableDiagrams

/-- The underlying simplicial set of a small ∞-category is an ∞-category. -/
theorem quasicategory_coe (C : SmallQuasicategory.{u}) : C.1.Quasicategory := C.2

attribute [local instance] quasicategory_coe

/-- The 2-simplex `τ` of the ∞-category of small ∞-categories has the edges `f`, `g` and `k`, and
its interior is the homotopy `h` from `k` to the composite of `f` and `g`. This spells out what a
2-simplex of `Cat∞` is. -/
def IsTriangle {C₀ C₁ C₂ : SmallQuasicategory.{u}} (τ : (Δ[2] : SSet.{u + 1}) ⟶ catInfinity.{u})
    (f : C₀.1 ⟶ C₁.1) (g : C₁.1 ⟶ C₂.1) (k : C₀.1 ⟶ C₂.1) (h : SSet.Homotopy k (f ≫ g)) : Prop :=
  ∃ (hf : boundary.ι 2 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₁).symm f).val)
    (hg : boundary.ι 0 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₁ C₂).symm g).val)
    (hk : boundary.ι 1 ≫ (boundary 2).ι ≫ τ = ((catInfinity.edgeEquiv C₀ C₂).symm k).val),
    (catInfinity.homInclusion C₀ C₂).app (op ⦋1⦌)
        (catInfinity.twoSimplexEquiv _ hf hg hk ⟨τ, rfl⟩).edge =
      (simplicialULiftExpComparison.{u, u + 1} C₀.1 C₂.1).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (curry h.h)))

/-- The square `σ` in the ∞-category of small ∞-categories has the horizontal edges `G` and `G'`
and the vertical edges `U` and `V`, and it commutes by the isomorphism `α`. The first coordinate of
`Δ[1] ⊗ Δ[1]` is horizontal. The two triangles of `σ` compare the diagonal `k` with the two
composites, and `α` is obtained by passing through `k`. This spells out what a square of `Cat∞`
is. -/
def Represents {C D C' D' : SmallQuasicategory.{u}}
    (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ catInfinity.{u}) {G : C.1 ⟶ D.1} {U : C.1 ⟶ C'.1}
    {V : D.1 ⟶ D'.1} {G' : C'.1 ⟶ D'.1}
    (α : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) : Prop :=
  ∃ (k : C.1 ⟶ D'.1) (h₁ : SSet.Homotopy k (G ≫ V)) (h₂ : SSet.Homotopy k (U ≫ G')),
    IsTriangle (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ σ) G V k h₁ ∧
    IsTriangle (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ σ) U G' k h₂ ∧
    natTransHom h₁ ≫ α.hom = natTransHom h₂

/-- A condition on squares of small ∞-categories that commute up to a given isomorphism. -/
abbrev SquareCondition : Type (u + 1) :=
  ∀ ⦃C D C' D' : SmallQuasicategory.{u}⦄ (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
    (G' : C'.1 ⟶ D'.1), (functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')) → Prop

variable (E : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop) (Q : SquareCondition.{u})

/-- The transformation `α` between two diagrams of small ∞-categories is admissible for `E` and
`Q` if both diagrams send all edges to functors with the property `E`, and every edge gives a square
that has a representing isomorphism with the property `Q`. -/
def IsAdmissible {S : SSet.{u + 1}} (α : S ⊗ (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) : Prop :=
  (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S, catInfinity.EdgeSatisfies E (e ≫ SSet.ι₀ ≫ α)) ∧
  (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S, catInfinity.EdgeSatisfies E (e ≫ SSet.ι₁ ≫ α)) ∧
  ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S, ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1)
    (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1) (G' : C'.1 ⟶ D'.1)
    (β : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
    Represents (e ▷ (Δ[1] : SSet.{u + 1}) ≫ α) β ∧ Q G U V G' β

/-- The simplices of `Fun(S, Cat∞)` all of whose edges are admissible transformations. -/
def admissibleDiagrams (S : SSet.{u + 1}) : ((ihom S).obj catInfinity.{u}).Subcomplex where
  obj n := { σ | ∀ θ : ⦋1⦌ ⟶ n.unop, IsAdmissible E Q
    (uncurry (SSet.yonedaEquiv.symm (((ihom S).obj catInfinity.{u}).map θ.op σ))) }
  map := fun {n m} f σ hσ θ ↦ by
    have h := hσ (θ ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp] at h

/-- The simplices of `Fun(Δ¹, Cat∞)` whose vertices are functors with the property `E` and whose
edges are squares that have a representing isomorphism with the property `Q`. -/
def admissibleArrows : ((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).Subcomplex where
  obj n := { σ | ∀ θ : ⦋1⦌ ⟶ n.unop,
    let α := uncurry (SSet.yonedaEquiv.symm
      (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op σ))
    catInfinity.EdgeSatisfies E (SSet.ι₀ ≫ α) ∧ catInfinity.EdgeSatisfies E (SSet.ι₁ ≫ α) ∧
      ∃ (C D C' D' : SmallQuasicategory.{u}) (G : C.1 ⟶ D.1) (U : C.1 ⟶ C'.1) (V : D.1 ⟶ D'.1)
        (G' : C'.1 ⟶ D'.1) (β : functorHomotopyObj (G ≫ V) ≅ functorHomotopyObj (U ≫ G')),
        Represents α β ∧ Q G U V G' β }
  map := fun {n m} f σ hσ θ ↦ by
    have h := hσ (θ ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp] at h

/-- A diagram is admissible if and only if its restriction to every edge is an admissible arrow. -/
theorem admissibleDiagrams_eq_iInf (S : SSet.{u + 1}) :
    admissibleDiagrams E Q S = ⨅ e : (Δ[1] : SSet.{u + 1}) ⟶ S,
      (admissibleArrows E Q).preimage ((MonoidalClosed.pre e).app catInfinity.{u}) := by
  have key {n : SimplexCategoryᵒᵖ} (σ : ((ihom S).obj catInfinity.{u}).obj n)
      (θ : ⦋1⦌ ⟶ n.unop) (e : (Δ[1] : SSet.{u + 1}) ⟶ S) :
      uncurry (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u + 1})).obj catInfinity.{u}).map θ.op
        (((MonoidalClosed.pre e).app catInfinity.{u}).app n σ))) =
      e ▷ (Δ[1] : SSet.{u + 1}) ≫
        uncurry (SSet.yonedaEquiv.symm (((ihom S).obj catInfinity.{u}).map θ.op σ)) := by
    rw [← NatTrans.naturality_apply, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
  ext n σ
  rw [Subfunctor.iInf_obj, Set.mem_iInter]
  constructor
  · intro h e θ
    obtain ⟨h₀, h₁, h₂⟩ := h θ
    dsimp only
    rw [key]
    exact ⟨h₀ e, h₁ e, h₂ e⟩
  · intro h θ
    have h' e := h e θ
    dsimp only at h'
    simp only [key] at h'
    exact ⟨fun e ↦ (h' e).1, fun e ↦ (h' e).2.1, fun e ↦ (h' e).2.2⟩

/-- The subcategory of `Fun(S, Cat∞)` whose objects are the diagrams of small ∞-categories that
send every edge to a functor with a left adjoint, and whose morphisms are the transformations for
which all squares are left adjointable. -/
abbrev leftAdjointableDiagrams (S : SSet.{u + 1}) :
    ((ihom S).obj catInfinity.{u}).Subcomplex :=
  admissibleDiagrams (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G)
    (fun _ _ _ _ _ _ _ _ β ↦ LeftAdjointable β) S

/-- The subcategory of `Fun(S, Cat∞)` whose objects are the diagrams of small ∞-categories that
send every edge to a functor with a right adjoint, and whose morphisms are the transformations for
which all squares are right adjointable. -/
abbrev rightAdjointableDiagrams (S : SSet.{u + 1}) :
    ((ihom S).obj catInfinity.{u}).Subcomplex :=
  admissibleDiagrams (fun C D G ↦ ∃ F : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint G F)
    (fun _ _ _ _ _ _ _ _ β ↦ RightAdjointable β) S

end HigherAlgebra.AdjointableDiagrams
