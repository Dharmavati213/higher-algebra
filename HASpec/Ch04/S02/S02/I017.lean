module

public import HASpec.Ch04.S02.S02.I012

@[expose] public section

open CategoryTheory HigherAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open HASpec.Ch04S05S01
open HigherToposTheory (fullSubcategory nerveEdge)
open scoped Simplicial

universe u

namespace HASpec

namespace WeaklyEnriched

noncomputable section

/-- The data in Notation 4.2.2.17 for a map `q : O^⊗ ⟶ LM^⊗`: a simplicial set `obj`, which the book
calls `M̄^⊛`, a map `proj : M̄^⊛ ⟶ N(Δ)ᵒᵖ`, and for every simplicial set `K` over `N(Δ)ᵒᵖ` a
bijection, natural in `K`, from the maps `K ⟶ M̄^⊛` over `N(Δ)ᵒᵖ` to the maps `K × Δ¹ ⟶ O^⊗` over
`LM^⊗`. Here `K × Δ¹` lies over `LM^⊗` by `K × Δ¹ ⟶ N(Δ)ᵒᵖ × Δ¹` and `γ`. -/
structure ModuleFamily {O : SSet.{u}} (q : O ⟶ lmNerve.{u}) where
  /-- The simplicial set `M̄^⊛`. -/
  obj : SSet.{u}
  /-- The map `M̄^⊛ ⟶ N(Δ)ᵒᵖ`. -/
  proj : obj ⟶ deltaOpNerve.{u}
  /-- The bijection of the universal property. -/
  equiv {K : SSet.{u}} (k : K ⟶ deltaOpNerve.{u}) :
    { g : K ⟶ obj // g ≫ proj = k } ≃
      { f : K ⊗ (Δ[1] : SSet.{u}) ⟶ O // f ≫ q = (k ▷ (Δ[1] : SSet.{u})) ≫ γMap.{u} }
  /-- The bijection is natural in `K`. -/
  natural {K L : SSet.{u}} (l : L ⟶ K) (k : K ⟶ deltaOpNerve.{u})
    (g : { g : K ⟶ obj // g ≫ proj = k }) :
    (equiv (l ≫ k) ⟨l ≫ g.1, by rw [Category.assoc, g.2]⟩).1 =
      (l ▷ (Δ[1] : SSet.{u})) ≫ (equiv k g).1

namespace ModuleFamily

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}} (F : ModuleFamily q)

/-- The map `K × Δ¹ ⟶ O^⊗` that corresponds to a map `K ⟶ M̄^⊛`. -/
def toMap {K : SSet.{u}} (g : K ⟶ F.obj) : K ⊗ (Δ[1] : SSet.{u}) ⟶ O :=
  (F.equiv (g ≫ F.proj) ⟨g, rfl⟩).1

/-- The edge `Δ¹ ⟶ O^⊗` that corresponds to a vertex of `M̄^⊛`: the case `K = Δ⁰`. -/
def edge (v : F.obj _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ O :=
  lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫ F.toMap (SSet.const v)

/-- `M^⊛`: the full simplicial subset of `M̄^⊛` on the vertices whose edge of `O^⊗` is inert. -/
def inertPart : F.obj.Subcomplex :=
  fullSubcategory F.obj fun v ↦ isInertEdge (q ≫ lmProj.{u}) (F.edge (HomotopyCategory.objEquiv v))

end ModuleFamily

/-- `C^⊛ = C^⊗ ×_{Assoc^⊗} N(Δ)ᵒᵖ`, where `C^⊗ = O^⊗ ×_{LM^⊗} Assoc^⊗` and the map
`N(Δ)ᵒᵖ ⟶ Assoc^⊗` is `Cut`. -/
abbrev algebraFamily {O : SSet.{u}} (q : O ⟶ lmNerve.{u}) : SSet.{u} :=
  pullback (pullback.snd q assocToLMMap.{u}) cutMap.{u}

end

end WeaklyEnriched

open WeaklyEnriched

/-- Higher Algebra, Notation 4.2.2.17 (p. 518). Let `q : O^⊗ ⟶ LM^⊗` be a fibration of ∞-operads.
The simplicial sets `C^⊛`, `M̄^⊛` and `M^⊛` over `N(Δ)ᵒᵖ` are `algebraFamily q`, `F.obj` and
`F.inertPart`, where `F : ModuleFamily q` is a simplicial set with the universal property in the
text. The statement says that these notations make sense and that they have the described form.
* `C^⊛` is the pullback of `q` along `Cut : N(Δ)ᵒᵖ ⟶ Assoc^⊗ ⊆ LM^⊗`.
* There is a simplicial set over `N(Δ)ᵒᵖ` with the universal property of `M̄^⊛`.
* It is unique: between any two of them there is exactly one isomorphism over `N(Δ)ᵒᵖ` that is
  compatible with the bijections of the universal property.
* The vertices of `M̄^⊛` over `[n]` correspond bijectively to the edges `α` of `O^⊗` with
  `q(α) = θ_n : (⟨n + 1⟩, {n + 1}) ⟶ (⟨n⟩, ∅)`.
* A map `K ⟶ M̄^⊛` factors through `M^⊛` if and only if for every vertex of `K` the edge of `O^⊗`
  that belongs to its image is inert.

`thetaLMHom n` is `θ_n`. The object `[n]` of `Δᵒᵖ` is the vertex `ComposableArrows.mk₀` of the
nerve. -/
def enrichedModuleFamily : Prop :=
  ∀ (O : SSet.{u}) [O.Quasicategory] (q : O ⟶ lmNerve.{u}), IsOperadFibration lmProj.{u} q →
    IsPullback (pullback.fst (pullback.snd q assocToLMMap.{u}) cutMap.{u} ≫ pullback.fst _ _)
      (pullback.snd _ _) q (cutMap.{u} ≫ assocToLMMap.{u}) ∧
    Nonempty (ModuleFamily q) ∧
    (∀ F G : ModuleFamily q, ∃! e : F.obj ≅ G.obj, e.hom ≫ G.proj = F.proj ∧
      ∀ (K : SSet.{u}) (g : K ⟶ F.obj), G.toMap (g ≫ e.hom) = F.toMap g) ∧
    ∀ F : ModuleFamily q,
      (∀ n : ℕ, Set.BijOn F.edge
        {v | F.proj.app (op ⦋0⦌) v = ComposableArrows.mk₀ (AsSmall.up.obj (op ⦋n⦌))}
        {α | α ≫ q = nerveEdge (thetaLMHom.{u} n)}) ∧
      ∀ (K : SSet.{u}) (g : K ⟶ F.obj), (∃ g' : K ⟶ F.inertPart, g' ≫ F.inertPart.ι = g) ↔
        ∀ v : K _⦋0⦌, isInertEdge (q ≫ lmProj.{u}) (F.edge (g.app (op ⦋0⦌) v))

end HASpec
