module

public import HASpec.Ch03.S01.S02.I002

open CategoryTheory HigherAlgebra HigherToposTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HABook

private theorem isIso_subcomplexLiftIdentity {X S : SSet.{u}}
    (P : (X ⟶ S) → X.Subcomplex) {s t : X ⟶ S} (h : s = t)
    (f : (P s : SSet.{u}) ⟶ (P t : SSet.{u})) (hf : f ≫ (P t).ι = (P s).ι) :
    IsIso f := by
  subst t
  have he : f = 𝟙 _ := (cancel_mono (P s).ι).1 (hf.trans (Category.id_comp _).symm)
  rw [he]
  infer_instance

private theorem undercategoryChangeId {K X : SSet.{u}} (d : K ⟶ X) :
    simplicialUndercategoryChange (r := d) d (𝟙 K) (𝟙 X) (by simp) = 𝟙 _ := by
  apply (simplicialUndercategoryHomEquiv d _).injective
  apply Subtype.ext
  have h := simplicialUndercategoryHomEquiv_change d (r := d) (𝟙 K) (𝟙 X)
    (by simp) (𝟙 (simplicialUndercategory d))
  have hmap : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (simplicialUndercategory d)) = 𝟙 _ :=
    CategoryTheory.Functor.map_id simplicialJoinBifunctor (K, simplicialUndercategory d)
  simpa only [hmap, Category.id_comp, Category.comp_id] using h

private theorem isIso_undercategoryPostcompose {K X Y : SSet.{u}}
    (d : K ⟶ X) (f : X ⟶ Y) [IsIso f] :
    IsIso (simplicialUndercategoryChange (r := d ≫ f) d (𝟙 K) f (Category.id_comp _)) := by
  refine ⟨⟨simplicialUndercategoryChange (r := d) (d ≫ f) (𝟙 K) (inv f) (by simp), ?_, ?_⟩⟩
  · simpa only [simplicialUndercategoryChange_comp, Category.id_comp, IsIso.hom_inv_id]
      using undercategoryChangeId d
  · simpa only [simplicialUndercategoryChange_comp, Category.id_comp, IsIso.inv_hom_id]
      using undercategoryChangeId (d ≫ f)

private theorem isIso_pullbackLift {A B C A' B' C' : SSet.{u}}
    {a : A ⟶ C} {b : B ⟶ C} {a' : A' ⟶ C'} {b' : B' ⟶ C'}
    (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') [IsIso f] [IsIso g] [IsIso k]
    (hf : a ≫ k = f ≫ a') (hg : b ≫ k = g ≫ b')
    (h : (pullback.fst a b ≫ f) ≫ a' = (pullback.snd a b ≫ g) ≫ b') :
    IsIso (pullback.lift (pullback.fst a b ≫ f) (pullback.snd a b ≫ g) h) :=
  pullback.map_isIso a b a' b' f g k hf hg

private theorem isIso_identityFiber {X S T : SSet.{u}} (r : X ⟶ S) (t : T ⟶ S)
    (h : (pullback.fst (𝟙 X ≫ r) t ≫ 𝟙 X) ≫ r =
      pullback.snd (𝟙 X ≫ r) t ≫ t) :
    IsIso (pullback.lift (pullback.fst (𝟙 X ≫ r) t ≫ 𝟙 X)
      (pullback.snd (𝟙 X ≫ r) t) h) := by
  have e := pullback.map_isIso (𝟙 X ≫ r) t r t (𝟙 X) (𝟙 T) (𝟙 S)
    (Category.comp_id _) (by simp)
  convert e using 1
  apply pullback.hom_ext
  · simp only [pullback.map, pullback.lift_fst]
  · simp only [pullback.map, pullback.lift_snd, Category.comp_id]

private theorem isIso_restrictedPostcompose {K X Y A B : SSet.{u}}
    (d : K ⟶ X) (f : X ⟶ Y) [IsIso f] (a : A ⟶ X) (b : B ⟶ Y)
    (g : A ⟶ B) [IsIso g] (hg : a ≫ f = g ≫ b)
    (h : (pullback.fst (simplicialUndercategoryProjection d) a ≫
        simplicialUndercategoryChange (r := d ≫ f) d (𝟙 K) f (Category.id_comp _)) ≫
          simplicialUndercategoryProjection (d ≫ f) =
        (pullback.snd (simplicialUndercategoryProjection d) a ≫ g) ≫ b) :
    IsIso (pullback.lift
      (pullback.fst (simplicialUndercategoryProjection d) a ≫
        simplicialUndercategoryChange (r := d ≫ f) d (𝟙 K) f (Category.id_comp _))
      (pullback.snd (simplicialUndercategoryProjection d) a ≫ g) h) := by
  have := isIso_undercategoryPostcompose d f
  exact isIso_pullbackLift _ _ f (simplicialUndercategoryChange_projection _ _ _ _).symm hg h

private theorem isIso_comparisonOfIso {A B C D : SSet.{u}}
    (a : A ⟶ B) (b : C ⟶ D) (f : A ⟶ C) (g : B ⟶ D)
    [IsIso f] [IsIso g] (h : a ≫ g = f ≫ b) :
    IsIso (pullback.lift a f h) :=
  IsIso.of_isIso_fac_right (pullback.lift_snd a f h)

end HABook
