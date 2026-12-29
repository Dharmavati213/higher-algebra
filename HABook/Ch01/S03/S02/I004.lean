module

public import HASpec.Ch01.S03.S02.I004

public section

open CategoryTheory Opposite

universe v u

namespace HABook

/-- Higher Algebra, Definition 1.3.2.4, compared with Mathlib's `Projective` and
`EnoughProjectives`. An object is projective exactly when the functor of morphisms out of it
preserves epimorphisms, and the epimorphisms of types are the surjections. -/
theorem enoughProjectives : HASpec.enoughProjectives.{v, u} := by
  intro A _ _ IsProj
  have h (P : A) : IsProj P ↔ Projective P := by
    rw [Projective.projective_iff_preservesEpimorphisms_coyoneda_obj]
    exact ⟨fun h => ⟨fun p _ => (epi_iff_surjective _).2 (h _ _ p inferInstance)⟩,
      fun h _ _ p _ => (epi_iff_surjective _).1 (h.preserves p)⟩
  refine ⟨h, fun H => ⟨fun M => ?_⟩, fun H M => ?_⟩
  · obtain ⟨P, p, hP, hp⟩ := H M
    exact ⟨{ p := P, projective := (h P).1 hP, f := p, epi := hp }⟩
  · obtain ⟨Q⟩ := H.presentation M
    exact ⟨Q.p, Q.f, (h _).2 Q.projective, Q.epi⟩

end HABook
