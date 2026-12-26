# Source correspondence

Import a reviewed HASpec item and the precise implementation modules needed.
Supply a named theorem of the source type. For literal matches, also check the
fully quantified implementation type by reflexivity (see HACheck/Smoke.lean).
For a more general result, write the specialization explicitly. For alternative
definitions, prove the appropriate comparison separately. Preserve extra
hypotheses as open obligations and never relabel them as unconditional results.
