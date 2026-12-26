# Dependency baseline

This checkout uses Lean 4.36.0. It pins
[HigherToposTheory at 49aa15618](https://github.com/higher-category-formalization/higher-topos-theory/tree/49aa15618acb953ee3f1f2df92f300e5260f7d8f)
as its only direct dependency. That is the snapshot used for the comparison
of the 248 HTT items cited by HA. The upstream
[manifest](https://github.com/higher-category-formalization/higher-topos-theory/blob/49aa15618acb953ee3f1f2df92f300e5260f7d8f/lake-manifest.json)
locks ten packages, including Shared at `add9228c0df77a23adcc9653d123929c556bdde1`
and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Retain those exact revisions even if the upstream development branches advance.

## Evidence checked on 2026-12-26

- The [Book root run](https://github.com/higher-category-formalization/higher-topos-theory/actions/runs/51882177098)
  passed its Python and root generation checks. It does not run the Lean build.
- The [public cache manifest](https://pub-61199f833e894b3a98ffa1e00018d306.r2.dev/higher-topos-theory/v4.36.0/49aa15618acb953ee3f1f2df92f300e5260f7d8f/manifest.json)
  reports that root, build and audit passed on Linux x86_64. Its commit, Git tree
  and configuration digests matched the local checkout. The receipt is unsigned.
  The HA bootstrap does not install this archive or rebuild the full HTT library.
- Lake resolved all eleven Git packages and the local four-library bootstrap
  passed `lake --wfail build` without importing the upstream aggregate.

| Input | Digest |
| --- | --- |
| Git tree | `57ceda3f3894648681a7944ec96c8875f6140e28` |
| HTT lake-manifest.json, SHA-256 | `52dca5ed8fa70d6098b444fa9465e33e4a2bb13cb8871868e3942071d918c972` |
| HTT lakefile.toml, SHA-256 of file name, NUL byte and content | `b91ecbdb83d3e4841192a0ccf09779e19b38e2ddc4bfa6ff156a2808d0e7203a` |
| HTT docs/ledger.csv, SHA-256 | `8401b2e11b4d58c39491337eb58760639b0f6e9359dee5f1ada8c4f08b5eb362` |

## Refresh procedure for maintainers

For a normal checkout use the committed manifest and run the repository
verification command. Lake can fetch missing Git checkouts. Import only
individual HTT modules when a future item needs them.

To change the baseline, first select a verified upstream commit. Compare
the toolchain, the lock and the affected source statements, including changes
to refutations. Update the full commit in `lakefile.toml` and regenerate the
lock from this package. To skip automatic Mathlib binary downloads during
the update, set `MATHLIB_NO_CACHE_ON_UPDATE=1` for this command only.

```sh
lake update HigherToposTheory
```

Review the complete manifest diff. Recheck the affected HA items and verify
the combined tree before integration. Keep the HA build directory separate
from the HTT dependency's build directory. Never run the HTT archive
installer against the HA package root.
