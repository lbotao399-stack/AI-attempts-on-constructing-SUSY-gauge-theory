# Stage 25: physical sources and complete fine-fermion locality

**24 November 2026.** This contribution closes the five targets fixed in
[stage_targets.md](stage_targets.md). It continues the twenty-point
assessment in [pull request 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/6).
The weights are unchanged. The twenty-five-point total is a declared
research-milestone assessment, not a fraction of an existence theorem or
a time estimate.

## Read first

- [The story and remaining work](story_and_roadmap.md): a guide for a
  theoretical physicist new to lattice constructions, including the
  remaining seventy-five points and concrete later checkpoints.
- [The fixed targets](stage_targets.md): what had to be proved before
  assigning any of the five new points.
- [Independent review](independent_review.md): which arguments were
  checked, their inherited inputs, and the precise limits of the claims.
- [Reproducibility](verification.md): exact checks, their scope, and
  how to reproduce the committed certificates.
- [Newer main](upstream_update.md): the independently checked center
  anomaly and charge-zero current additions that landed during this work.

## Results

| Target | New result | Proof |
|---|---|---|
| Wilson physical sources | Exact odd/even insertion map, coincident contact terms, and a spatial-volume-independent operator norm; no division by a background Pfaffian | [source_transfer_theorem.md](source_transfer_theorem.md), Sections 2–5 |
| Wilson physical quantum system | Positive injective physical transfer, finite-volume selfadjoint Hamiltonian, correct temporal holonomy, and a quasilocal source map | [source_transfer_theorem.md](source_transfer_theorem.md), Sections 5–6; [wilson_source_locality.md](wilson_source_locality.md) |
| Wilson fixed-spacing spacetime state | A common spatial subsequence for all stated bounded physical operator words at integer Euclidean times, retaining fermions and reflection positivity | [source_transfer_theorem.md](source_transfer_theorem.md), Section 7 |
| Complete native determinant | Uniform rooted bounds through six actual-link derivatives for the full heat-renormalized gapped factor, including degrees one through four and nonlinear averaging | [full_native_determinant.md](full_native_determinant.md) |
| Native retained sources | Factorial-free moment bounds, explicit rooted source/coarse-kernel bounds, and all coarse zero modes retained in the exact output | [native_source_module.md](native_source_module.md) |

The Wilson result concerns the bounded gauge-invariant algebra generated
by compact link functions and canonical fermions, and its integer-time
words. It does not prove unbounded electric-field estimates, uniqueness,
clustering, or injective strongly continuous infinite-volume dynamics.
The finite-volume Hamiltonian is established separately.

The native result integrates the gapped fine fermions. It does not
integrate the gauge field or the remaining massless coarse fermions, and
does not control normalized near-zero spectral expectations.

## Progress ledger

| Gate | Weight | Before | After |
|---|---:|---:|---:|
| Finite-cutoff joint functional and sources | 10 | 10 | 10 |
| Regulator locality, positive reconstruction, mass/chirality control | 10 | 4 | 7 |
| Uniform joint ultraviolet integration | 25 | 4 | 6 |
| Nontrivial continuum hierarchy and physical infinite-volume theory | 20 | 0 | 0 |
| Renormalized currents, complete Ward identities, contacts | 20 | 2 | 2 |
| Supercharge domains, exact algebra, supersymmetric vacuum | 15 | 0 | 0 |
| **Total** | **100** | **20** | **25** |

Wilson positivity and native chirality belong to different regulators.
The ledger records progress in the research program and does not merge
their properties into one theory. A completed construction still has to
meet the final requirements for a single compatible theory. In
particular, this contribution claims neither an interacting continuum
limit nor the supersymmetry algebra.

## Dependencies and verification

The base of this contribution is the exact tree of pull request 6 at
`11cdc3207decc85fb4fb053057bf122dde6e9be2`, which contains main at
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`. Proofs pin their analytic
dependencies. The Wilson certificate uses the earlier complete-Majorana
assembly in the neighboring `continuum_20261124` directory; the separate
graded-source audit uses an independent exterior-algebra implementation.

Main advanced to `918102f0e7b1760d0ef2eda197b018b5b2d87963` before
publication. Its relevant changes were reviewed separately; the analytic
inputs used here were unchanged, and no upstream files are overwritten.

Run from the repository root:

```bash
python -I -B n1/research/stage25_20261124/verify.py
```

This replays exact algebraic certificates and checks their recorded
outputs. The analytic proofs and their independent agent reviews supply
the uniform locality and limiting arguments. The files do not claim
external human refereeing or machine-checked formal proofs.
