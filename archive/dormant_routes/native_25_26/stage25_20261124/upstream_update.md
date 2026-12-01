# Reconciliation with main during this stage

**24 November 2026.** Work began against main at
`f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`, with the preceding
research contribution at `11cdc3207decc85fb4fb053057bf122dde6e9be2`.
Before publication, main advanced to
[`918102f0e7b1760d0ef2eda197b018b5b2d87963`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/918102f0e7b1760d0ef2eda197b018b5b2d87963).

The eight changed files were fetched into a separate read copy and each
Git blob hash was verified. The new contribution does not overwrite any
of them. None of the pinned reconstruction, native gap, heat
normalization, or separated determinant-response inputs changed.

## New result on the center background

The new
[center_axial_response.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/918102f0e7b1760d0ef2eda197b018b5b2d87963/n1/center_axial_response.md)
couples the native measure to a closed background of center plaquette
signs. If `b_(mu nu)` records its six binary fluxes, the sign of the
real-analytically continued Majorana mass weight gives

$$
\frac{Z_{-m}(\sigma;g)}{Z_m(\sigma;g)}
=(-1)^{b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}}.
$$

In the background with fluxes `b_12=b_34=1` and the others zero, the
ratio is exactly minus one. This is a finite-cutoff mixed chiral and
one-form center anomaly statement. The note also constructs a
nonzero unnormalized single-bilinear coefficient at sufficiently fine
cutoff in this background. Its continuum magnitude remains a dynamical
question. These results are distinct from constructing conserved
supercharges.

## A new supercurrent route in charge zero

The extended
[supercurrent_channels.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/918102f0e7b1760d0ef2eda197b018b5b2d87963/n1/supercurrent_channels.md)
now gives a separated two-fermion current test whose numerator and
denominator both have topological charge zero. Its exact divergence
identity reduces the current test to a fluctuating-gauge correlator
containing the covariant divergence of the curvature, with coefficient
plus two. Thus this particular test avoids the separate charge-one
partition normalization required by the earlier chiral-pair route.

It also gives a Haar differentiation identity with a cutoff vanishing
near the admissibility boundary. For a specified link and a bounded
gauge test, the boundary error is bounded by a constant divided by
`log N` along the stated coupling trajectory. A separate plaquette
force test fixes a contact normalization of `3/2` in lattice units.

The note explicitly does not extend that boundary estimate to an
uncontrolled fermionic covariance or to a factor amplified by the
inverse squared coupling. The required renormalized current, its full
contact identities, and the physical-limit estimate remain open.

## Effect on this contribution

The new uniform fine-fermion module can supply local gapped-factor
inputs to these problems. It does not by itself control the remaining
massless coarse covariance in the charge-zero current test. The
near-zero expectation ratio in the earlier topological route also
remains unresolved.

These upstream additions are recorded as main's work. They are not
counted a second time among the five targets of this contribution, and
the frozen twenty-to-twenty-five ledger is unchanged.

This contribution is published as a separate addition on top of pull
request 6. Its merge must retain the newer main files. Its analytic
references are pinned, so the distinction between the starting baseline
and the reviewed newer main is explicit.
