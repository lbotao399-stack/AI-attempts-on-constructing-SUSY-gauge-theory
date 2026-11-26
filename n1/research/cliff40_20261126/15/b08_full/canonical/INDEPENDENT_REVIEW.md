# Separate review of transport for the actual canonical kernel

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating `/root`.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_coarse_integral`.

**Decision: accepted at the stated exact canonical-kernel scope.**
This is a distinct internal AI analytic review and replay, not
external human review or proof-assistant certification. I authored
other components and earlier source estimates used in this research;
the present kernel proof and verifier have a separate author.

## Analytic checks

I read the entire new proof and checked its kernel against the two
pinned original-law sources. The average contains all eighty-one
paths; its fine-input-dependent normalizer is retained. Its trace
observable lies in the real interval `[-1,1]` for every compact
input and output. No small-curvature restriction is used here.

The support of each mean lies in its two adjacent original cells.
Including both endpoints of every changed positive fine link and
the eight incident coarse bonds per cell gives the conservative
`16s` bound. Seam identifications and overlapping changed supports
can only reduce this count. No averaging path is shortened.

The product coupling uses one common output outside the affected
set and two independent outputs with their own actual laws inside
it. Telescoping the full Banach-valued downstream function proves
the oscillation bound. The positive-weight ratio additionally
requires a supplied finite logarithmic oscillation; it is not
asserted for a signed source polynomial. The input-dependent source
function is explicitly split before using the kernel comparison.

For the first coupling response, I checked the normalized score and
both affected-link score terms. The two-copy covariance identity
uses `E|Y-Y'|<=1` for a random variable of range length two, hence
the factor one half. An affected bond contributes this bound once
for each independent draw. An unaffected common bond contributes
the mixed oscillation sum. The printed first-response inequality
therefore has the correct constants and all normalized terms.

For higher beta marks, the joint coupling has `n+|E|` independent
variables. The sum of its real trace observables is bounded in
absolute value by that count. Its complex normalized density on
the declared disk has numerator norm below `4/3` and denominator
modulus above `2/3`; the total variation norm is at most two.
Cauchy and the full Leibniz expansion give the stated extensive
factor `2 j! [4(n+|E|)]^j`. Every mass derivative acts on the
downstream function in original variables. Changing parameter
coordinates or input/source functions still requires their own
chain-rule terms.

Complete auxiliary saturation makes an original-field insertion
constant only in the auxiliary gauge variables. It does not make
that insertion constant under a repair of the original fine field.
The proof preserves this distinction and leaves the first term of
its changing-source decomposition intact.

The canonical radial law depends on the norm of the fine-path
mean, so the October input-independent Bernoulli mask identity is
explicitly excluded. The same-law connection to the physical
current domain is legitimate, but a fixed-center coarse Taylor
norm does not supply the global oscillations used here. Both full
coarse integrations, the actual current determinant margin and
the trajectory response remain open.

## Independent replay

I executed the frozen program:

```sh
python3 -I -B verify_canonical_kernel_transport.py --check
```

It exited zero with **143,859 exact checks** and two immutable
source identities. The checks include full periodic support counts,
complete product-kernel couplings, all 4096 labels of a twelve-source
polynomial, both affected normalized scores, mixed oscillations,
the input-dependent-source decomposition, and distinct radial
probabilities for two finite subgroup kernels. Those finite kernels
are explicitly algebra fixtures; no Haar quadrature or physical
lattice realization is inferred from them. The continuous compact
group statements are proved by the written coupling argument.

The accompanying receipt pins the final proof, verifier, registry,
certificate and this review. B08 remains open; accepted Wilson
score40 is unchanged. No extra physical-partition lower-bound gate
is introduced.
