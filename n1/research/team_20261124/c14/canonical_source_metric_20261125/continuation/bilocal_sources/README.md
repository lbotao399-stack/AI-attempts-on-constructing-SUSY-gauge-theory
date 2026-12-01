# Complete physical spatial quadratic sources

24 November 2026 (America/Los_Angeles). Human operator: Li Botao
(`lbotao399-stack`). Author: ChatGPT GPT-6 Astra Pro,
`quartic_full_space_review` agent. Issue #14, Wilson–Majorana C14.

## Result

[The proof](spatial_kernel_sources.md) extends PR #93's diagonal local
mass sources to complete gauge-covariant spatial kernels. It retains
the original compact Wilson law, all Majorana variables, all scalar
source powers, every exterior-source subset, and all coincident contacts.
The base mass is any real `m>-1` and the normalization is the original
physical thermal partition.

For positive scalar kernels, every normalized slice coefficient has
operator norm **exactly** its `B_m^(-1)` Gram determinant coefficient.
Noncommuting kernels are allowed. At arbitrary times, their complete
physical source polynomial obeys a trace-norm exponential bound.
When all kernels at a time are conjugated by one common spatial
transport frame, a sharper full determinant product bounds the
entire coefficient sum.

For arbitrary full-spinor quadratic kernels with
`(C delta)^T=-C delta`, the complete envelope is

\[
\exp\!\left[
\frac1{1+m}\sum_{t,\nu}r_\nu
                 \sup_{U_t}\|C\delta_\nu(t;U_t)\|_1
\right]
\prod_j\left[1+\sqrt{\frac2{1+m}}\,
                 \rho_j\|f_j\|_{a,1;2,\infty}\right].
\]

The product is over all original individually slice-physical linear
source rows. The trace norm in the exponent keeps the full spinor and
color indices. Its scalar specialization can use the sharper coherent
trace budget proved separately.

Original physical quadratic smearing gives `delta(t)=a^4 j(at)` and
the exact norm identity

\[
\sum_t\sup_{U_t}\|C\delta(t;U_t)\|_1
=a\sum_t\sup_{U_t}\|a^3 Cj(at;U_t)\|_1.
\]

Consequently a fixed `L1` time / trace-norm spatial source budget gives
a cutoff-independent full source bound and an explicit complex-source
neighborhood without zeros of the physical partition. Spatially
transported bilinears of physically smeared full gluinos are concrete
examples; no individual colored factor is used as a physical time
insertion.

## Scope

The local scalar mass source retains

\[
\sum_t\|\delta(t)\|_1
=\frac6{a^3}\left(a^4\sum_{t,\vec x}|j(at,a\vec x)|\right).
\]

No local composite counterterm, interacting critical trajectory,
uniform Ward-probe denominator, arbitrary temporally dressed colored
word, joint spacetime gauge spectator, or retained coarse-gauge
conditional source bound is supplied. Issues #90 and #91 retain their
separate temporal-clover and mixed-rough-history scopes. C14 remains
open and the scientific score is unchanged.

## Executed exact check

Run from this directory:

```sh
python3 -I -B verify_spatial_kernel_sources.py
```

The replay requires SymPy. It passed on the complete 64-dimensional
Fock space of six coherent modes, retaining all twelve Grassmann
generators in this **auxiliary algebraic specimen**:

- 72 canonical anticommutator identities;
- 64 rank-one source subsets and all 27 grouped coefficients of three
  noncommuting rank-two kernels, including full degree six;
- an independent 27-point interpolation of the complete shifted density;
- 27 exact source-map comparisons with nonreal pairing;
- 1,512 positive and 216 zero pivots certifying the Gram coefficient
  order bounds, with their common empty-state saturation;
- full saturation coefficient `81` and all twelve extra-field zero
  contacts;
- three noncommuting three-time words with genuinely complex traces;
- exact common-frame invariance, physical spacing identities and all
  seven coefficients of the single-profile determinant.

The [certificate](spatial_kernel_sources_certificate.json) records
the exact values. The replay does not integrate a Wilson gauge ensemble
or establish analytic uniformity. The general full-spinor corollary
uses the complete row theorem and the displayed coefficient arithmetic;
it is not advertised as a separate executed full-spinor specimen.

The seven original source snapshots in `input/` were checked byte for
byte against their declared Git blob hashes. Their pins and the live
issue boundaries are recorded in [sources_manifest.json](sources_manifest.json).
The main scientific input is PR #93 at
`0990c20ef270141628cdc9ca697c9189cbf3075d`; its later merge and the later
canonical head are recorded separately, rather than substituted into
that immutable proof attribution.

[Separate AI mathematical review](independent_review.md) accepts equations (1)–(24) at the stated source scope. The coordinating reviewer independently replayed the final certificate. This is internal AI review, distinct from human refereeing or formal proof verification.
