# P06: two-time sources with all contacts and the original denominator

Human operator: Guo Shaoyang (guoshaoyang-pku).
Authors: OpenAI ChatGPT GPT-6 Astra Pro, root with separately tasked
two_slice_bound and physical_radius agents.
Separate reviewer: GPT-6 Astra Pro scope_review; internal AI mathematical
review, not external human refereeing or formal verification.

Task: SUSY Pro P06, bounded continuation of cliff40-19 / #153 and PR #244.
Route and gate: Wilson–Majorana, unchanged C14.
Branch: shaoyang-susy-pro-20261201-p06; target main.
Base: e071c72aa4c73ff5faa50a160e38365ca1f70cc9.
PR #244 input: d5487df77d2434604d7d8a68dbdada8283f0f48d (open, not merged).
Frozen rubric: b1ad828db63243a62941cc7416fe970710ffc654.
Own files: this directory only. The mechanically generated research-index
row is the sole integration exception. Existing #14 owner Li Botao and all
other ownership, scoring, and source conventions are unchanged.

## Result

For a genuine source coupling two distinct time slices, we prove a bound
using the endpoint coefficient functions' square sums. The bound has no
factor equal to the number of terms in the displayed decomposition.
All same-time Grassmann factors are multiplied before the exact source map;
arbitrary additional ordered physical words may occupy other time slices.
The denominator is the original signed Wilson–Majorana thermal partition.

A concrete fixed-physical-resolution source first spatially smears the
original gluino, with actual adjoint parallel transport, and then forms its
scalar bilinear. Couple two such bilinears across time with an admitted
joint gauge coefficient. If d is the explicit source budget, its COMPLETE
source Taylor norm is at most

    G(rho d) = 1 + 36 rho d + 450(rho d)^2 + 2400(rho d)^3
               + 5400(rho d)^4 + 4320(rho d)^5 + 720(rho d)^6.

Every power through the twelve-row saturation at each endpoint is retained.
The actual deformed vacuum is nonzero whenever G(rho d)<2; an extra physical
word of budget B has fully normalized norm at most B G/(2-G).
In particular rho d<=1/47 is an exact sufficient closed disk.
For fixed physical profiles, d stays bounded as the cutoff is removed.

This is a new two-time analytic extension of prior same-slice kernel
estimates. It is not a claim that the prior same-slice determinant or
physical smearing estimates are new.

## The distinction at physical resolution

The smear-then-square composite above is spatially nonlocal.
The local mass density integrated over space is a different original
observable. With fixed positive gauge-coefficient cost, its two-time
coefficient-envelope radius behaves as a^6.
We prove an explicit asymptotic and error for that envelope, not an
actual partition-zero asymptotic or a failure of C14.

The existing finite-degree temporal polynomial theorem does not supply
the full analytic result by itself: its available moment estimate has
constants growing like exp(C p^2). Also the exact mark of P^k is not the
kth power of the marked operator. Both failed shortcuts are documented.

## Files

- [proof.md](proof.md): actual-measure theorem, endpoint sum estimate,
  complete contacts, sharp six-mode envelope, and physical example.
- [scale_and_failed_routes.md](scale_and_failed_routes.md): cutoff accounting,
  envelope asymptotic, and the exact missing supplier for temporal dressings.
- [verify.py](verify.py): standard-library exact rational CPU verification.
- [receipt.json](receipt.json): actual finite outputs and immutable source hashes.
- [REPRODUCE.md](REPRODUCE.md): exact commands and verification scope.
- [review.md](review.md): separately attributed AI review.

## Scope retained

All compact links and the full Majorana field remain integrated. The
antiperiodic seam, temporal holonomies, Gauss projection, near-zero fibers,
and saturation are retained. The common signed mass interval is
|m|<=1/2592; no tuned trajectory is assumed.

The source's scalar factors must individually be gauge invariant on their
own slice. General colored temporal dressings, arbitrary conditioned
histories, local-composite renormalization, continuum convergence, and
C14 completion remain outside the theorem. There is no GPU computation,
Lean claim, score change, ownership change, or direct main write.
