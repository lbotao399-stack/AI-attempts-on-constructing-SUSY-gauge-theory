# B08: physical-clock Ward localization and the remaining negative-face sign estimate

Wilson–Majorana, #150 and B08, comparison with #277/#284 and the pinned #268 sources. Project operator Li Botao; derivation by a ChatGPT mass-proof lane and separately checked internal AI review. Main input `2bc49aaff6fcbe8e9540c05a3938772989327073`. No issue takeover.

- [Opposite-spin window](opposite_spin_ward_window.md): in the admitted near-zero running strip, the actual Ward Wronskian has a two-spin band floor and the same readout admits a shrinking spectral window relative to W. The finite-time result does not give a mixed numerator sign or a denominator margin.
- [Fixed negative face](fixed_negative_face.md): on the actual compact Wilson configuration space at the fixed negative face, two open positive-Pfaffian domains support opposite restricted Ward numerator signs. This rules out fieldwise sign plus Pfaffian positivity as a proof of the unrestricted sign. It isolates a sufficient signed active-cofactor inequality, without claiming that inequality holds.
- [Spectral ambiguity](full_spectral_sign_ambiguity.md): an abstract positive two-arc negative control matches the full earlier mesoscopic gamma-matrix limit but has either macroscopic mixed sign. It is not a Wilson counterexample.

## Independent scope review

The independent ChatGPT current lane checked both spin-resolved same-law inputs, the uniform mesoscopic band bounds and both-arc determinant-tail constants. The equal-gap convention retains all original undifferentiated weights. The parent independently re-ran the fixed-face verification at all three admitted periods, the exact rational sign brackets, the 3,840 Ward-window checks, and the 252 exact two-arc fixtures. Reproduce with the three verification scripts in this directory. The large-period Laurent checks evaluate the full zero-spatial block; they are not Haar-integration tests.

The integrated negative-face sign, denominator guard, and actual all-depth Ward-tuned trajectory are still open. No Lean or score claim.

[Two actual ratio-three stages](two_scale_common_collar.md): the independent intermediate gauge array can destroy the pointwise linked pivot even when both arrays are flat. A local posterior mismatch estimate suffices for the **generated** second quadratic gap, and the exact signed second body is positive on an explicit finite-volume weak-coupling collar with all histories retained. This collar alone is not the physical logarithmically running family.

## Complete negative thermal comparator and available auxiliary interval

Continuation of task `cliff40-16`, Issue #150, Wilson–Majorana B08.3.3,
with the existing November current-source supplier. Human operator: Li Botao.
Proof author: OpenAI ChatGPT, GPT-6 Astra Pro, `negative_endpoint`; distinct
internal AI reviews by `score_audit` and `rg_closure`. The main instructions
were checked at `3e6e980e15db69fdbd3c2ebe2d620229217efa3a`; this continuation
extends the existing PR #292 head `19e10c33f331228a425338449d3ecc6c88a646ef`.

The [complete comparator proof](wide_negative_thermal_comparator.md) establishes
a negative determinant for the original normalized two-row derivative matrix
in the free Wilson–Maxwell comparator at mass \(-1/2\), separation \(N/3\),
and every integer \(N\ge36\) divisible by three. Its smaller singular value
is at least
\[
\frac{1}{60000000000000000}.
\]
Every spatial momentum, both fermion and photon thermal arcs, all four-leaf
clovers and the electric spatial-zero term are retained. The original free
comparator convention for the constant Maxwell potential is explicitly stated.
The written analytic estimate covers \(N\ge96\); exact outward rational
intervals cover all twenty remaining periods.

The same note verifies from the inherited signed partition and finite-source
theorems that the actual auxiliary interval
\[
\left[-\frac12,\,
1+2\cdot24^{12N^4}N^{192N^4}(416N)^{4N/3}\right]
\]
is available at the unchanged coupling \(g_N^2=1/\log N\). The original
upper-endpoint theorem applies, and the complete normalized finite source
coefficients are real analytic on the interval. The original final
critical-mass cap and frozen manifest remain as before.

Evidence:

- [Exact verifier](verify_wide_negative_thermal.py) and [author execution receipt](wide_negative_thermal_receipt.jsonl).
- [Distinct analytic and scope review](wide_negative_thermal_independent_review.md), with [artifact hashes and independent replay record](wide_negative_thermal_independent_review_receipt.json).
- [Separate source and implementation audit](comparator_source_audit.md).
- [Publication validation record](wide_negative_thermal_publication_validation.json).

From this directory, the author and distinct analytic reviewer each ran:

```sh
python -I -B verify_wide_negative_thermal.py
```

Both complete finite-prefix runs passed. The coordinator separately replayed
periods 36, 63 and 93, inspected the analytic argument and interval amendment,
and verified the reviewed artifact hashes. The project index was regenerated
with the original generator in an explicitly recorded Git-tree metadata
fixture; this is not a full scientific checkout or a repository-wide test.

The first missing estimate is still the **actual interacting negative Ward
numerator** at the candidate lower endpoint. Section 6 gives an explicit
sufficient comparison tolerance while retaining the original signed law,
full currents, force terms, contacts and independent histories; that bound
has not been established. This result requests no milestone status change
or new credit. The reviewed score stays \(1012/25=40.48\), and B08.3.3 stays
open. Critical-cap tuning and a compatible all-depth trajectory remain
separate obligations.
