# P10 delivery: actual first-shell jets and signed comparison

Guo Shaoyang / ChatGPT GPT-6 Astra Pro. Related #140 and #148; Wilson–Majorana,
unchanged C16. Existing human owner Li Botao and all scientific scores remain
unchanged. The branch is shaoyang-susy-pro-20261201-p10, targeting main.

## Immutable inputs and output

| Role | Entire commit SHA |
|---|---|
| Inspected and branched main | e071c72aa4c73ff5faa50a160e38365ca1f70cc9 |
| Starting PR #248 | 93ce12ff09e7088925765abcf4da5fb15742d524 |
| Original October kernel source, yang-mills-group/YM | b379615f559643d30b49fb2e05e1efb83d755fc8 |
| Frozen rubric | b1ad828db63243a62941cc7416fe970710ffc654 |
| Scientific output, independently reviewed | 28f4b9e8ac60809c3edecb7eb93916859aede0e8 |

The publication commit adds only this handoff, the executed validation
receipt and the independent AI review. The PR description records its
entire remote head SHA. Source blobs are recorded in shaoyang_p10_sources.json.

## Concrete advances

1. **Actual interacting output jets.** For a given ratio-three StepData
   satisfying the inherited Branches hypothesis, all tags of the original
   October kernel remain inside the true Wilson–Majorana conditional
   integral. Explicit complex kernel control supplies arbitrary finite
   ordered coarse gauge jets of the actual output bilinear and complete
   connected interaction. It retains every source degree, the mixed
   eta/chi row, eta/eta contact and saturated sector.
2. **A comparable signed shell estimate.** The exact body Hessian keeps
   the seagull and the negative variance. A same-kernel pure-gauge
   comparison has error at most
   (2 a S2+4 a^2 S1^2) times the actual conditional reweighting distance.
   That distance retains its actual denominator and has an explicit,
   generally weak finite-volume bound. A stronger single-link SU(2)
   interval is also proved. These are testwise body estimates, with no
   asserted scalar-coupling or low-momentum identification.
3. **Actual local determinant comparison.** A separate finite-support
   rank argument replaces the extensive trace cost 6 V_f by r_S/2.
   The full twelve-coordinate lattice witness has rank 24; deleting the
   changing Q contribution would incorrectly give 8.
4. **Honest signed continuation.** Later-shell estimates use the raw
   polynomial-valued measure, its body total variation and the full
   source-weighted absolute integral divided by the real denominator.
   No pointwise division discards zero-body saturation.

## Verification actually performed

All commands ran on the existing authorized MacBook-Pro-3.local via RDC,
using CPU and the Python standard library. The receipt pins the science
commit and exact file hashes.

    python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_shell.py
    python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_rank.py
    python3 -I -B n1/research/cliff40_20261126/06/verify_shaoyang_p10_review.py
    python3 -I -B n1/research/cliff40_20261126/06/verify_determinant_curvature.py --check
    python3 -I -B coordination/manage.py check
    git diff --check e071c72aa4c73ff5faa50a160e38365ca1f70cc9 HEAD

All exit codes were zero. The new checks cover 510 ordered quaternion
coefficients through order eight; 91 rational reweighting fixtures; the
full 24-generator source fixture by six exact factors and 64 square-zero
subset coefficients; nonzero degree-12 interaction; zero physical body
with surviving saturated source; 13 detected algebraic negative controls;
and the actual local lattice rank control. The independent reviewer
separately executed 2,187 exact curvature/reweighting comparisons and four
coefficient-three source completions. No enumeration of all 2^24 source
coefficients, physical Haar quadrature, GPU run or Lean build is claimed.

## Failed route, second route and next quantity

The direct kernel estimates do supply high derivatives. They do not yet
supply their joint spatial sum: the crude order-n mark sum costs
(12 V_c)^n, and the all-bond variance bound per coarse volume grows as
16 a^2 V_c. Thus this estimate cannot be inserted as a uniform reset
price in #140/#248. This is a limitation of the bound, not a counterexample
to the physical flow. The independent local-rank route removes an
unnecessary volume cost for fixed fine-link support but does not provide
the missing coarse lift or conditional mixing.

The next concrete input is a spatially summed connected score estimate
under this same tagged, Pfaffian-weighted conditional law. It must preserve
the true normalization and then control the curvature extraction and
same-source reference-shell error. The later signed/source denominator,
mass/coupling mixed derivatives, physical Ward tuning, z and reset face
conditions, and next-input admission remain separate suppliers.

## Integration

Only new P10-prefixed files inside the existing
n1/research/cliff40_20261126/06 directory are added. No new research
directory, shared coordination edit, score update, task reassignment or
direct main write occurs. The old higher-jet obstruction and #148's
independent-link zero modes remain in force.

The requested deliverable is a draft PR. The included review is a
distinct AI scope review, not a GitHub maintainer approval or external
human refereeing. The complete C16 acceptance and a repeated physical
trajectory are not claimed.
