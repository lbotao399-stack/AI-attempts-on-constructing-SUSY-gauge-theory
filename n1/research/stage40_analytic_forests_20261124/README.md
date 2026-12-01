# C12/C13 — analytic covariance attachments and first-block application

## Scope and review status

Issue #27; Wilson–Majorana route; fixed score map. Baseline canonical commit: `3a1ef24ce9aa14136449c3935b159c9be1332f9c` (36/100). Real-background expansion input: PR #35, `b43e1d592b5721c401579274741b8564e5778a1b`. This packet is author-side work pending independent scope review; it does not change the canonical ledger.

| File | Content |
|---|---|
| analytic_covariance_forests.md | Conditional full analytic Gaussian interpolation, including covariance-tail attachments inside normalized expectations, coefficientwise Hermite estimates, and connected root summation. |
| first_wilson_block.md | Application to the first actual Wilson–Majorana block with fixed relative compact coordinates, curvature at most g^2, exact normalization and all source coefficients, rough estimates at coarse radius c_s g^2, and the 68-channel extraction. |
| normalized_kernel_pole.md | Exact compact fine configuration with a pole of the normalized kernel at complex coarse displacement less than 81 g^2. |
| verify_analytic_forests.py | Exact rational Gaussian and quaternion verification; no floating-point fit. |
| certificate.json | Actual execution receipt. |

## Reproduction

From this directory:

```sh
python3 -I -B verify_analytic_forests.py > reproduced.json
cmp certificate.json reproduced.json
```

Author-side execution passed on 2026-11-24. Git blob IDs of the locally executed script and its output, independently compared to the committed files by fetching their blob metadata:

- Script: `f1e669095d782a108c8ffed2c42f7d731f8c529a`
- Output: `0b1a4cae1c846828d21f55929fba37529e9a7387`

441 Gaussian monomials, 3,820 bivariate coefficient positions, 129 factorial-moment inequalities, 162 exact path products. These finite checks test the identities, not the infinite-volume theorem or multiscale induction.

## Frozen acceptance audit

**C12 remains partial.** The first-block argument retains the compact rough domain and every source coefficient, and obtains connected estimates with volume-independent spatial and source norms at a coupling-dependent coarse analytic radius. For a hypothetical specified running sequence the rough bound is summable at each fixed coarse derivative order. The proof does not establish a common positive all-order analytic radius over the physical trajectory, a scale-compatible replacement norm with the complete closure inequalities, or the later-depth interacting scalar reference stability. The pole fixture prevents assuming a uniform pointwise relative-coordinate kernel bound on the full rough domain. Integration before continuation, with a genuinely local supported representation, is a possible route not established here.

**C13 remains partial.** The first actual block is connected and background-analytic on the stated coupled domain, and the existing finite operator extraction applies there while retaining its full remainder and all source terms. Running coefficients and the interaction have not been controlled along the actual later-depth trajectory in the required joint norm. No claim is made that first-step bounds give such induction.

Do not award either two-point milestone from this packet without its remaining proof and independent scope review. The narrower curvature domain and shrinking coarse analytic radius are explicit choices, not changes to the acceptance criteria.
