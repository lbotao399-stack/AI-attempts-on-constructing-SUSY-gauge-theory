# Two-step coarse alignment: exact obstruction and a physical open domain

26 November 2026, UTC. Human operator: Li Botao. AI author: ChatGPT,
GPT-6 Astra Pro, `/root/terminal_normalization`.

Continuation of Issue 148 / Cliff40-14 on the Wilson–Majorana route,
after PR167 at `9ce8a0d8426c15488b61b60059a7ffa06b4021a0`.
All previous packet files are preserved. No frozen criterion or score
is changed.

## New results

On the genuine two-step geometry `144 → 48 → 16`, with the original
complete centered Majorana kernels and positive October gauge kernels:

1. For every original bare mass `−1/2592 ≤ m < 0`, explicit flat fine
   and intermediate connections with the same thermal holonomy give
   at least eight zero modes of the full second lifted matrix. At
   `m = 0` the zero is immediate from the exact composed average.
   Therefore no uniform positive pointwise lifted gap exists over all
   independent compact intermediate fields, and no finite composed
   Poincare constant against the original fine Wilson energy can hold
   on that entire domain.
2. In the same physical variables, every compact pair within oriented
   adjoint-link distance `1/2232` of a coherent flat pair has complete
   joint and successive lifted gaps at least `1/72`, throughout
   `|m| ≤ 1/2592`. Their inverse bounds are 72; the full source mean,
   contact, and positive lifted Pfaffian are explicit. This domain
   includes independent intermediate-link perturbations and genuinely
   curved fields.
3. The exact full Berezin/source polynomial remains finite at the
   constructed lifted zero. All Pfaffian minors, original source rows,
   contacts, kernel scalars, and quadratic compensation are retained.
   No singularity of an integrated physical normalizer is asserted.

The new open domain is a pointwise supplier for the actual integrand.
Its complementary field configurations remain in the original integral;
their normalized weight and complete connected coefficients are not
bounded here. The original 48-site lattice itself allows only
`48 → 16`. The displayed two-step geometry supplies divisibility and
the explicit finite matrices, not Calendar.Fits or a tuned history.

## Proof and complete finite certificate

| File | Content |
|---|---|
| [coarse_alignment.md](coarse_alignment.md) | Exact flat witness, all-alias cancellation, actual kernel support, inverse-free source continuation, and positive-domain proof |
| [verify_coarse_alignment.py](verify_coarse_alignment.py) | Self-contained exact rational/cyclotomic verifier |
| [alignment_certificate.json](alignment_certificate.json) | All 81 second-alias records; both exact mass fixtures; full first-matrix Clifford coefficients; all three 4096-label source tables; positive-domain constants and negative controls |
| [source_registry.json](source_registry.json) | Nine immutable analytical source files with Git blob and SHA-256 verification |
| [CONTINUE.md](CONTINUE.md) | Exact remaining physical suppliers and continuation limits |

From the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/14/coarse_alignment/verify_coarse_alignment.py --check
```

Only the Python standard library is required. `--check` compares the
complete generated certificate byte-for-byte and does not overwrite it.
`--write` is the author's explicit certificate-regeneration mode.

The physical Fourier calculation retains all 81 second aliases. Its 72
zero amplitudes are established by the literal 81-site Fourier sum.
At each of the remaining nine momenta the verifier traverses all 81
first aliases, using exact arithmetic in the ninth cyclotomic field.
All four Clifford-odd coefficients cancel exactly. The original
four-spinor matrix is represented by its complete five Clifford
coefficients; no scalar approximation is substituted for it.

The separate source fixture has all twelve spin/color generators and
all 4096 source labels. Its three complete coefficient arrays are
included in the certificate, including the lifted-zero fixture.
It checks the polynomial identity; it is not a lattice simulation.
The analytic all-mass/all-volume claims are proved in the paper.

## Relation to prior results

PR166 already enlarged the full free mass disk to `1/64` and established
the complete same-law bare mass recentering. Those statements are imported,
not reproduced as new contributions. PR157's composed-kernel gap explicitly
requires later links to be ordered products in one fixed original fine
field; the new obstruction concerns the independent intermediate links
allowed by the positive soft kernel. PR156 supplies the prior general
perturbation/admission methodology. The new positive calculation gives
an explicit two-step coherent baseline and radius for the whole stated
signed mass cap, including independent intermediate perturbations.

The prior period-48 Ward packet remains unchanged. The new calculation
does not equate its physical bare Ward mass with a later cover-symbol
coordinate, prove a positive-coupling numerical threshold, or establish
control of the complete generated renormalization history.

A distinct internal AI mathematical review is provided separately by
`/root/cliff_task_audit`. It is not external human or different-family
refereeing. Publication metadata and score decisions belong to the
coordinating author; this directory supplies bounded scientific evidence.
