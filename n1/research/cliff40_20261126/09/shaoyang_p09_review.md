# P09 independent internal AI review

Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, separately tasked agent
`/root/scope_review`, under human operator Guo Shaoyang. Date: 1 December 2026
(Asia/Shanghai). This is a distinct-agent internal AI mathematical and scope
review, not external human refereeing, cross-family review, a Lean check, or
permission to merge.

## Reviewed inputs and exact files

Input main: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
The review read the repository instructions, the frozen C15 acceptance, the
actual W5 coefficient/ordered-derivative norm, the physical kernel convention,
the #243 full-mark transport note, and the relevant #208 marked-chart scope.
Open input pins are #243 `abf5b2098c5330b456ee9c666d705f27b8fcaca4`,
#235 `2130484b4ffcb66a13801dd4f1ea8966e6c2182e`, and
#208 `d8b4dd8430cbbebfbaece117da1ca0e9651dc38e`.

SHA256 of the final scientific files reviewed and replayed:

| File in this directory | SHA256 |
|---|---|
| `shaoyang_p09_local_contact_intake.md` | `7b34d7d16b6873108140143bbb7fd6c437900a03060c7ac25d94e77a7b48d932` |
| `shaoyang_p09_verify_thermal.py` | `41c5786f81ecf258c1956b2a633f7c1c9bfd0de6221f8c539df44d7cb0627771` |
| `shaoyang_p09_verify_intake.py` | `56d45d99059d465149d30f1147c69869748541d8b17d1af107bc733caf3205bc` |

## Mathematical findings

1. **The matrix contact and its normalization are retained.** Independently
   transforming the normalized physical kernel gives the mean
   `Q2 Q1/sqrt(L1 L2)` and covariance
   `I/L2 + Q2 Q2^T/(L1 L2)`. Subtracting the reset covariance gives precisely
   equation (3). Equation (2) includes the Pfaffian scalar fixed by unit
   retained-variable integral. The result needs no inverse of the incoming
   physical precision or interacting body. The nonsingular Gaussian formula
   (7) is correctly separated from the division-free identity (6).

2. **The actual contact is local but is not generally scalar in color.**
   Disjoint centered cell supports make `Q2 Q2^T` site block diagonal.
   The root contribution to the all-path sum is the identity and supplies
   the `L2^-4 I` floor; averages of real orthogonal transports have norm at
   most one. This proves (4) on compact fields, including rough fields.
   The one-link test in (22) has the actual nonzero mixed-color coefficient
   `136/98415`. I independently checked the path-count reduction
   `sum binom(3,k) 2^k u(1-u)=17/3`; the final program also evaluates all
   81 endpoint averages. This coefficient belongs to the contact factor,
   not an asserted full interacting source correlation.

3. **The Fourier encoding preserves the complete polynomial.** It maps a
   retained monomial to its complement with unit-modulus orientation.
   The physical matrix has `|Pf(C)|=1`; no assumption `Pf(C)=+1` or source
   basis rotation is needed. The exact dual weights cancel the global
   complement factor in the conjugated operator. Its induced coefficient
   norm is therefore exactly the product of the two 20-minor sums. The
   saturated even monomial establishes sharpness for the complete algebra.
   It does not establish saturation by the actual interacting output.

4. **The two different uniform norms are distinguished.** Pointwise column
   exterior estimates prove the sharper bound (10). They cannot be used
   after moving each coefficient supremum separately outside the sum.
   Equation (12) instead bounds each minor by the appropriate power of the
   operator bound and counts `1,9,9,1` minors. This is valid for the actual
   W5 coefficientwise convention. The verifier detects the false exchange
   of supremum and complete coefficient sum.

5. **The ordered-jet majorant in (14) has the correct multiplicity.** For
   a k-column minor, assign each labelled derivative to one column and
   preserve the order of the sublist on that column. Hadamard bounds each
   term by the product of column derivative bounds. The total is
   `r! [t^r] d(t)^k`; dividing by the original W5 `r!` leaves the stated
   coefficient, with no extra `k!`. The two spin blocks give `P(d/h^2)^2`.
   Squarefree jets instead sum all subsets and have no derivative
   factorial; the note keeps that convention separate. Reverse-link and
   same-bond ordered contacts are retained. The final note explicitly
   converts fundamental/colorMat tangent norms to adjoint norms with the
   safe factor two. The additional complex-link bound concerns the
   contact's own analytic germ only.

6. **The support payment has its necessary conditions stated.** Equations
   (15)-(16) apply to the whole polynomial and to its true enlarged support.
   A contact contraction of a product need not equal the product of
   separately contracted factors; the two-even-factor negative control
   detects exactly this loss. The proof pays every Q-path and required
   primitive collar before using `|S| <= (2B+1)^4 coverNumber`. It does not
   infer independence under a conditional posterior. The lower-bound
   example (23) explicitly retains the supported-activity label Y. Under
   that convention its top monomial attains the product norm and forces
   the displayed volume-per-ball reserve. It is a test of an unrestricted
   operator-class estimate, not a lower bound on the actual trajectory's
   interaction coefficients.

7. **The thermal witness is an actual flat Wilson sector.** Independently,
   the signed shift satisfies `T_N^N=-I` and
   `S_N+S_N^T=I`. Centered averaging gives
   `Q S_N Q^T=L S_(N/L)-(L-1)I/2`. Hence L=3 leaves the mass-zero
   chiral Wilson covariance unchanged at each step; a fresh ratio-nine
   block removes `I/3`. At final temporal period four, inversion gives
   `(21 I-36 T+18 T^2-9 T^3)/17`, up to the stated transpose convention.
   The original C-pair makes the sequential-minus-reset retained
   quadratic coefficient `4/17`. These are normalized spatial-constant
   sector variables. The separate new-probe discrepancy is on-site on
   the whole flat lattice. The original fine-source, mixed-source and
   Pfaffian scalar entries in the table agree with the exact Schur replay.
   Neither the finite box nor the positive mass control is presented as
   the tuned physical trajectory or the large-B calendar.

8. **The actual normalization remains an outstanding supplier.** The
   transformed functional at zero is the integral over retained fields,
   not their body. Equations (5), (6) and (18) preserve this distinction,
   the intermediate scalar, the original conditional laws and all
   denominator jets. A V-dependent contact remains inside the V integral.
   At curved fields the comparison mean is explicitly the composed Q,
   rather than an unproved fresh all-shortest-path block. The fixed-radius
   small-activity obstruction is restricted to assigning the entire
   nonvanishing contact residual to a `betaF^(-11/10)` allowance.

## Executed verification

The reviewer independently executed the final files from the staged
repository root using Python 3.12.14, standard library only:

```sh
python3 -I -B n1/research/cliff40_20261126/09/shaoyang_p09_verify_thermal.py
python3 -I -B n1/research/cliff40_20261126/09/shaoyang_p09_verify_intake.py
```

Both exited 0 and reported PASS. Thermal replay covered three exact cases:
18 to 2 at mass zero, 36 to 4 at mass zero, and 36 to 4 at mass `1/58320`.
It retained Schur matrices, transpose partners, scalar Pfaffian factors and
original fine/mixed-source matrices. The colored-cell control checked 81
path offsets, 400 nonzero contact coefficients and three unequal-radius
minor identities.

The Intake replay checked 20 exact minor-price cases, 20 saturated operator
norm cases, all 16 four-coordinate Fourier basis cases, and a full
twelve-coordinate Fourier/contact identity. At flat L=3 and unit field
radius the exact operator price was `4096/729`, with residual `3367/729`.
It detected lost cross-factor contact, scalar replacement, exchanged
suprema, and omitted squarefree subset multiplicities.

In addition, before reading the final verifier outputs, the reviewer wrote
and ran separate temporary exact implementations. They independently checked
the AP covariance identity for temporal periods 18, 36 and 54, including
reset diagonal values `3/5`, `21/17` and `93/65`; and checked a non-diagonal
12-generator contact with unequal weights against 144 expanded coefficients
and all 4096 multiplier column sums. Those temporary algebra controls were
not physical Haar integrals and are not additional claimed lattice data.

## Corrections and verdict

Review requested two corrections to the consolidated note: retain the
fundamental-to-adjoint tangent norm conversion, and explicitly identify the
mixed-color coefficient as a coefficient of `kappa_Delta`. Both corrections
are present in the hashed final note. Earlier review also required keeping
the final probe distinct from the original sources, the original body
distinct from the transformed value at zero, and the coefficientwise
supremum distinct from a pointwise norm. These distinctions are now explicit.

**PASS for the bounded result:** exact complete contact transport, local
weighted operator prices, the stated ordered-jet/support tests, the finite
thermal reset witness and the scoped failed small-contact embedding. No
unresolved mathematical objection remains within that stated scope.

**Keep the PR as a draft for maintainer integration.** This review does not
certify full original Intake, the complete interacting marked expansion,
root-tensor primitive admission, a rough relative denominator bound, forced
or score connected summability, changing-calendar closure, C15 completion,
or any score increase. No Lean build, GPU computation, physical Haar
quadrature or continuum/thermodynamic extrapolation was performed by this
reviewer. Repository checks and actual merge authority are separate gates.
