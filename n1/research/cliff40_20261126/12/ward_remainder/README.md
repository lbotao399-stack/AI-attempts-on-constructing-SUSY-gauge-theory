# Complete first-step remainder and its Ward response

26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, odd_calendar agent.
Issue 146 / Cliff40-12; Wilson–Majorana; unchanged gate C15.
Parent PR167: `9ce8a0d8426c15488b61b60059a7ffa06b4021a0`.
Original main: `aac65b7e7e20d09d761487254c62fb962c06301c`.
Prior coefficient science: `3c92ebe98b97760e2f42b88dafa5c57f697938cb`.

This continuation supplies an explicit estimate for the **entire
prescribed Ward response of the actual first-step C13 remainder**.
The proof uses the accepted complete analytic output norm, rather than
assuming a new marked-activity budget. The original scalar body,
all retained degrees, all original sources, and all four open spinor
positions remain.

## Quantitative result

Use the existing extraction exponent `a_ext`, the original coarse
analytic radius `rho`, and the admitted Cayley radius
`r_C=min(rho,1)/24`. For `0<delta<a_ext`, the full bound is

\[
\begin{aligned}
&\|gQ_\xi(\text{entire remainder})\|
 _{a_{\rm ext}-\delta,\,2,\,r_C/2,\,\text{all sources and }\xi}\\
&\quad\le
\left[\frac{16g^2}{r_C}
      +\frac{49896e^{3(a_{\rm ext}-\delta)}r_C}{\delta}\right]
\|\text{entire remainder}\|
 _{a_{\rm ext},\,2,\,\rho,\,\text{all sources}}.
\end{aligned}
\]

The input norm uses the original exponential coordinates. The output
uses the literal Cayley chart about identity coarse links. Its
coefficient-domain inclusion is proved in the accepted C13 source.
The retained radius stays **two**, and all original-source radii stay
fixed. The complete coefficient list of the commuting test spinor
`xi` is included; it is not a bound for one selected spinor.

The proof gives every constant and root payment:

| Contribution | Explicit payment |
|---|---:|
| Exact left Cayley Jacobian, full color/spinor multiplication and analytic differentiation | `16 g^2/r_C` |
| One clover shift, complete retained differentiation and support reserve | `49896 exp(3(a_ext-delta)) r_C/delta` |
| Distinct clover root offsets | `33` |
| Extra vertices of each attached clover leaf | At most `3` |

For `delta=a_ext/2`, the coefficient in the second row is
`99792 exp(3a_ext/2) r_C/a_ext`. The complete first and second momentum
readouts cost respectively

\[
\frac1{2r_Ca_{\rm ext}},\qquad
\frac1{r_Ca_{\rm ext}^2}
\]

times the resulting Ward norm. These bounds include the full six mass
readout matrices and all 640 dimension-four spinor response entries.
They supply the remainder term in the
[prior coefficient theorem's equation (21)](../ward_coercivity/full_ward_coefficient_conditioning.md).

## Actual first-step specialization and limits

The right side is supplied by accepted C13 equation (12), with the
**local-staircase** complete constant `epsilon_full,E(g)` from the
reference-budget equation (23). The accepted connected estimate also
gives `epsilon_guarded(g)<=sigma/2` on its specified nonempty domain.
The source's alternative stationary-Haar and stationary-Hessian terms
are not added. Smaller compatible tori use accepted C13 equation (18).

This is a finite, volume-uniform estimate for the actual complete first
Wilson block. Its underlying fine integration is over the entire
compact field space. The analytic statement is about the identity-centered
coarse chart; it is not a supremum over arbitrary coarse chart centers.
The finite-torus and bulk readouts retain their thermal, winding,
parameter-gradient, and cover comparisons. No nonzero globally constant
thermal parameter is used.

The supplied majorant contains the source's `g^(-2)` reference cost and
does not prove a small physical Ward defect. The complete induced
variation and normalized gauge-law comparison, later-depth admission,
physical mass selection, and strict irrelevant contraction remain open.
No criterion, score, or route status changes. No Lean proof is claimed.

## Files and replay

- [remainder_response.md](remainder_response.md): full analytic proof, actual source specialization, readouts and scope.
- [verify_remainder_response.py](verify_remainder_response.py): exact coordinate, source, geometry and readout checks.
- [remainder_response_certificate.json](remainder_response_certificate.json): exact results and negative controls.
- [source_registry.json](source_registry.json): nine immutable proof inputs, verified Git blobs and SHA-256 hashes, and separate nonduplication comparisons.
- [CONTINUE.md](CONTINUE.md): remaining estimate and handoff.

From the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/12/ward_remainder/verify_remainder_response.py --check
```

The author used Python 3.12.14 and SymPy 1.14.0. The program verifies
all source bytes, reconstructs the complete rational matrix identities,
checks 65,536 retained/source monomials and 5,000 full momentum identities,
and requires byte equality with its saved certificate. It does not run
the full first-step construction or prove its uniformity numerically;
the analytic supplier is imported at its exact accepted scope.

## Separate kernel-contact companion

The coordinating root's
[complete kernel-contact proof](kernel_contact/complete_coefficient_contact.md)
supplies a full odd Majorana kernel-contact estimate directly in the
W5 coefficient-value norm, retaining its explicit test-spinor sum.
It is a different map and norm from this C13 action-remainder estimate.
Neither result establishes a free norm embedding or a complete physical
conditional-law comparison between them. Its files, proof inputs,
verification and review remain separately attributed.
