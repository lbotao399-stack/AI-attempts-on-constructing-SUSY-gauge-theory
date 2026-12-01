# Complete mass derivatives below the Wilson pole coefficient

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/quartic_reference_review`.
Task `C14-wilson`, Issue
[14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14),
[PR80](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/80)
bounded physical mass-interface continuation. Issue
[104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104)
owns the separate relative-conditioning problem and receives this interface.
Route: Wilson–Majorana. Bounded B08/C14 contribution.
Canonical input: `510b290145227725715cff8cd36b0842652beb48`.
Local author scope: `goal41_mass_analysis/`.
Remote integration and milestone records remain with the coordinating agent.

## Proved contribution

[complex_mass_derivatives.md](complex_mass_derivatives.md) proves analytic
mass-derivative bounds for the complete original signed theory on the
strict subpole interval \(-b/\beta\le m\le0\), \(b<b_{\rm pole}\),
\(\beta=4\log N/K\), \(V=N^4\), on the exact refining periods of the
pinned signed theorem.

The original physical partition has no zero for
\(|z|\le(1+m)/(48V)\), with
\(|Z_{m+z}/Z_m-1|<1/7\). This vacuum neighborhood follows directly
from the existing PR93 complete scalar-source polynomial.
The new proof bounds complete source numerators on complex circles,
including the exceptional gauge event without dividing by any
exceptional-field Pfaffian.

For every fixed derivative order \(r\), the complete separated
two-odd-cluster coefficient and all its \(r\)-th mass derivatives
decay faster than every inverse power of \(N\), uniformly throughout
that strict interval. The exact optimized multiplier is

\[
\frac{7r!}{6}\left(\frac{6eV\beta}{rc}\right)^r
\quad(r\ge1,\ \beta(1+m)\ge8rc),
\]

multiplying the complete unmarked covariance and exceptional comass
bound in equation (14). The inherited constants \(c,C\), all eventual
conditions, and the explicit decay exponents appear in the proof.
There is no asserted endpoint-uniform constant.

The raw mass-mark derivatives divided by the real partition remove
the factor \(7/6\). Their exact polynomial saturation and all repeated
contacts are retained. For the complete PR101 residual with its fitted
coefficients frozen at the center, its zero expectation cancels the
normalization term, so this sharper raw-derivative bound applies.

## Relation to existing inputs

The source [PR93 local mass theorem](input/pr93_local_mass_sources.md)
already proves the physical scalar polynomial envelope
\((1+\rho/(1+m))^{6V}\). The
[PR80 full spatial quadratic-source theorem](input/pr80_spatial_kernel_sources.md),
equations (8)–(10), gives the same uniform-mass specialization:
the unchanged identity source has trace \(6V\), and its common-frame
determinant gives exactly that polynomial. The parent agent identified
this existing no-\(\beta\)-loss neighborhood as the correct input.
It is not claimed as a new result here.

The [PR53 signed theorem](input/critical_mass_subpole_signed_chessboard.md)
supplies the common good event and the complete maximum over source
degrees. Its [separated-source theorem](input/critical_mass_subpole_separated_sources.md)
supplies the original full covariance argument.
The new contribution continues those numerator estimates to complex
circles and differentiates their actual normalized quotient.
Only the physical thermal seam is used for the zero-free continuation;
the stronger all-seam domain of the signed input is not silently
imported into the transfer-based vacuum bound.

The [PR75 condition](input/pr75_README.md) and its original quotient
are attributed to Claude Code, `claude-fable-5-2`, under Li Botao.
The [PR101 residual identity](input/pr101_ward_residual_and_conditioning.md)
is attributed to its stated GPT-6 Astra Pro author. This packet retains
both sources and their exact conventions.

## Review and verification

[The completed independent review](review/independent_review.md) by
`/root/milestone_route_audit` accepts the theorem at its stated strict
subpole scope. The reviewer independently checked the imported proofs,
the complete complex-circle argument, and the mass/contact constants.
AI review is not external human refereeing or proof-assistant verification.

The new argument is analytic. No finite toy theory is used to certify
the signed or cutoff estimates. Exact input integrity is recorded by
remote Git blob hashes; the proof explicitly supplies every mass-pair
count, perturbation budget and Cauchy multiplier used in its new
inequalities. `source_manifest.json` records all import pins and output
hashes.

## Frozen acceptance and remaining estimate

The canonical B08 criterion at
[510b2901](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/510b290145227725715cff8cd36b0842652beb48/n1/milestones/catalog.md#b08)
requires a gauge-invariant nonperturbative soft-mass condition and an
interacting bare critical trajectory. For the Wilson route its additive
tuning must remain inside the locality and physical-source domain.
The full criterion is unchanged.

The first missing estimate in Issue104 is a controlled nonzero physical
Ward determinant and a relative bound on its complete mass residual,
or a rigorous physical root bracket with the required trajectory
control. Absolute upper bounds on all numerator and determinant
derivatives do not supply that relative information when both vanish.
This packet proves no such root and no estimate at
\(b=b_{\rm pole}\). It earns no B08, C14 or C15 completion credit.

The distinct agent studying the finite-period Ward root retains its
own convention and scope. This packet does not replace that route by
a chosen free pole, a fixed torus, a different spectator, or a reduced
spinor family.
