# Complete physical source, Ward and scalar results toward 41

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI system: ChatGPT, GPT-6 Astra Pro. Authors and distinct internal AI
reviewers are named in the linked files.

Task [Issue107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107),
under [Issue104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104).
Scientific input: `2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb`, tree
`31587ec76d6ec217afda33809b1576a5ffdf16d3`. Work branch:
`codex/n1-stage41-physical-20261125`, targeting the existing canonical
research branch. Initial durable checkpoint:
`c61d0de085d47a0e41ef09345b3e9d5fa0b418a2`.

The reviewed input score is **40**. These bounded physical results do not
establish the requested **41**. The full B08, C14, C15 and C18 acceptance
statements remain unchanged; see the [criterion review](final_criterion_review.md).

## 1. The complete original canonical source functional

The [source proof](sources/complete_canonical_curvature_bound.md), on the
original thermal torus with \(N\ge3\), keeps every original Majorana
degree, arbitrary joint spacetime gauge
coefficients, coincident contacts, saturation and the original radius
\(h=2\). With the original volume \(V=N^4\), the displaced mass
\(m'=|m|+64/V\) gives the exact diagonal and degree bounds

\[
\|(H'^{-1})_{xx}\|\le\frac{511}{384},\qquad
\frac{(511/128)^k}{2^{2k}}=
\left(\frac{511}{512}\right)^k\le1.
\]

Here \(H'\) is the complete scalar Wilson form at that positive
comparison mass, as in the pinned PR97 input. The entire canonical
functional has the bound

\[
\|\langle Q\rangle_m\|_\rho
\le
\exp\!\left[\frac{384+12V[-m]_+}{1+m}\right]
\|Q\|_{2,\rho},\qquad m>-1.
\]

The polynomial \(Q\), its external radii \(\rho\), and the two complete
norms are the original source conventions specified in the proof;
\([-m]_+=\max(0,-m)\). On \(|m|\le1/2592\), \(m\ge-A/V\), the
right-side constant is at most
\(\exp[2592(384+12A)/2591]\), independent of volume. At \(m\ge0\),
the separate comparison \(m'=m+2/V\) improves that constant to
\(e^{12/(1+m)}\).

The original four-leaf curvature normalization gives

\[
\mathbb E_{m'}|F_{\mu\nu}(x)|^2\le78\log2\,g^2,
\]

for all six planes. This retains the two-clover \(g^2\) factor before
integration, also for coincident clovers. The theorem includes every
mass derivative through the original physical zero-free disk
\(|z|\le(1+m)/(48V)\), with \(|Z_{m+z}|\ge6Z_m/7\).

The six original Ward coefficients obey the resulting explicit
curvature-weighted bounds. Sourceful perturbations retain every
linear and quadratic source jet; an unweighted pure source contact
does not acquire a \(g^2\) factor. Physical-resolution source
generating polynomials still pay their actual primal coefficient norm.
The critical shifted interval is not the shallow window above.

## 2. The original Ward determinant and physical mass response

The [reflection and spectral proof](mass/physical_ward_reflection_and_spectrum.md)
uses the full compact Wilson change of variables, all four temporal
clover leaves and the thermal seam. It proves

\[
\delta(N-t)=-\delta(t),\qquad P(N-t)=-P(t).
\]

For even \(N\) and separated midpoint supports,
\(\widehat\delta(N/2)=P(N/2)=0\), including every uniform mass
derivative. The original prescription stays at \(t=N/3\).
The complete two-step strip formulas express its determinant in
the signed electric/full-current matrix elements and the exact
transfer factor \(\lambda_s^2-\lambda_r^2\). No sign follows merely
from a positive contact or from positivity of the transfer.

The [thermal-state proof](mass/thermal_state_mass_response.md) concerns
the original kinetic-centered transfer \(T_m\) on its full fixed
physical Hilbert space. For its normalized state it proves

\[
\rho_m=\frac{T_m^N}{\operatorname{Tr}_{\rm phys}T_m^N},\qquad
\|\partial_m\rho_m\|_1\le\frac{3N^4}{1+m},
\]

and, for \(-1<m<m'\),

\[
\|\rho_{m'}-\rho_m\|_1
\le\min\left\{2,3N^4\log\frac{1+m'}{1+m}\right\}.
\]

The trace norm sums the singular values on the complete physical
space. This is an actual-model estimate for bounded physical tests.
It includes the full normalization subtraction, does not require a
transfer spectral gap, and keeps the separate derivative of a
mass-dependent insertion. Uniform bounds for the original marked
clover kernels and a relative Ward determinant estimate remain open.
The original Ward condition remains attributed to Claude Code,
`claude-fable-5-2`, under Li Botao, in PR75.

## 3. The entire scalar part of one actual blocking output

The [scalar proof](scalar/complete_first_output_scalar.md) applies
the exact original frozen split to the entire scalar coefficient.
It includes the stationary action, frozen Gaussian determinant,
stationary fine Pfaffian, Haar density, guarded Jacobian and complete
interacting logarithm. It proves an explicit scalar GOOD admission
test on the stated full-link tube around a flat background, with the
original next positive reference.

The exact identity vacuum stays outside as its original factor;
all noncentral flat-holonomy dependence remains. Only the proved
gauge-covariant Gaussian trace atoms enter the winding estimate.
The entire interacting logarithm is instead controlled by its
complete small-activity norm, including its flat value.

Full fine-linear forces, completed-square constants, and centered
pair exponentials retain unequal successive Gaussian widths. For
the prescribed running sequence the exact substitutions are

\[
g_N^2=\frac{K_0}{\log N},\qquad
\left|g_{N/3}^{-2}-g_N^{-2}\right|=\frac{\log3}{K_0},\qquad
\frac{g_{N/3}^2}{g_N^2}\le2\quad(N\ge9).
\]

This establishes the stated scalar component of an actual admitted
output, including the bare first step. The intrinsic curved domain,
global compact envelope, full fermion and source radii, and the
physical critical trajectory remain separate admission requirements.

## 4. Exact verification and separate review

| Packet | Exact replay | Distinct internal AI review |
|---|---|---|
| Complete source functional | [Program](sources/verify_complete_canonical_curvature.py) and [certificate](sources/complete_canonical_curvature_certificate.json) | [curved_scalar review](sources/independent_review.md) |
| Physical Ward and state response | [Program](mass/verify_physical_ward_reflection.py) and [certificate](mass/physical_ward_reflection_certificate.json) | [root review](mass/independent_review.md) |
| Complete first-output scalar | [Program](scalar/verify_complete_first_output_scalar.py) and [certificate](scalar/complete_first_output_scalar_certificate.json) | [mass review](scalar/independent_review.md) |

The finite checks execute their declared algebra and actual finite-link
identities. They do not compute the interacting Ward determinant or
prove analytic uniformity by sampling. The distinct mathematical
reviews are internal AI reviews, not external human refereeing or
formal proof certification.

[Work specification](work_packet.md) · [Continuation](CONTINUE.md) ·
[Verification manifest](verification_manifest.json).
