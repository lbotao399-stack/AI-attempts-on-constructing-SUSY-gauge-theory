# Interacting soft-mass response and the physical tuning trajectory

**24 November 2026 (Pacific user date). Human operator: Li Botao. Author: GPT-6 Astra Pro,
mass/extraction agent. Task: stage45-physical-closure-20261124,
[Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

The live issue was read before editing: it is open and assigned to
`lbotao399-stack`. This work owns only
`n1/research/stage45_20261124/mass/`. The input is canonical commit
`a573a6a4aab8412655530317e6e4fae2dac7e617`, tree
`c938d6df1f4907cc62a864e23e037947d3389358`. No score or shared ledger is
changed here. The route is ordinary Wilson gauge plus one adjoint
Wilson Majorana field, with the original thermal spin structure.

## Frozen objective and the first missing estimate

B08 requires a gauge-invariant renormalization condition for zero soft
gluino mass, existence of its interacting bare trajectory, additive
tuning control, and membership of that trajectory in the required
locality and physical-source domain. An interacting first-step zero is
insufficient unless its physical interpretation and transport are proved.
The complete C13 extraction and C12 admitted-input component retain
all source contacts and higher fermion degrees; they do not themselves
prove actual next-input membership or a physical mass trajectory.

The first missing mass estimate is uniform transversality of a specified
physical-resolution Ward condition with respect to the original bare
mass, together with a signed physical-source normalization on its entire
tuning interval. Bounds must be uniform in the cutoff, volume and number
of actual blocking steps. The derivative is a connected insertion of
the complete transported original scalar mass operator. It is not the
derivative of a selected quadratic reference alone.

## Concurrent evidence checked before selecting new work

All entries below are open pull-request evidence, not silently imported
canonical results.

| Source | Exact head | Relevant result and limit |
|---|---|---|
| PR 53 | `e4cb1f45343b6a95ae3d01983605a93c6eb9eaae` | A unique interacting first-step signed thermal mass root, volume-uniform quadratic and mass-derivative estimates, finite-volume separated Ward roots, and critical-size signed normalization. It leaves the physical interacting trajectory open. |
| PR 61 | `7a44ebc9390f7c99a4be9e8adf090a20d219eef2` | A small signed sufficient source window and spectral-tail bounds. It does not identify the critical mass. |
| PR 64 | `88f1891ae032b842649df4456ab73ad47d77da05` | The formal Wilson one-loop critical coefficient is strictly below minus nine twentieths; its magnitude exceeds the stated small sufficient window. No nonperturbative trajectory follows. |
| PR 66 | `ecf4bf18270a3bc73b8352c063baa08c694e0895` | Odd-source suppression and a local scalar description on a noncritical signed interval. This cannot be used as a massless physical trajectory. |

In PR 53 the files actually read include `one_step_mass.md`,
`c13_mass_bridge.md`, `exact_running_mass_kernels.md`, and
`signed_window/critical_mass_anchored_normalization.md` together with
`critical_mass_ward_gram_lower.md`. Its first-step root already includes
the full normalized lifted-Pfaffian mass covariance. Repeating that
derivation is not a new B08 result. Its critical-size sign estimate is
still extensive:

\[
 \log\frac{Z_{\rm abs}(m)}{Z_m}
 \le C_M N^4\beta^{-3/2}(1+\log\beta)^2,
 \qquad |m|\le M/\beta,\quad \beta=4\log N/K.
\]

The constants and notation in this display are those of that exact
source. It does not imply a cutoff-uniform normalization of the first
unsaturated physical singular pair.

Issue 69 separately owns the exact signed free transport, endpoint
precision and lifted gaps in `critical_closure_20261125/`; none of those
files is edited here. Issue 62/PR 64 owns the one-loop reproduction.

## New calculation and independent review plan

1. Derive the exact complete mass-response transport and connected
   derivative hierarchy from the existing normalized kernels. Retain
   every scalar and Grassmann coefficient and all original Ward contacts.
2. Test whether the existing real-mass admitted-input bounds alone imply
   mass transversality. An explicit local mass-dependent input tests
   this proposed inference without changing the physical Wilson claim.
3. Analyze a local reflected-forest auxiliary kernel that preserves the
   complete physical integral and removes the extra reflection-odd mass
   channels. A single global forest label must first pass a locality
   check; its higher connected coefficients cannot be dropped.
4. Give an explicit backward mass recursion only with all derivative and
   domain hypotheses stated. The actual interacting hypotheses remain
   the work to be proved, not an assumption earning B08 credit.

Every bounded theorem and obstruction will be separately identified.
The grouped free-mean theorem is reviewed independently in this
directory. Research acceptance requires a second agent's scope review;
no result here is represented as external human refereeing.

## Reviewed follow-up and precise scope

The following results are proved at their stated domains. Their
separate reviews do not assert completion of B08, C14 or C15.

| Calculation | Proved statement | Separate review |
|---|---|---|
| [Complete mass response](complete_mass_response.md) | Exact full-density derivative transport, the complete connected derivative hierarchy, all Ward contacts and the twelve-coordinate quartic-to-mass coefficient \(-1210/729\). A small real-mass cap alone does not control transversality. | [Coordinating-agent review](complete_mass_response_review.md), [source-agent review and finite replay](../sources/mass_response_and_reflection_review.md) |
| [Local reflected forests](local_reflected_forests.md) and [mixed-forest scalar reference](mixed_forest_scalar_reference.md) | Exact normalized auxiliary kernels, all sixteen independent local labels, all physical variables and sources, and explicit mixed-label reference bounds. The changed kernel's complete interacting comparison is still required. | [Source-agent review](../sources/mass_response_and_reflection_review.md) |
| [Complete mass chart](complete_mass_chart.md) | A holomorphic full free family with exact mass transport, scalar Gaussian factors, original sources and finite-volume winding terms; explicit lifted and grouped mass disks. | [Complete mass-chart review](../sources/complete_mass_chart_review.md) |
| [Primitive mass derivative](primitive_mass_derivative.md) | The complete admitted-input marked-series estimate, with all degree and source coefficients and the explicit factor \(32\sigma A_f/u_0\). Actual smallness of the full primitive mark remains a hypothesis until verified. | [Complete mass-chart review](../sources/complete_mass_chart_review.md) |
| [Backward mass graph](backward_mass_graph.md) | Exact backward graph and terminal-sensitivity bounds on the full grouped mass disk, conditional on the stated complete interaction response and domain membership. | [Complete mass-chart review, Section 7](../sources/complete_mass_chart_review.md) |
| [First-step complete parity response](first_step_complete_parity_response.md) | The complete connected correction and every complex-mass derivative are bounded by an explicit constant times \(g^2\), for the actual first Wilson step at identity coarse links and the declared elementary-source radii. | [Independent parity review](../sources/first_step_parity_independent_review.md) |

The last theorem verifies its full primitive envelopes directly. It
uses the actual finite-coupling scalar Hessian, including the complete
normalized-kernel corrections, and an exact constant fine Gaussian
reference with the whole hopping interaction retained. All compact
fine fields, the eighty original forest Haar variables per cell,
every retained Majorana degree, all elementary original source
coefficients and all their contacts remain. The source term enters
the primitive family once; the separately completed source slot of
the Majorana forest is zero in this representation.

With precisely the constants defined in that theorem, equations
(34)--(35) are

\[
\begin{split}
\|W(P(g);m)-W(P_0;m)\|_{\sigma/2}&\le C_*g^2,\\
\|\partial_m^n[W(P(g);m)-W(P_0;m)]_{m=0}\|_{\sigma/2}
 &\le C_*g^2\frac{n!}{R_m^n},\qquad R_m=\frac1{5184},\\
C_*&=\frac{32\sigma A_f}{u_0}
 \left[K_2+K_R+\frac{(K_1+K_2+K_R)^2}{\epsilon_{\rm P}}\right].
\end{split}
\]

The bounds hold uniformly in compatible finite volume for the
explicit positive coupling interval in equation (33). They concern
the entire connected coefficient norm, including its scalar term
and every higher fermion degree. The common exact scalar and free
Gaussian factors are recorded separately in the proof. The result
strengthens the previously cited quadratic-only first-step estimates;
it does not replace or recalculate the existing first-step mass root.

For an added analytic composite-source family, Section 7 explicitly
requires the total rooted constant-source activity, together with
the elementary family, to be at most \(\epsilon_{\rm P}/36\), a
complete compact coefficient cap for every composite, and the
recomputed support, incidence and weak-energy budgets. A bound
\(M_i\le1\) alone is insufficient. An original physical factor
\(1/g\) in a field-strength or current insertion remains in those
tests. Such a rescaled Gaussian source can depend on the gauge
Gaussian variable; the elementary-source parity identity cannot
automatically be imposed on that physical dictionary.

The mass lane also independently reviewed the full source covariance
and terminal-density interfaces in
[grouped_covariance_sources_review.md](grouped_covariance_sources_review.md)
and [terminal_source_interface_review.md](terminal_source_interface_review.md).
Those reviews distinguish the exact pointwise density translation
from a representative valid only after the final Berezin integration.

## Remaining physical trajectory obligation

The actual later interacting outputs must satisfy the complete scalar,
fermion and physically rescaled source domain. Their complex-mass
response must obey the backward graph's derivative assumptions, with
all six mass channels and all higher fermion contributions retained.
A specified physical-resolution Ward condition still needs a signed
normalizer, uniform transversality and an admitted terminal graph.
Neither the first-step estimate nor the free mass chart supplies
these missing multiscale hypotheses. The assessed Wilson score stays
40; this packet assigns no completion credit toward 45.
