# Independent review of the original Ward interval packet

24 November 2026, America/Los_Angeles, project attribution.
Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/quartic_reference_review`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/quartic_full_space_review`.
Task C14-wilson, Issue14/PR80, bounded physical mass interface.
The original PR75/Issue15 condition and the separate Issue104
relative-conditioning problem retain their existing ownership.

**Decision: accept the original-prescription finite interval theorem
and its conditional coefficientwise stability statement at the scopes
specified below.** The two admitted compact-limit brackets are at
\(N=48\) and \(N=96\), with \(t=N/3\). The \(N=24\) result is an
algebraic formula certificate outside the imported mass window.
No numerical positive-coupling threshold or critical running trajectory
has been established, and no milestone point follows.

This is a separately attributed AI mathematical review. It is not
external human refereeing or proof-assistant verification.

## 1. Exact reviewed files and exclusion of my own contribution

The final author proof is
[original_ward_refinement_interface.md](../original_ward_refinement_interface.md),
Git blob `81d58761c4040b5eb3b83fe41916cf15d2def01c`.
The executable and certificate pins are:

| File | Git blob |
|---|---|
| `certify_original_ward.py` | `d244fb7d1bb45e634053ae45aaf57ee6595fc627` |
| `verify_original_ward_formula.py` | `4403ce41e029f7de09a554a253ad6b6dd55e6c63` |
| `original_ward_N24_certificate.json` | `01f6924f5c5c3601e9a38019b5efda7b45d9966e` |
| `original_ward_N48_certificate.json` | `61c66e8e111f4bc5bbc25730fd0278dc513036a4` |
| `original_ward_N96_certificate.json` | `79caf9354a52cf0470bb167093a8d0ca45b7e21a` |
| `original_ward_formula_certificate.json` | `3e7040ef47a7fbed710d9dbbffb42f99304cc140` |

I suggested the additional finite lower bound in the author's
(19a)–(19c) and wrote
[log_running_incompatibility.md](log_running_incompatibility.md),
blob `b8bfe9e1b732e60b145362065d1044b1f63c6c7c`.
Those new inequalities are **excluded from my independent acceptance
of my own work**. The coordinating agent separately reviewed and
accepted them in
[log_running_independent_review.md](log_running_independent_review.md),
blob `10ee25b5b1291687350b7f31ac753772e17fbfd6`.
The main author's independent check is also explicitly attributed.
The remaining author derivations and the full interval/stability
certificate are the subject of this review.

## 2. Original condition, normalization and source imports

I read the original PR75 condition at
`437bce05fdfb2d49052d14d78b1ffa0555028145`,
README blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
It uses the full \(\chi=\chi^E+\chi^B\), the local \(S_0,T_0\), the
centered temporal difference, the two original complete spinor traces,
and \(t=N/3\). The author preserves precisely this data. Its attribution
to Claude Code, `claude-fable-5-2`, under Li Botao is retained.

I independently fetched the PR81 source at
`43e9be571916c970549ea327bff3f362dd98b2b1`,
`wilson_compact_ward_root/README.md`,
blob `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`,
and the PR53 thermal curvature theorem at
`548321c0d44bf166c895ad11d69bf25978425a54`,
blob `78660ef0b2ac44ae17358003af91832cd066a2a1`.
The complete curvature covariance and original free Wilson inverse
in PR81 equation (4) give the author's coefficient normalization
\(\lim_{g\downarrow0}(s_i,\tau_i,c_i)/(12g^2)\).
The factor twelve is the full spin trace times all three adjoint
colors. Its square multiplies the determinant and cancels from the
Ward quotient. The code differentiates in the original bare mass,
not in \(N^4m\): its initial mass derivative is exactly one.

The original compact harmonic curvature residue is present. The
certificate is not obtained by deleting torons or by replacing the
compact limiting covariance with a Gaussian lacking its harmonic
part. The magnetic-spectator, point-split PR53 condition is explicitly
identified as a different observable and is not substituted for PR75.

All eighteen declared author input mirrors have the exact remote Git
blob hashes recorded in the source manifest. This integrity check is
separate from the mathematical comparison above.

## 3. Complete finite coefficient algebra

I independently checked the periodic and antiperiodic scalar time
kernels and their centered differences. The nonzero spatial-mode
electric numerator is
\[
-(3-w/2)w(2+w)+(2+w)\sum_i\sin^2q_i/2.
\]
It is obtained from the entire electric Laurent numerator before
discarding any contact-supported remainder at a separated time.
The code's evaluation times, including both current neighbors, lie
outside that contact support. The exact \(N=12,t=4\) check does too.

For two time kernels the centered difference obeys the exact product
identity with one averaged factor and one difference factor.
Their average factors are \(\cosh E_{\rm g}\) and
\(\cosh E_{\rm f}\), and their second centered differences are
\(\sinh^2E_{\rm g}\) and \(\sinh^2E_{\rm f}\) times the respective
kernel. This gives all three product-difference expressions in the
interval code, including the terms from electric-magnetic crossings.
The two complete current identities
\(s_1+2\tau_1=\partial_0^c c_2\) and
\(s_2+2\tau_2=\partial_0^c c_1\) are preserved term by term.

At zero spatial momentum, the nonconstant temporal electric
frequencies contribute \(-3/N\) to the three-plane sum after the color
trace is divided by three. The true harmonic residue adds \(1/N\);
the full electric and magnetic sums are therefore \(-2/N\) and
\(1/N\), respectively. Substitution in the same original spinor
formula gives the six entries in author equation (8), with no
missing electric contact.

The exact \(u=1+m\) formula
\[
F(t)=\frac{u^t\sum_{j=0}^{t/2-1}u^{2j}}{1+u^N},
\qquad
\partial_0^cF(t)=-\frac{u^t+u^{2t}}{2u(1+u^N)}
\]
is valid at the executed even \(t=N/3\), including \(m=0\).
It avoids division by \(\sinh E_{\rm f}=0\).
At \(m=0\), the full zero-spatial contribution to the normalized
\(c_2\) is \(3/(2N^4)\). The harmonic part alone cancels between
electric and magnetic terms there; the nonconstant temporal electric
contribution remains. The author makes this distinction correctly.

The author's separate algebra implementation checks all 1,080 full
Clifford words and all six plane pairs before momentum substitution.
Its spin trace is normalized by four; the complete factor four is
restored by the normalization in the main theorem. Its period-twelve
kernels use finite Chebyshev polynomials in \(\mathbb Q(\sqrt3)\)
and actual time differences, so they do not reuse the interval
implementation's square-root/geometric-image calculation.
This is a different exact algebra implementation by the same author,
replayed by this reviewer.

## 4. Integer interval arithmetic and complete mode sums

I checked the interval operations, including negative reciprocals,
squares across zero, square roots, powers and first derivatives.
Each endpoint is rounded outward with the common denominator
\(2^{192}\). The square-root upper endpoint is increased exactly
when its integer square is below the upper radicand.
The quotient derivative includes both denominator terms.

Machin's identity gives the complete rational enclosure of \(\pi\).
Each reciprocal-arctangent remainder is bounded between consecutive
partial sums. The cosine Taylor calculation is on \(|x|\le2\), and
the exact inequality
\[
2^{130}\,2^{192}<130!
\]
bounds the omitted term by less than one interval unit.
The exact zero and unit endpoints and the reflection identities
cover every required spatial cosine.

The signed-permutation multiplicity is
\(3!/\prod_v(\text{multiplicity of }v)!\), multiplied by two for
each coordinate away from zero and the half-period.
The complete sums count \(N^3\) spatial momenta:
455 orbits for \(N=24\), 2,925 for \(N=48\), and 20,825 for \(N=96\).
Every temporal mode is included through its exact finite image
identity. No momentum tail is discarded. The large original field
counts in the certificates describe the full finite lattice; the
program computes its analytically reduced momentum sum and does not
claim to assemble a billion-dimensional interacting matrix.

## 5. Accepted brackets and real coefficient stability

The complete exact enclosures give:

| Period | Bracket for \(N^4m\) | Uniform lower bound for the limiting mass derivative |
|---|---|---|
| \(24\) | \((-958,-954)\) | \(1.020271795676\) |
| \(48\) | \((-813,-809)\) | \(1.005250772957\) |
| \(96\) | \((-781,-777)\) | \(1.001315835496\) |

The corresponding normalized determinant intervals are strictly
positive, and the endpoint mass intervals have the asserted opposite
signs. The decimal values are outward enclosures of exact rational
interval endpoints, not floating-point evidence.

The \(N=24\) bracket is outside \(|m|\le1/2592\).
Its result is accepted as an algebraic certificate for the displayed
complete formula, without importing a compact-limit theorem outside
its proved mass domain. The \(N=48,96\) brackets lie inside that
domain. The fixed-period compact \(C^1\) convergence from PR81
therefore supplies sufficiently small positive couplings at each
of those two fixed periods for the actual original determinant,
endpoint signs and simple root. No numerical value of those coupling
thresholds is given.

For the original real physical amplitudes, a uniform
\(1/(100N^8)\) error in each normalized coefficient and in each of
its first bare-mass derivatives is a sufficient condition.
The program independently enlarges all twelve interval entries.
It reevaluates the full quotient, determinant and quotient derivative;
it does not assume a correlated error cancellation or a first-order
linearized quotient. The enlarged \(N=48,96\) derivative intervals
still lie above \(1/2\), and both endpoint signs persist.
The conditional interacting statement is therefore correct.

This statement is for the original real \(C^1\) mass amplitudes on
the displayed intervals. It is not a stability theorem for arbitrary
complex perturbations, nor a proof that the required error bound
holds at logarithmically running coupling.

## 6. Remaining source and coupling scopes

The source's full fixed-period convergence is sufficient for the two
fixed-period conclusions. Three finite brackets do not prove an
all-period asymptotic statement; the author's ordered refinement
formula is properly imported from PR81.

I read PR53's quantitative simultaneous comparison at its exact pin.
It has error dependence \(\exp(CN^4\log N)/\sqrt{\log(1/g)}\) in the
stated domain \(g\le\exp[-\exp(N^5)]\).
The author's equations (14)–(16) correctly compare this sufficient
majorant and that domain with the prescribed logarithmic running.
They are not asserted to be necessary bounds on actual interacting
coefficient errors. Adding finitely many full electric leaves and
current terms preserves the stated functional dependence of the
polynomial-minor majorant, without changing its proved coupling
domain or treating its different observable as the PR75 condition.

The mass-domain comparisons with \(|m|\le1/216\) and the older
\(|m|\le1/(54N^2)\) are properly labeled arithmetic comparisons.
They do not import additional coupling or conditional-normalization
hypotheses. The modern positive original partition and complete
absolute source estimates do not supply a lower Ward determinant
or a relative residual bound.

The actual signed PR81 channel estimate in author (17) is distinct
from the ordered leading formula. I verified the numerical factor
\(5C\cdot146279772979200/(9K_0^2)\) and the exponent in (18).
The additional finite discrepancy (19a)–(19c) has the separate
coordinating-agent acceptance linked in section 1.
No conclusion here rules out a properly displaced interacting mass
trajectory or completes the relative problem in Issue104.

## 7. Replays actually executed and final disposition

I copied both frozen checkers to a temporary directory, then executed
three instances of `python -B certify_original_ward.py` with
\((N,\text{lower},\text{upper})=(24,-958,-954),(48,-813,-809),
(96,-781,-777)\), and one
`python -B verify_original_ward_formula.py`.
Every program returned successfully. All four regenerated
certificates were byte-identical to the pinned author certificates.
The exact second replay includes all 36 value/derivative results
at \(N=12\), \(m=-1/2592,0,1/2592\).

The initial wrapper's final all-file guard detected the author's
concurrent one-sentence clarification \(N^4\ge2592M\) in the prose
lower-bound paragraph. All four scientific certificate comparisons
had already passed. I verified that reverting precisely that
sentence reproduces the old proof blob, and a follow-up integrity
check confirmed the final proof and every unchanged executable and
certificate pin. No science result or numerical interval changed.
This is documented transparently in
[replay_receipt.json](replay_receipt.json),
blob `cfa939ac91f8f0a934eb028703cde8f2ce23cf34`.

No interacting compact gauge integral was numerically evaluated.
The finite replays certify their exact finite sums and perturbation
inclusions. The analytic fixed-period conclusion uses the pinned
compact-limit theorem. A controlled interacting critical trajectory,
its relative Ward response and the required common source/locality
domain remain open. B08, C14 and C15 receive no completion credit
from this packet.

Signed: ChatGPT, GPT-6 Astra Pro,
`/root/quartic_reference_review`.
