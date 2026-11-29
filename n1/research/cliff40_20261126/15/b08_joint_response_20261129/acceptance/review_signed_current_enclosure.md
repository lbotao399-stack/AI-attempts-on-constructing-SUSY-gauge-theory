# Independent analytic review of the complete signed physical enclosure

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/joint_acceptance_34`.
29 November 2026 UTC. This is a distinct internal AI review, not
external human refereeing or formal proof verification.

**Decision:** the signed determinant and two-history numerator
enclosures are correct on their stated finite-regulator domain.
They supply no evaluated physical center, sufficiently small
covariance error, determinant exclusion, admissible mass, or
all-cutoff tuned family. New completion credit is zero.

## Reviewed bytes and independent replay

Scientific input: PR 215, commit
`3734fd7bf60dbc9dc1726117697a5f45b7d5882e`, tree
`5c81c9901a8c01cd089e402efe9a649f49f95eae`.

| Reviewed file | SHA-256 |
|---|---|
| [Physical proof](../physical/full_signed_current_enclosure.md) | `62063fb0cc8dc83e6c9ff7a96a8a5ebf40911ac5a472407a4711843aebf5a3a8` |
| [Exact verifier](../physical/verify_signed_current_enclosure.py) | `a4274c05f2bd3dac3e86610aec9e2324cea29d707dda54b1c8dc7813acd8b2e0` |
| [Author receipt](../physical/verification_result.json) | `c58c56f31f49b8228552abec40f3f11c66bfaa36574649cf437c3d46350a00e8` |

I read the complete proof and verifier and independently matched all
six immutable source copies to a freshly fetched, untruncated input
tree containing 4,311 entries and 3,727 blobs. The identities and
byte checks are recorded in [supplier_independent_audit.json](supplier_independent_audit.json).
I independently executed the final verifier. Its four exact auxiliary
method groups pass, and stdout equals the frozen author receipt byte
for byte. See [physical_independent_replay.json](physical_independent_replay.json)
and [physical_reviewed_bytes.json](physical_reviewed_bytes.json).
The six source checks are provenance checks; this replay adds no
scientific groups and evaluates no Wilson integral.

## Calculations and domains checked

1. Every column is normalized by the same complete original
`N^3 Z_N c_2(t)` signal. At `N=36,t=12`, width-eight sources leave
thermal powers `4,16`, or half powers `2,8`. The inequalities stay
valid at every admitted period, including odd periods, after the
common fixed-parameter conversion proved in the kernel note.
This conversion is not differentiated as though it were constant.

The divisor `1-c_1^2/c_2^2` is strictly positive. Equality in its
full two-column Gram would make the whole weighted current a
`gamma_0` eigenvector with eigenvalue `+1` or `-1`. Injectivity and
dense range transfer this equality to the complete current mark.
The original coherent adjoint

\[
\gamma_0^*(-C\gamma_0)=-(-C\gamma_0)\gamma_0
\]

then forces the opposite eigenvalue for the same nonzero mark.
This is impossible. The clarification after equation (4) therefore
justifies the division without adding a physical restriction or a
new acceptance award.

2. The four actual source placements used in equations (8)--(9)
have coefficients `+1/4,-1/4,-1/4,+1/4` and separations
`t,t+6,t-6,t`. Translation preserves the original odd-source order
and antiperiodic continuation. Since `t-6>=6`, every original
two-step strip remains separated. For the complete `S_0,T_0`
sources the Gram entry is the negative second difference; for
the electric and magnetic current differences it is the positive
second difference. Their two coherent adjoint signs differ.
Both heterogeneous orientations are retained in equations (9)
and (14). I checked the factors `1/8`, the coincident factor `1/4`,
and the original negative sign of the bare `S_0,S_0` correlator.

3. The full source identities give exactly

\[
S_0=\gamma_0(\chi^B-\chi^E),\qquad
T_0=\gamma_0\chi^E.
\]

Expanding both norms gives coefficient `-4` for the signed
electric/magnetic interference in equation (12). Expanding the
two-source Gram determinant cancels the electric square and the
two mixed electric terms, leaving exactly the electric/magnetic
determinant in equation (13). Its positivity supplies no numerical
upper bound. No source constituent has been dropped.

4. For the determinant, direct use of the original source dictionary
gives the minus sign in equation (15):

\[
\frac{c_1\tau_2-c_2\tau_1}{c_2^2}
=-\left\langle\gamma_0[\chi]-\frac{c_1}{c_2}[\chi],
 [\partial_0^c T_0]\right\rangle.
\]

The displayed full source combination is used in the whole physical
space. No state space is restricted. Expanding its first and second
reconstruction moments yields equation (17), including the
coefficient `-2c_1/c_2` of the independent mixed `gamma_0` moment.
That mixed moment is not replaced by its zero-time ratio times the
ordinary moment. Applying the centered three-column determinant
with norm `1-c_1^2/c_2^2` then gives exactly equation (18), including
its sign and both denominators.

5. The numerator has two independent complete histories. The left
antisymmetric tensor paired with one ordered right tensor gives
the numerator once; antisymmetrizing the right tensor doubles it.
Each antisymmetric squared norm is twice its two-column determinant.
Thus equation (19) requires its displayed `1/2`, and squaring the
numerator removes exactly the two factors of two in its covariance
factors. Equations (26)--(27) consequently have no missing residual
factor of two or four.

The corresponding multiplier is

\[
\frac1{[3+4\sinh^2 E][3+4\sinh^2 E']}.
\]

The two spectral variables belong to different histories. This
must not be replaced by the one-history squared multiplier. Its
square acts separately on each factor, which explains the two
separate squared convolution moments in equation (24). A squared
residual retains four original integrations. The first tensor
moment in equation (23) is strictly positive because its complete
antisymmetric current is nonzero and the product multiplier is
everywhere positive. Its center therefore has the sign of the
unevaluated coarse mixed entry. This is distinct from its
nonnegative covariance variance, which may vanish; neither fact
evaluates that mixed sign or supplies a determinant lower bound.

6. The further identity `S_0=gamma_0 chi-2T_0` cancels the two
electric/electric tensor terms with coefficients `-2,+2` in
equation (27a). It also gives

\[
\frac{s_2\tau_1-s_1\tau_2}{c_2^2}
=\frac{(\partial_0^c c_1)\tau_1
       -(\partial_0^c c_2)\tau_2}{c_2^2}.
\]

The source Gram factor is unchanged: expanding the total current
in equation (27b) recovers exactly equation (13). The two actual
electric mixed readouts in equation (27c) remain signed and
unevaluated. This cancellation is not a small-error estimate.

7. The complete Ward-defect substitution is used only after the
entire unfixed physical strip is integrated. It does not replace
an unintegrated cubic source by a linear polynomial. The source,
Pfaffian, transfer and normalization responses in equations
(31)--(32) remain complete. In particular `B_0` with the original
linear `chi` probe has four- and six-gluino mass-response terms;
two cubic `B_0` sources with the quadratic mass insertion also
have an eight-gluino term. The corrected statement retains it.
The explicit cubic coefficient `1/beta` differentiates to
`-1/beta^2`; the gauge insertion has coefficient `-1/4`, and
the partition subtraction has coefficient `+1/4`.

8. The local coarse centers and covariance entries in equations
(7)--(14) are original separated two-current correlations. The
modular moments in equations (16)--(17) and (23)--(26) are additional
unevaluated functionals of the complete current. No explicit
PR 211 coefficient bound or termwise mass derivative is claimed
for those separate moments. The inherited regularity of the
fully reconstructed physical readouts remains available.

## Acceptance scope

The convolution and Gram calculation hold at the actual prescribed
`beta_N=4 log N`, on the full mass cap and original separated cut.
The inherited longitudinal tensor identities, full Ward identity,
source adjoints, current strictness and electric/magnetic
positivity are not new completion evidence.

The new enclosures require actual signed centers and covariance
errors at the same candidate masses. Neither is evaluated here.
An error bounded relative to `c_2^2` alone does not compare it to
an unevaluated determinant or Wronskian. Strict finite-parameter
positivity has no supplied cutoff rate. The complete response does
not change this absence of quantitative central data.

Consequently the proof is accepted as a pointwise exact signed
enclosure. It proves no endpoint family, determinant exclusion,
regular small original mass, or `N`-scaled mass limit. The separate
[fixed-trajectory acceptance decision](fixed_trajectory_acceptance.md)
therefore retains the reviewed score **40.44** and awards **zero**
new completion credit.
