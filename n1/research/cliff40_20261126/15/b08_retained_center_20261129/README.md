# Complete force comparison after conditional center integration

29 November 2026, America/New_York. Human operator: Li Botao.
Authors: ChatGPT, GPT-6 Astra Pro, `/root`, `/root/center_source_match`,
and `/root/center_retained_estimate`. Distinct nonauthor internal AI
reviewer: `/root/center_acceptance`. Issue 149, task `cliff40-15`,
original Wilson–Majorana B08.3.

Direct input: PR 224, `222f2573eea286cfd93775789f1a290222240bed`,
tree `30e28a104453d04177f08afb6b0013068f8bec0f`.
Explicitly authorized sibling: PR 223,
`c9db87beb60f435f279905616445aeb4fd897132`,
tree `ca844cfb5b1dffd9a26fbddf1296bea3e73fc057`.
Both have sole parent PR 221,
`673c63e3422c158c5b1def06541a77e08d8e5579`.

The new result is a **relative estimate for a specified difference of
complete signed integrated insertions**. The whole force/current bracket
can be replaced by the signed adjoint integral of two complete local
conditional center means, with uniform error rate `-4/3` in units of
the actual full current. The remaining signed adjoint integral is not
bounded by a quantity tending to zero. No numerator sign, determinant
margin, admissible tune or scoring leaf is proved.

## 1. Original family and complete insertion

All statements below use

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad\beta_N=4\log N,
\qquad
\max\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\tag{1}
\]

The mass is the original bare mass. The negative endpoint runs with
`N` once it lies inside the original cap. The comparison does not
extend the forest theorem to the rest of that fixed negative cap.

The linked source is the complete original expression

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_x\chi_a^B(x)\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 \operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
 (U_e-W_e)(V_e^{-1}-W_e^{-1})
 -(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]
 \lambda_b^j(x).
\end{aligned}
\tag{2}
\]

The outgoing and incoming bonds, the spinor index, all temporal
transporters and the displayed matrix orders retain their meanings in
PR 221. Its equation (10) pairs the full derivative of (2) times the
complete opposite probe with

\[
\beta L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda,
\tag{3}
\]

then adds its magnetic/current term and subtracts its full-current
term. The derivative acts on both sources. The Wilson bilinear has
both hopping orientations and gives the full four-gluino insertion.
The complete polynomial is reproduced in
[the insertion match](matching/complete_insertions_and_common_center.md),
equation (2), and [the new comparison](retained/connected_center_block_comparison.md),
equation (5). The original real spinor readout and the half-average of
conjugate placements are used throughout.

The normalization remains

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{4}
\]

It retains both thermal arcs and both electric-magnetic interference
terms. The integrated complete bracket and the linked pairing have
the exact signed coefficient `-2/15` before any absolute value.

## 2. What can be transferred from the sibling

The source and denominator match literally after removal of whitespace
and TeX spacing. The complete force, original density, source orders,
probe, action, cut and spin seam have also been checked. The original
origin-probe normalization and the full-probe spatial sum differ by
exactly `N^3`, including on the retained area event.

The sibling's improved complete-current cost is four. Its older
inventory and initial bridge still display cost six; the improvement
comes from its `complete_electric_column_and_cut_rate.md` (18), (23),
(24). With the inherited fixed-degree cofactor tail cost `7L/2`,

\[
\begin{array}{c|c|c}
\text{complete omitted insertion}&\text{normalization}&
 \text{upper rate at speed }N\log N\\ \hline
\text{force/current, }|D|>2N&N^3Z_Nc_2&4-7=-3\\
\text{force/current, }|D|>3N&N^3Z_Nc_2&4-21/2=-13/2\\
\text{numerator or determinant, }|D|>3N\text{ in either history}
 &Z_N^2c_2^2&8-21/2=-5/2
\end{array}
\tag{5}
\]

Here `D` is the inherited disagreement from a Wilson-maximizing
periodic plaquette signature over the same adjoint field. Every
continuous adjoint field and flat lift remains integrated. The
two-history numerator and determinant use two independent complete
histories at the same original mass. They are not squares of the
one-history force residual.

The full-domain Ward identity is used before restricting the integrals.
The retained Ward rewrite has a nonzero, explicitly retained mismatch,
controlled at rate `-5/2`; see matching equations (16)–(17). No
derivative of the area indicator is discarded.

## 3. New integrated comparison

At fixed adjoint links, the center law is the original positive finite
Wilson law. The oriented Majorana cofactor remains outside that law.
The native rectangle has two face signs; the incident gauge force
adds one. Group the gauge force with the source containing its
differentiated link, before any estimate. The complete local center
degrees are respectively

\[
(3,1),\qquad(2,2),\qquad(2,1),\qquad(1,1),
\tag{6}
\]

for the two gauge-force placements, the complete fermion force, and
the magnetic/current terms. Repeated faces cancel modulo two.
No local force average is separated from its source average.

Two conditional center replicas at the same adjoint field cancel
exactly unless a disagreement component connects the two source
blocks or a component has a nonzero two-cohomology period. Both
thermal arcs are retained. Every connecting closed component has at
least `4(t-6)` faces; a component with nonzero period has at least
`N^2` faces. Geometrically wrapping exact tubes are treated by the
same component exchange, not incorrectly assigned an `N^2` minimum.

The partial-tilt estimate, integrated against the complete absolute
cofactor only for this comparison error, gives absolute rate `-16/3`.
The actual complete-current floor costs four. Thus

\[
\boxed{4-\frac{16}{3}=-\frac43.}
\tag{7}
\]

Equation (12) of the [proof](retained/connected_center_block_comparison.md)
gives the explicit bound in inherited constants for all sufficiently
large admissible cutoffs, including the degree-two coefficient
`(18662400 beta+746496) N^6` and degree-four coefficient
`895795200 N^6`. The estimate controls the difference between the
**entire signed integrated bracket** and the following explicit
replacement: at each shared adjoint field, multiply the exact center
means of its two complete local source blocks, and then perform the
original signed adjoint/cofactor integration. All correlations within
each local block and all remaining physical adjoint correlations are
kept. The averaged characters have local support, but their conditional
means can depend on the entire adjoint configuration. No locality of
that dependence is asserted.

The same comparison for the retained `2N` or `3N` bracket follows
afterward from (5):

\[
\max(-3,-4/3)=-4/3,
\qquad
\max(-13/2,-4/3)=-4/3.
\tag{8}
\]

The replacement uses the full conditional center law. It is not a
product of physical expectations, a flat-field substitution, or an
integration by parts on the restricted event.

The same comparison applied to the full electric-plus-magnetic
selfcorrelation shows that its signed value after this center
replacement divided by the original `c_2(t)` tends to one, with
relative error rate `-4/3`. That one replaced scalar is therefore
eventually positive. This follows from closeness to the original
positive signal; it gives no positive law for the signed adjoint
functional and no determinant margin. The denominator in every
force estimate above remains the original (4).

Every rate is a uniform asymptotic upper limit on (1). The fractional
tilt is fixed below one before taking the cutoff limit. No explicit
onset is inferred, and the interacting `N=36` integral is not run.

## 4. The remaining same-mass calculation

The original physical quotient is

\[
\mathfrak m_N(m)=
\frac{\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2}
     {\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1}
=\frac{P(m)}{\widehat\delta(m)}.
\tag{9}
\]

The [same-mass error budget](center/same_mass_margins.md) derives an
explicit quotient bound from the matched rate `-5/2`, and states
precisely which retained signs and determinant margins would imply
an admissible original tune. Those signs and margins are unproved.

The new one-history comparison (7) must not be used as a two-history
mass estimate: division of its absolute center-connection error by
`c_2^2` would give `8-16/3=8/3`, which does not imply decay. The
retained signed adjoint bracket in Section 3 also has no proved
smallness in units of (4). Thus neither alternative for completing
the original B08.3 criterion is established.

\[
\boxed{\text{reviewed score }40.44+0=40.44.}
\tag{10}
\]

The gap to the requested `40.45` is not an existing unfinished scored
leaf. No weight, acceptance criterion, ledger entry or assessment is
changed. The authorized sibling is copied immutably into this packet;
its branch and the independent BV lane remain separate.

## Verification and provenance

- [Complete insertion and history checks](matching/verify_complete_insertions.py)
  test literal sources, exact coefficients, signed completion and
  independent-history/restricted-Ward algebra.
- [Retained-center checks](retained/verify_connected_center_blocks.py)
  exercise finite conditional character algebra and surface geometry.
  There are four insertion/history groups and four center/geometry
  groups, for eight declared exact check groups. They do not certify
  the analytic uniform estimates or evaluate a physical gauge integral.
- [Component cross-review](matching/component_cross_review.md) supplies
  two additional independent finite groups: higher-character replica
  identities and the native path/force support enumeration. Replays of
  the authors' groups are not counted again.
- [Source registry](source_registry.json) binds 50 source and protected
  files to their immutable Git blobs. The 33 sibling files under
  `inputs/pr223/` are unchanged source copies; their historical
  verification scripts are not counted as new checks.
- [Independent input/rate audit](reviews/input_and_rate_audit.md)
  records the exact hypotheses and original acceptance clauses.
  The [distinct nonauthor review](reviews/distinct_acceptance_review.md)
  records scientific scope and the unchanged acceptance decision.
- The packet verifier replays declared finite checks without changing
  repository files. Hosted runs and exact checkout provenance are
  recorded in the pull request after publication.

This is analytic research with finite algebra checks and separately
attributed internal AI review. It is not formal proof-kernel
verification or external human refereeing.
