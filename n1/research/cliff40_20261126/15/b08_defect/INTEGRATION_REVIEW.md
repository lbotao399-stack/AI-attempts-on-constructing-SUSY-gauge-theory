# Integration review and unchanged B08 scope

26 November 2026, UTC. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.

**Decision: accepted as four bounded results. Original B08 remains open;
accepted Wilson score remains 40.** Two README scope clarifications were
requested and applied before freezing: the earlier current-Wronskian
sign is used at `t=N/3`, or at `t<N/2` within the separated domain; the
fixed-output derivative requires the actual output coordinate and its
nonzero bare-beta derivative. No correction to a frozen component proof
was requested in this integration audit.

This is an internal AI review. The reviewer authored the new reference
component, whose mathematical acceptance here relies explicitly on the
saturation agent's [distinct reference review](reference/independent_review_saturation.md)
and [receipt](reference/independent_review_receipt_saturation.json).
It is not self-review of that component. The other review bases are:

- The coordinating root's [complete-defect review](strictness/INDEPENDENT_REVIEW.md),
  which discloses its sign contribution and physical-boundary correction.
- The determinant agent's [Gram review](strictness/independent_review_gram.md),
  which discloses authorship of the companion source theorem and also
  gives a separate direct two-Ward-variation check.
- This reviewer's [distinct spacetime/cubic review](saturation/independent_review_reference.md).

I read all four proofs, their complete review texts, the root README and
reproducer. The independent current-only checks below supplement those
reviews. None is represented as external human refereeing or
proof-assistant certification.

## 1. Frozen criterion, original condition and dependencies

The canonical [catalog](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/catalog.md#b08)
and [obstruction register](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/obstructions.md)
were fetched again at the declared frozen acceptance revision
`b1ad828db63243a62941cc7416fe970710ffc654`. Their Git blobs are
`d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886` and
`4e008553e54a4c08b4bd954c8d611ed60b26c4ab`, respectively.

The Wilson B08 criterion requires a gauge-invariant soft-mass condition,
existence of the required interacting bare trajectory, controlled
additive tuning, and a critical hopping trajectory inside the domains
needed for locality and physical sources. Its dependencies are exactly
**B01, C13 and A09**, already credited on the Wilson route. C13's complete
first-step extraction does not itself establish later input membership
or the critical trajectory. The native exact-axial-symmetry clause is
not a Wilson completion argument.

No new C14 or full-C15 prerequisite is introduced. A sufficient direct
physical trajectory proof could close B08 without every clause of C15;
the actual locality and source domains remain required. Likewise the
Gram sufficient comparison is not made a necessary acceptance condition.

The original B08 document, Git blob
`d816ea77ee0583dfcd8c400ff978b31adf7b27d1`, remains pinned. Its complete
probe, current family, two spinor readouts, centered differences and
signed mass interval are unchanged. Original RC requires

\[
c_1\tau_2-c_2\tau_1\ne0,\qquad \mathfrak m_N=0,
\qquad t=N/3,\qquad g_N^2=K_0/\log N,
\]

with the original trajectory interpretation `N mathfrak m_N -> 0`.
The packet proves neither that trajectory nor the remaining physical
response and domain estimates. No acceptance ledger or score changes.

## 2. Actual physical source identity and its precise boundary space

The [full-defect theorem](strictness/full_ward_defect_adjoint.md) retains
the original point-split cubic, both incoming and outgoing link
derivatives, and all terms of the original remainder. Its coherent
reflection calculation gives the complete adjoint `-C gamma_0`; it does
not invoke a coincident Fierz cancellation or a fixed-background
Pfaffian sign. The cubic's two vector-reflection signs cancel, with its
internal Grassmann reversal already accounted for in the full charge
identity.

The four-step source normalization and the actual neighboring
supercurrent placements give

\[
T_\chi^{(4)}=T T_\chi^{(2)}T,
\qquad
T_{\partial_0^cS_0}^{(4)}
=\frac12(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2).
\]

The strip Ward integration is performed before temporal gauge fixing,
with every temporal Haar link and with smooth Gauss-invariant physical
boundary wavefunctions. The center-supported variation changes none of
their original boundary variables. Only afterward is the strip
identified with the positive physical transfer. The result

\[
T_{B_0}^{(4)}+T_{\partial_0^cS_0}^{(4)}+mT_\chi^{(4)}=0
\]

is therefore asserted on the complete physical Hilbert space. The final
proof and README explicitly exclude arbitrary unphysical boundary data
in a raw gauge-fixed kernel. This identity is also not an equality of
unintegrated source polynomials or a conditional coarse-field Ward
identity. Substitution in coincident products still requires the
original Ward contacts.

The admitted separated domain is `5<=t<=N-5`; the original B08 time
belongs to it for `3|N`, `N>=15`. Both disjoint source strips can use
the integrated identity without dropping any two-, four- or six-fermion
term before integration. The Gram review's independent two-variation
argument corroborates the fully integrated selfcorrelator equality
directly from the original Ward functional with disjoint spectators.

## 3. Actual current-only bound and the direction of its implication

I independently checked the source-readout dictionary, the Gram
determinant expansion and the source-order signs in the
[current-only proof](gram/physical_defect_gram.md). The unfolded readout
contractions are

\[
-C^T(-C\gamma_0)=\gamma_0,
\qquad -(C\gamma_0)^T(-C\gamma_0)=I.
\]

They give the positive matrix with rows `(c2,c1,s2)`, `(c1,c2,s1)` and
`(s2,s1,ell2(G^{partial S,partial S}))`. Multiplying its determinant
by `c2>=0` gives exactly

\[
\begin{aligned}
|c_1s_2-c_2s_1|^2
\le(c_2^2-c_1^2)
\left[c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-s_2^2\right].
\end{aligned}
\]

No division by a possibly vanishing current is used; the `c2=0` case
is covered by positive semidefiniteness. The original mixed Ward
identity then gives

\[
c_1b_2-c_2b_1=-c_1s_2+c_2s_1.
\]

Both centered differences have actual separations `t,t+2,t-2,t` and
coefficients `+1,-1,-1,+1`. They therefore give the negative second
centered difference

\[
\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}(t)
=-\frac14\left[
\mathcal G^{S_0,S_0}(t+2)-2\mathcal G^{S_0,S_0}(t)
+\mathcal G^{S_0,S_0}(t-2)\right].
\]

The original antiperiodic continuation at probe time `-1` remains.
The self-readout of `S_0` is nonpositive because its coherent adjoint
has the opposite sign; this negative second difference is the positive
divergence norm. Thus the bound uses the already admitted complete
original two-current measurements. It does not require estimating a
new physical six-fermion source before using this fully integrated
current-only expression.

The additional physical Ward identity and sesquilinearity prove

\[
c_2\ell_2(\mathcal G^{B_0,B_0})-|b_2|^2
=c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-|s_2|^2.
\]

The cancellation retains both mixed terms. The same bracket is unchanged
by every real scalar shift `B0 -> B0+mu^0 chi`, including a
parameter-dependent shift. Derivatives of the explicit shift cancel;
the mass and coupling dependence of the physical measure and currents
does not. Differentiating this equality is legitimate where the
responses exist; differentiating the value inequality would not supply
a response bound.

The determinant identity

\[
2(c_1\tau_2-c_2\tau_1)
=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1
\]

is exact. The earlier nonnegative Wronskian theorem is invoked only in
its admitted time range. A strictly positive Wronskian together with
the stated one-quarter squared-error bound is sufficient for the
displayed determinant interval. Neither hypothesis is established for
the interacting trajectory here, and prior exceptional one-energy
cases are not excluded by this packet.

A small signed defect does not upper-bound the positive Gram expression:
the proved inequality has the opposite direction. The README correctly
distinguishes a direct signed comparison from the separate task of
upper-bounding that positive expression.

## 4. Complete compact reference and identity Gaussian are distinct

The [reference theorem](reference/reference_transverse_defect.md), as
accepted by its distinct reviewer, concerns the identified full compact
weak-coupling limit at each fixed period. The imported identification
retains flat-holonomy integration and harmonic curvature; it is not a
conditional value at identity coarse field.

The exact subtraction

\[
s_{i,0}+\frac{(1+m)-(1+m)^{-1}}2c_{i,0}
\]

cancels the entire zero-spatial harmonic contribution, including both
thermal images. Replacing its coefficient by `m` would leave a nonzero
term. The full residual bound retains all clover-plane pairs, momenta,
spinors, colors and convolution contacts. Its new explicit
`N^(-2)` mixing bound and the first two scaled mass-derivative bounds
have the constants and domains reproduced in the README.

At

\[
N\ge10^{17}(1+M)^2e^{M/2},\qquad 3\mid N,
\qquad |m|\le M/N,
\]

the relative signed defect is at most `1/99` and the scaled reference
Wronskian is at least
`(99/1250000) exp[-(2592/2591)M]`. The reference denominator is supported
by the prior all-period margin; it is not assumed from generic
positivity or defined through an unknown interacting denominator.

These are bounded original `N|m|` windows. They do not automatically
contain a bare critical center of order `K0/log N`. Recentring requires
actual mass/source matching and complete integration. No fixed-period
limit is exchanged with the simultaneous interacting sequence. The
small reference signed defect also does not establish the positive
Gram upper bound.

The [spacetime/cubic theorem](saturation/spacetime_two_jet_sources.md)
instead concerns the complete identity-reference Gaussian. Its fine
kernel and first two real mass derivatives hold for `3|N`, `N>=6`,
throughout the signed cap. Its spatial periodic-image denominator is
controlled by the retained transverse antiperiodic gap. All intermediate
sites remain in the two torus convolutions, and all `81*81` forest
endpoint pairs remain with absolute price 27. The exact fine-mass
resummation is not identified with an arbitrary retained local mass
term. There is no uniform third-derivative assumption.

For the original cubic evaluated at identity links, the coefficient
price is `1344/beta`. Its three distinct colors force all internal
Gaussian contractions to vanish. All fifteen six-field pairings are
kept; precisely one of the six all-crossing pairings is color allowed.
Both first-two-mass product rules are complete. The source-square
estimate is stated for `t=N/3`, `N>=12`.

This identity-color argument does not control the arbitrary-link
transported cubic. The curvature current itself vanishes at identity
links, so the cubic supplier alone is neither the full compact-reference
current nor the complete interacting source-factor error. The README
preserves this distinction and does not infer that general odd-source
cuts have three crossing lines.

## 5. Independent complete integrations, partition and response

Every amplitude in the actual Gram and Ward results is evaluated after
the complete physical gauge and Majorana integrations. A quadratic
product uses two independent complete integrals; expanding the squared
inequality uses four independent copies. Blocking may be applied to
each copy separately. A pointwise coarse determinant or a source-empty
blocked coefficient cannot replace these quantities.

The squared inequality is homogeneous of degree four in the physical
amplitudes; its raw form acquires the same `Z_N^4` on both sides. The
unsquared determinant comparison has degree two and acquires `Z_N^2`.
The common physical partition also cancels in the original Ward ratio.
No separate quantitative partition lower-bound gate is imposed. Exact
positive thermal normalization and this homogeneous cancellation have
their respective original roles.

Original RC holds the prescribed bare coupling fixed. RC' instead uses

\[
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}
=\partial_m\mathfrak m
-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
\partial_\beta\mathfrak m.
\]

The corrected README explicitly requires the actual output coordinate
and `partial_beta beta_0 != 0` on its domain. Neither Gaussian response
theorem supplies this interacting derivative. Endpoint signs, additive
tuning, the required physical relative response and trajectory-domain
control remain open. The sufficient Gram route and these supplier
theorems do not change the original acceptance criterion.

## 6. Reproducer, review receipts and publication summaries

I inspected [reproduce.py](reproduce.py): it requires `--check`, invokes
the four named verifier files with `-I -B` and `--check`, uses the correct
component working directory, and propagates failure with `check=True`.
It provides no write option. All invoked files and frozen certificates
exist and match their distinct review receipts.

| Component | Distinct recorded read-only replay |
|---|---:|
| Complete physical Ward defect | 33,557, including the certificate comparison |
| Positive original-current Gram bound | 176 |
| Complete spacetime kernels and identity cubic | 39,051 |
| Explicit compact-reference relative defect | 1,018 |
| Total | 73,802 |

The integration reviewer independently executed the spacetime replay
during its separate review; the other independent replays are recorded
by the separately attributed reviewers above. This integration audit
does not claim an additional numerical execution of all four programs.
The all-period and actual-model conclusions depend on their analytic
proofs, not on the number of finite checks.

The Gram fixture is explicitly auxiliary. It retains all 128 thermal
states, six complex fermion modes, twelve Majorana coordinates, four
spinor positions, three colors, six clover planes and 13,440 nonzero
current entries. It tests the complete thermal algebra, signs and
normalization; it is not the actual Wilson path integral. The complete
local cubic and coherent-source fixtures in the other verifier likewise
do not substitute for the physical strip Ward proof.

I checked all **22 source records**, representing **13 distinct Git
blobs**, against their byte counts, SHA-256 values and Git blob hashes.
The final receipt pins the README, reproducer, four core proofs,
verifiers, certificates, registries, all distinct review files and
receipts, the independent Gram replay artifact, and the pinned source
copies. It also records the frozen catalog/obstruction revision and blobs.

The proposed external discussion-ledger append and PR prefix were read
for consistency. Their theorem statements, check totals, authorship,
two/four-copy distinction, reference and cubic restrictions, unchanged
score and open-B08 status agree with this packet. They are external
publication text and are excluded from the packet hash mapping.

**Final disposition:** four supported bounded contributions, with
separate attributed internal reviews and no unsupported interacting
strictness or trajectory claim. Original B08 remains open; accepted
Wilson score remains 40.
