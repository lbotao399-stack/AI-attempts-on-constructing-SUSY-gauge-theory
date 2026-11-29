# Component cross-review: same-mass margins and the complete center blocks

29 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/center_source_match`. This is an internal AI
cross-review of components written by `/root` and
`/root/center_retained_estimate`. It is not external human refereeing.
The reviewer's own insertion-matching component is not independently
reviewed here; final packet acceptance remains with the separate
acceptance reviewer.

**Decision:** accept the conditional same-mass transfer and the signed
center-connection comparison at their stated scopes. The latter proves
an integrated difference estimate for the complete matched force/current
insertion. Neither component proves smallness of the remaining signed
adjoint integral, a physical numerator sign, a determinant margin or an
admissible mass family.

The reviewed byte hashes and independent finite audits are recorded in
`component_review_checks.json`. Its generating checker supports a
read-only `--check` replay and a separate `--output` receipt.
The author block checker was also read and replayed without writes;
all four of its saved finite groups match exactly. Those author groups
are not counted again as new reviewer groups.

## 1. Same-mass quotient and sign certificate

The numerator and determinant are the original

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2
                         -\widehat c_2\widehat\tau_1.
\]

Each product retains two independent physical gauge/Majorana histories
at one and the same bare mass. The companion matched estimate has
uniform upper rate `-5/2` for their normalized omissions. The eventual
bound `N^(-2N)` in the root note follows because `-2>-5/2`; it is not
a finite-onset claim.

The triangle inequality is applied at the same mass in numerator,
determinant, signed vacuum and original full-current denominator. Its
lower bound for the determinant is precisely

\[
\frac{|\widehat\delta_{\mathrm{ret}}|}
 {Z_{N,\mathrm{ret}}^2c_2(t)^2}-N^{-2N}.
\]

It must be positive before using the quotient estimate. Under the
displayed sufficient margins, direct cancellation of powers gives

\[
N\frac{2N^{-2N}}{N^{-N}-N^{-2N}}
=\frac{2N}{N^N-1}
\le\frac{4N}{2^N}\longrightarrow0.
\]

For `N>=2`, the inequality follows from
`N^N>=2^N` and `2^N-1>=2^(N-1)`. These margins are examples of sufficient
input estimates; they are not replacements for the original acceptance
criterion and have not been established for the retained physical
integral.

The endpoint sign transfer and intermediate-value argument are correct.
At an original numerator zero, the retained normalized numerator has
magnitude at most `N^(-2N)`. A determinant margin only on this
possible-zero subset therefore suffices. A determinant certificate on
the rest of the bracket, a slope, uniqueness or an exact retained zero
is not needed. The mass-independent center restriction preserves the
finite polynomial property. Its invariance under the original
conjugation/reflection transformations preserves the inherited reality
relations; independent real parts are not substituted inside the
original products.

The root note correctly retains the restricted Ward mismatch when
rewriting `P_ret` with the full `B_0` source. It does not equate the
one-history force bracket with either original two-history polynomial.

## 2. Complete force localization and center character degrees

The retained-block proof uses the full matched polynomial of PR 221
equation (10), with the gauge force differentiated on whichever original
source contains the chosen link. The source supports are disjoint at
`N>=36`, `t=N/3`.

The native long rectangle has the center character of its two elementary
temporal faces. A generator insertion in its original path does not
change that character. A gauge-force plaquette adds one face in the same
local block; a Wilson fermion-force coefficient adds none, because the
complete adjoint Wilson matrix and its original link derivative are
center invariant. Thus the complete polynomial has the declared degree
pairs

\[
(3,1),\quad(2,2),\quad(2,1),\quad(1,1),
\]

before possible cancellations of repeated faces. Both hopping
orientations and the four-gluino term remain in the coefficient. The
magnetic and full-current subtraction terms are subjected to the same
comparison as the rest of the polynomial; the actual denominator is
unchanged.

The independent path audit enumerates all 24 original clover paths and
the six native rectangles, including both bond orientations in each
spatial direction. It verifies that each native path has six distinct
links and equals the boundary of its two temporal faces modulo two.
For each path link it then checks all six incident Wilson plaquettes:

\[
24\cdot4\cdot6+6\cdot6\cdot6=792
\]

incidence visits. Their dual time extent is at most `3/2` from the
marked slice. The proof's radius two is therefore a valid conservative
support bound. This finite support audit is not a local estimate of the
physical correlator.

## 3. Higher-character replica cancellation

The character extension is valid for the entire two local face sets.
The exact identity used is

\[
\operatorname{Cov}(\xi_A,\xi_B\mid\operatorname{Ad}U)
=\frac12\mathbb E\!\left[
 (\xi_A^{(1)}-\xi_A^{(2)})
 (\xi_B^{(1)}-\xi_B^{(2)})\mid\operatorname{Ad}U\right].
\]

On a replica pair for which every disagreement component meeting one
selected support is exact and misses the other support, simultaneously
exchanging those components exchanges the whole selected character.
The other character is unchanged. The disagreement set, allowed center
signatures and product Wilson weight are unchanged. Choosing primitives
as functions of the unchanged components makes the operation an
involution. Its odd integrand cancels exactly. The scalar center swap
does not reorder any fermion or spinor source.

The selected support can be the smaller one, of size at most two. Each
character difference has magnitude at most two. The resulting factor
in the prescribed-root estimate is therefore

\[
\frac12\cdot2\cdot2\cdot2=4.
\]

The proof does not split the joint local force/source mean into one-face
means. The review's independent positive finite-law fixture verifies
the covariance identity for degrees `(3,1)`, `(2,2)` and repeated-face
reduction. It also verifies explicitly that a joint three-face mean
differs from the product of its three one-face means. These finite
calculations audit algebra only.

The two replicas in this argument are conditional center lifts of one
shared adjoint field. They are not the two independent physical
histories in `P` or `hat delta`. The proof and the root note preserve
that distinction.

## 4. Both arcs, exact tubes and nonexact components

A dual component joining the two radius-two time bands has a connected
time projection. It covers an arc between the bands or the full time
circle. The shorter arc supplies at least `t-6` interior integer cuts;
the other supplies at least `N-t-6=2t-6`. Each transverse cut is a
nonempty even spatial edge graph. With the original period at least
36, such a graph has at least four edges. A dual temporal face meets
one integer cut, so the conservative threshold

\[
k=4(t-6)=\frac{4N}{3}-24
\]

is valid for both arcs.

An exact tube may wrap around a periodic direction and have only a
number of faces linear in `N`. It remains exchangeable when it misses
the other block. Only a component with nonzero two-dimensional
cohomology is excluded from that exchange; its coordinate period forces
at least `N^2` faces. The author's added clarification correctly makes
this distinction. Since `N^2>=k`, those components obey the same rooted
exceptional estimate.

## 5. Signed integration and the rate

The positive conditional Wilson law is used only on the finite center
fiber. The complementary Pfaffian is constant on that fiber. After
taking its absolute value, the joint replica measure has the same
original one-history absolute-cofactor marginal for each replica. This
measure need not have total mass one; Cauchy--Schwarz still applies.

On each prescribed set of `k` disagreement faces, the two Wilson
energies sum exactly to `2k`. Fractional tilting and the inherited
forest estimate therefore give the factor

\[
\left[C_\gamma(1+\log N)^6e^{-\gamma\beta}\right]^k,
\qquad 0<\gamma<1.
\]

The rooted count contributes `80^(k-1)`. The complete matched coefficient
sums, including degree four, are unchanged. Dividing their integrated
difference by the original `N^3 Z_N c_2(t)` costs the proved current
rate four, hence

\[
4-\frac{16\gamma}{3},
\qquad
\inf_{0<\gamma<1}\left(4-\frac{16\gamma}{3}\right)
=-\frac43.
\]

The cutoff upper limit precedes the infimum in `gamma`. No uniform
constant at `gamma=1` is assumed. The original action and signed
normalization remain unchanged; no signed functional is interpreted
as a probability.
The finite inequalities have the sufficiently-large-period qualification
of the inherited forest theorem. Their symbolic constants do not
constitute a numerical certificate at `N=36`.

Combining this full-domain comparison with the established `3N`
omitted-area error gives

\[
\max\left(-\frac{13}{2},-\frac43\right)=-\frac43.
\]

There is no replica exchange or integration by parts on the sharply
restricted center event. The replacement uses the full conditional
center law. Its remaining conditional means can depend on the entire
adjoint field; their local face supports imply no locality of that
adjoint dependence.

The added complete-current scalar corollary also follows from the same
comparison. Its coefficient sum is `331776 N^6`; with the conservative
replica/root factor four the numerator coefficient is

\[
4\cdot331776=1327104.
\]

The replacement has the original real readout, both electric-magnetic
interference terms and the original `1/(N^3 Z_N)` normalization. Its
relative error has rate `-4/3`. Since the original full-current scalar
is positive, the replacement lies strictly between one half and three
halves of it eventually, uniformly on the forest interval. This proves
positivity of that single integrated scalar. It proves no positivity of
the remaining signed adjoint functional and no tuning-determinant
margin; the force comparison continues to use the original denominator.

Finally, using only this connected-center estimate for original
two-history mass products would instead give

\[
8-\frac{16}{3}=\frac83.
\]

The author correctly does not transfer it as a vanishing error at the
two-history current-squared scale. The separate sparse-area theorem is
still required there.

## Outcome

The complete signed force/current bracket and the explicitly described
adjoint-block replacement differ by an error tending to zero at the
original current scale, with upper rate `-4/3`. Vanishing of either
normalized signed quantity would therefore imply vanishing of the
other. Neither vanishing statement is established.

The original retained numerator signs and determinant margins remain
unproved. No new scored leaf is completed. The reviewed score remains
`1011/25=40.44`, and the ledger and original acceptance criteria remain
unchanged. No full interacting `N=36` integral was evaluated.
