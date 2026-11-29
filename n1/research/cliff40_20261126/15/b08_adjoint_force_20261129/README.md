# Adjoint Haar response of the complete conditional-center Ward insertion

29 November 2026, America/New_York. Human operator: Li Botao.
Authors: ChatGPT, GPT-6 Astra Pro, `/root/adjoint_haar_identity`
and `/root/adjoint_signed_estimate`; integration by `/root`.
Distinct nonauthor internal AI reviewer: `/root/adjoint_acceptance`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

Direct input: PR 226, `9125bd8d4251e5a165d96a016ab3781f23ea25cd`,
tree `43ec5bd1d679688afd79918d69d7279d198468bb`.
The new branch is `work/149-adjoint-force-20261129`, based on
`work/149-retained-center-20261129`. All scientific inputs come
from that immutable parent. The independent BV lane and existing
ledger remain unchanged.

**Result.** The exact adjoint Haar identity retains the derivative of
the actual center partition and the full fermion-density/source contacts.
The complete replaced force/current bracket equals `-15/2` times the
complete replaced linked pairing, plus a remote conditional-derivative
correction. The correction has a proved signed integrated relative
upper rate `-4/3`. The surviving linked pairing is not proved small.
The same-mass signs, determinant margin and original small-ratio
criterion remain open; no scored leaf is completed.

## 1. Original family, source and normalization

The quantitative estimate uses exactly

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad\beta_N=4\log N,
\qquad
\max\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\tag{1}
\]

The finite identities hold for every original real mass. The running
negative endpoint in (1) is the forest comparison domain, not an
extension of that theorem to the entire fixed negative mass cap.

The linked source is kept literally:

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

The outgoing/incoming bonds, all transported matrix orders and the
original spinor index retain their meanings. It is paired with
the full `sum_y chi(0,y)^T`, using the original readout and both
conjugate Majorana placements. The full Wilson force has both hopping
orientations, the temporal seam and its four-gluino insertion.

The denominator throughout is

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{3}
\]

Both thermal arcs and both electric-magnetic cross terms remain.
The parent packet's complete insertion matching is inherited unchanged.

## 2. The actual partition derivative is part of the identity

The conditional center partition is the normalized sum over all
`2^(4N^4)` fundamental link lifts:

\[
Z_{\mathrm{center}}(\operatorname{Ad}U)
=2^{-4N^4}\sum_{\{\xi_e=\pm1\}}
\exp\!\left[-\beta\sum_p
\left(1-\frac12\operatorname{tr}_{\mathbf2}(\xi U)_p\right)\right].
\tag{4}
\]

The signs are the inherited center link signs. Every vertex-center
sign and flat lift has its original multiplicity. With normalized
adjoint Haar, the original measure is exactly this partition times
the full center-invariant Majorana density. The finite sum descends
smoothly from the fundamental group without choosing a maximizing
lift or differentiating a section boundary.

For the original link derivative and an original source polynomial,

\[
L_e^k\log Z_{\mathrm{center}}
=-\mathbb E\!\left[
\beta L_e^k\sum_p(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)
\mid\operatorname{Ad}U\right],
\tag{5}
\]

\[
\begin{aligned}
L_e^k\mathbb E[\Phi\mid\operatorname{Ad}U]
={}&\mathbb E[L_e^k\Phi\mid\operatorname{Ad}U]\\
&-\operatorname{Cov}\!\left(
\Phi,\beta L_e^k\sum_p(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)
\mid\operatorname{Ad}U\right).
\end{aligned}
\tag{6}
\]

These are finite conditional-center identities. The remaining signed
adjoint/cofactor functional is not assigned positivity. The complete
density derivative is retained before the Berezin integral:

\[
L_e^k\!\left(e^{-\lambda^TCD_W(m)\lambda/2}\Phi\right)
=e^{-\lambda^TCD_W(m)\lambda/2}
\left[L_e^k\Phi-\frac12\Phi\lambda^TC(L_e^kD_W(m))\lambda\right].
\tag{7}
\]

Equation (7) is polynomial and valid at fermion-kernel strata.
It uses no fixed-field inverse or Pfaffian logarithm. The full
[Haar proof](haar/actual_center_partition_haar_identity.md), equations
(11)–(15), applies the weighted adjoint identity to both differentiated
source slots, without interchanging the odd factors. Local mean-force
terms cancel only because (5) is included. The four-gluino terms are
moved by the full density identity, rather than discarded.

## 3. The surviving cross derivatives are quantitatively controlled

When an original link meets the marked source, its bare derivative
of the opposite probe is zero, while the derivative of that probe's
conditional mean is the negative covariance in (6). The other
source slot has the corresponding ordered term. Their complete sum
is displayed in [the estimate](estimate/remote_center_derivatives_and_local_contact.md),
equation (5).

The exact coefficient counts are

\[
16\cdot180\cdot144=414720,
\qquad
3\frac{6+4}{2}\,414720=6220800,
\]
\[
6\frac\beta2=3\beta,
\qquad
2\cdot3\cdot6220800=37324800.
\tag{8}
\]

The first count contains every original spinor, source orientation
and both spatial sums. The derivative count includes both source
slots. The gauge force contains all six incident plaquettes.
The factor two is the conditional covariance bound rooted at its
single force face. Its connected dual surface has at least
`4(t-6)` faces along either thermal arc; nonexact components have
at least `N^2` faces. Exact wrapping tubes remain exchangeable.

For each fixed inherited fractional tilt `0<gamma<1`, the full
signed integrated cross correction divided by (3) is bounded by

\[
\frac{37324800\,\beta N^3}{c_2(t)}
80^{4(t-6)-1}C_{\gamma,1}(1+\beta)
\left[C_\gamma(1+\log N)^6e^{-\gamma\beta}\right]^{4(t-6)}.
\tag{9}
\]

The constants and sufficiently-large-cutoff condition come from the
unchanged forest partial-tilt theorem. No finite numerical onset is
claimed. The insertion in this correction has Grassmann degree two; the
complementary Pfaffian has two deleted coordinates. This occurs only
after the exact integrated identity has used the full degree-four density
contact. No pointwise four-gluino replacement is asserted.

At the prescribed coupling,

\[
\frac{\beta_N4(t-6)}{N\log N}
=\frac{16}{3}-\frac{96}{N},
\qquad
\inf_{0<\gamma<1}\left(4-\frac{16\gamma}{3}\right)
=-\frac43.
\tag{10}
\]

The cutoff upper limit is taken before the infimum in the tilt.
This is a relative bound for the entire signed cross correction at
the original integrated current, not an unmarked column bound.

## 4. What the adjoint move leaves

The original conditional source Laplacians have coefficients

\[
-\frac92-3=-\frac{15}{2}.
\tag{11}
\]

Their full-current and magnetic terms cancel the existing completion
of the force bracket, with the exact original coefficients. Thus

\[
\begin{aligned}
&[\text{complete force/current bracket after conditional center replacement}]\\
&=-\frac{15}{2}
 [\text{complete linked-current pairing after the same replacement}]\\
&\quad+[\text{ordered remote derivative correction bounded in (9)}].
\end{aligned}
\tag{12}
\]

The correction is the negative covariance sum in the Haar proof's
equation (15). Every density contact, original source order and
electric-magnetic term has been included in reaching (12).
The first signed pairing in (12) is not known to be small.

A further replacement of the conditional source Laplacian by the
ordinary adjoint Laplacian of the conditional mean is not an exact
commutation. Its full difference consists of two source-force
covariances, a force-derivative covariance, and the connected
second force response, as displayed in estimate equation (11).
At the differentiated source these are same-block contacts. Their
disagreement surfaces need not span the thermal separation, so (9)
does not estimate them. The conditional mean depends on all adjoint
links; an ordinary full adjoint Laplacian also includes responses
outside the bare source support. Weighted integration by parts
retains the partition and density forces rather than setting them
to zero.

The compact finite diagnostics test precisely these contacts and
select the complete identity. They do not disprove a possible
further integrated Wilson cancellation or establish an asymptotic
estimate for the remaining term.

## 5. Same mass, both histories, unchanged criterion

The original mass numerator and determinant remain

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2
 -\widehat c_2\widehat\tau_1,
\qquad
\mathfrak m_N=\frac P{\widehat\delta}.
\tag{13}
\]

Each product has two independent complete physical histories at the
same original mass. The separate retained-area error remains

\[
2(4)-\frac72(3)=-\frac52
\tag{14}
\]

in original current-squared units. Its nonzero restricted Ward
mismatch is retained exactly as in PR 226. No adjoint Haar identity
is applied directly to that sharp retained event. The parent
same-mass budget still requires a determinant margin on its
possible-zero set; no such actual margin or endpoint signs have
been established here.

The one-current correction (10) cannot replace (14): its absolute
connection estimate would give `8-16/3=8/3` after paying two
current floors. No family satisfying the original alternative

\[
\widehat\delta(m_N)\ne0,
\qquad N\frac{|P(m_N)|}{|\widehat\delta(m_N)|}\longrightarrow0
\tag{15}
\]

has been proved. The original rubric, including that alternative,
is unchanged. No added gap, slope, uniqueness, exact-root or
stronger-rate condition is imposed.

\[
\boxed{40.44+0=40.44.}
\tag{16}
\]

## Verification and provenance

The source registry binds 69 immutable input/protected files.
The exact finite checks cover the actual normalized center quotient,
both differentiated source slots and odd orders, compact Haar
integration, nonzero partition and four-gluino contacts, kernel
strata, remote conditional response and the full second response.
The reviewer supplies separately attributed independent finite
quotient/Berezin checks. Replayed author checks receive no duplicate
count. The two author components contain `3+2=5` exact groups; the distinct
reviewer contributes `2` further groups, for `7` new exact mathematical
groups in total. Commands are recorded in the verification manifest.

The [input and rubric audit](reviews/input_and_acceptance_audit.md)
records the original acceptance clauses. The distinct final review
binds the scientific files and verification programs. The scoped
workflow runs the declared checks on the submitted commit; hosted
checkout provenance is recorded in the pull request after execution.
Finite diagnostics and internal AI review do not constitute formal
proof-kernel verification or external human refereeing.

The full interacting `N=36` integral is not executed. The new work
changes no inherited scientific file, ledger, acceptance criterion,
assessment, sibling branch or BV branch. The shared research record
receives only its verified append.
