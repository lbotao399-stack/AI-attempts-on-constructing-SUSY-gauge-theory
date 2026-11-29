# Remote center derivatives and the remaining local adjoint contact

29 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/adjoint_signed_estimate`. Original Wilson–Majorana
B08.3, Issue 149, task `cliff40-15`. Input PR 226,
`9125bd8d4251e5a165d96a016ab3781f23ea25cd`, tree
`43ec5bd1d679688afd79918d69d7279d198468bb`.

The adjoint Haar move has a controlled remote derivative correction.
Its whole signed integral has upper relative rate `-4/3` at the
original full-current scale. The local center-partition responses
which would arise from replacing a conditional source Laplacian by
the Laplacian of its conditional mean are different terms. They
remain at the same source block and have no proved current-relative
smallness. This distinction prevents the adjoint identity from being
mistaken for a completed mass tune.

## 1. Original source, domain and conditional derivative

Use exactly

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad\beta_N=4\log N,
\quad
\max\left(-\frac1{2592},-\frac3{25\log N}\right)
\le m\le\frac1{2592}.
\]

The complete linked source is

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)\sum_x\chi_a^B(x)\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]\lambda_b^j(x).
\end{aligned}
\tag{1}
\]

Its original outgoing/incoming bond labels, spinor indices, transported
matrix orders and both conjugate source placements are unchanged.
The opposite source is the full `sum_y chi(0,y)^T`.
The physical denominator is

\[
N^3Z_Nc_2(t)=\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{2}
\]

Use the exact conditional center expectation of PR 226, at a fixed
adjoint field and with every periodic fundamental lift and flat lift
included. The original fermion density is constant on this finite
fiber. The derivative of its actual conditional Wilson partition is
retained. For the inherited generic source polynomial `Phi`, direct
differentiation of that finite quotient gives

\[
\begin{aligned}
L_e^k\mathbb E(\Phi\mid\operatorname{Ad}U)
={}&\mathbb E(L_e^k\Phi\mid\operatorname{Ad}U)\\
&-\operatorname{Cov}\!\left(
\Phi,\,
\beta L_e^k\sum_p\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
\,\middle|\,\operatorname{Ad}U\right).
\end{aligned}
\tag{3}
\]

The covariance is the original conditional center covariance; its
second factor is even and scalar. Equation (3) keeps the order of
every spinor and Grassmann coefficient of `Phi`. In particular it
does not assert that differentiation commutes with center averaging.

One may calculate (3) in a local lift of the adjoint links. Changes
of local lift are locally constant center signs, which merely
permute the finite fiber and change the paired representative
coefficients and characters together. The center-averaged physical
source is a smooth, well-defined function of the adjoint links.
The companion Haar proof gives the global finite-cover formulation.
No maximizing-signature chart, area indicator or discontinuous
selection is differentiated here.

If `e` meets only the time-`t` source, the explicit derivative of
the time-zero source vanishes before center averaging. Thus

\[
\begin{aligned}
L_e^k\mathbb E\!\left(\sum_y\chi(0,y)^T
                    \,\middle|\,\operatorname{Ad}U\right)
=-\operatorname{Cov}\!\left(
\sum_y\chi(0,y)^T,\,
\beta L_e^k\sum_p\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
\,\middle|\,\operatorname{Ad}U\right).
\end{aligned}
\tag{4}
\]

There is an identical statement with the two original source blocks
interchanged. The derivative of an opposite center mean need not
vanish: its partition depends on all adjoint links.

## 2. Explicit bound for the complete remote correction

The companion adjoint Haar identity leaves the following ordered
cross-derivative terms, with the original real spinor readout and
the half-average of conjugate placements:

\[
\begin{aligned}
\sum_{e,k}\Bigg[&
\mathbb E\!\left(L_e^k[\text{the entire source in (1)}]
                    \,\middle|\,\operatorname{Ad}U\right)
L_e^k\mathbb E\!\left(\sum_y\chi(0,y)^T
                    \,\middle|\,\operatorname{Ad}U\right)\\
&+L_e^k\mathbb E\!\left([\text{the entire source in (1)}]
                    \,\middle|\,\operatorname{Ad}U\right)
\mathbb E\!\left(L_e^k\sum_y\chi(0,y)^T
                    \,\middle|\,\operatorname{Ad}U\right)\Bigg].
\end{aligned}
\tag{5}
\]

In the first term only links of the original time-`t` source occur;
in the second only links of the original time-zero source occur.
For every nonzero summand the other derivative is therefore exactly
the remote covariance (4). There is no sum over arbitrary volume
links beyond these source incidences.

The source coefficient inventory inherited unchanged in PR 226 gives

\[
16\cdot180\cdot144\,N^6=414720N^6
\]

for the complete linked source paired with the full probe, before
equal Grassmann monomials are combined. Its differentiated coefficient
sum, including all three color derivatives and both possible source
placements for the derivative, is

\[
3\frac{6+4}{2}\,414720N^6=6220800N^6.
\tag{6}
\]

The six-link and four-link counts refer to each original native or
clover path. Both incoming/outgoing orientations are already in the
`180` source count. Both spatial sums give `N^6`. All original output
spinors are included by the readout bound sixteen. The other
conjugate Majorana placement obeys the same bound; its original
factor one half means that averaging the two does not enlarge (6).

For a selected original link and color derivative, the gauge-force
coefficient is a sum over its six incident plaquettes. Each is one
face character with absolute representative coefficient at most
`beta/2`. Hence its entire coefficient sum is at most

\[
6\frac\beta2=3\beta.
\tag{7}
\]

The moment multiplying the covariance in (5) has modulus at most
one on each of its center characters. Inside the covariance, the
gauge force has one face character and the opposite source has
one or two. The smaller support consequently has exactly one face
when the covariance is nonzero. The replica-difference factor is
two, so the rooted estimate of PR 226 uses `2*80^(4(t-6)-1)` here;
the more general four-prefactor in that packet is unnecessary.
The conservative face threshold `4(t-6)` covers both arcs, and
the same `N^2` nonexact-component exception remains.

For each fixed `0<gamma<1`, equations (4)–(7) and the pinned
absolute-cofactor partial tilt therefore give the following bound
for the **whole signed integral of (5)**:

\[
\begin{aligned}
&\frac1{N^3Z_Nc_2(t)}
\left|\operatorname{Re}\ell_2
\int W\,dH\int d_C\lambda\,
e^{-\lambda^TCD_W(m)\lambda/2}
[\text{the full ordered sum in (5)}]\right|\\
&\le
\frac{37324800\,\beta N^3}{c_2(t)}
80^{\,4(t-6)-1}\,C_{\gamma,1}(1+\beta)
\left[C_\gamma(1+\log N)^6e^{-\gamma\beta}\right]^{4(t-6)}.
\end{aligned}
\tag{8}
\]

Here `W dH` is the original Wilson weight and normalized full Haar
measure. Integrating a center-invariant function this way is exactly
integration over the adjoint links with their actual conditional
center partition. Thus (8) keeps that partition rather than replacing
the adjoint measure by bare Haar. The numerical coefficient is

\[
2\cdot3\cdot6220800=37324800.
\tag{9}
\]

The constants and sufficiently large cutoff are exactly those of
the inherited forest partial-tilt theorem; no numerical onset is
claimed. The raw complementary Pfaffian in (8) has two deleted
coordinates. This degree-two remainder arises **after the exact
integrated Haar identity** has used the full fermion-density
derivative `lambda^T C(L_e^kD_W)lambda/2`. The corresponding
four-gluino contribution is retained before that cancellation.
It has not been dropped, factorized, or replaced pointwise by a
two-gluino formula. The full remaining Majorana density and its
oriented cofactor remain in (8), also at Wilson-kernel strata.

The actual current-floor rate four and

\[
\frac{\beta_N\,4(t-6)}{N\log N}
=\frac{16}{3}-\frac{96}{N}
\]

give, with the cutoff limit taken before the infimum over the
fixed fractional tilt,

\[
\limsup_{\substack{N\to\infty\\3\mid N}}
\frac1{N\log N}\log\sup_m
\frac{|\text{signed integral of (5)}|}{N^3Z_Nc_2(t)}
\le
\inf_{0<\gamma<1}\left(4-\frac{16\gamma}{3}\right)
=-\frac43.
\tag{10}
\]

The complete sum is formed before this one absolute value. Positivity
is used only for its conditional Wilson replica law and the
absolute-cofactor comparison measure. No sign is assigned to the
physical inserted functional.

## 3. The attempted further closure creates a local response

Equation (3) also shows the precise term which a further replacement
of a conditional source derivative would miss. Apply it twice with
the same original link/color derivative. For readability every
expectation and covariance in this display is conditional on the
same `Ad U`; its complete conditioning is not changed:

\[
\begin{aligned}
&\mathbb E((L_e^k)^2\Phi\mid\operatorname{Ad}U)
 -(L_e^k)^2\mathbb E(\Phi\mid\operatorname{Ad}U)\\
={}&2\operatorname{Cov}\!\left(
L_e^k\Phi,\,
\beta L_e^k\sum_p(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)
\,\middle|\,\operatorname{Ad}U\right)\\
&+\operatorname{Cov}\!\left(
\Phi,\,
\beta(L_e^k)^2\sum_p(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)
\,\middle|\,\operatorname{Ad}U\right)\\
&-\operatorname{Cov}\!\left(
\Phi,\,
\left[\beta L_e^k\sum_p(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)\right]^2
\,\middle|\,\operatorname{Ad}U\right)\\
&+2\mathbb E\!\left(
\beta L_e^k\sum_p(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)
\,\middle|\,\operatorname{Ad}U\right)
\operatorname{Cov}\!\left(
\Phi,\,
\beta L_e^k\sum_p(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)
\,\middle|\,\operatorname{Ad}U\right).
\end{aligned}
\tag{11}
\]

This follows by differentiating the full finite conditional quotient;
both the source-derivative covariance and the product of the force
mean with the source-force covariance are retained. No independence
of the source and its force is assumed. Applied to a local source at the differentiated
block, **all four covariances in (11) are local to that same block**.
They are not the separated covariances in (4). Replica exchange
does not require a disagreement surface spanning the original cut
for these terms, so the face threshold `4(t-6)` and rate `-4/3`
cannot be assigned to (11).

Equation (11) is a per-link identity. Outside the original explicit
support of `Phi`, its first and second derivatives vanish, while
the derivatives of its conditional mean need not vanish. A full
ordinary adjoint Laplacian of that mean therefore includes responses
on all original links. Restricting its link sum to the support of
the original unaveraged source would be another unsupported change.
The same-block statement above concerns the source-support links
which actually occur in the companion Haar move; it does not delete
the other responses from an ordinary full Laplacian.

Keeping the exact conditional source Laplacians instead, the
companion Haar identity and the original source Casimir give the
original coefficients

\[
-\frac{15}{2}[\text{center-averaged linked pair}]
+\frac32[\text{center-averaged full-current pair}]
-\frac32\frac{I_2}{I_1}
 [\text{center-averaged magnetic/current pair}].
\]

The last two terms cancel their existing magnetic/current completion
in the full force bracket. Its result is therefore `-15/2` times
the center-averaged linked pair plus the cross term (5). Equation
(10) controls the latter. It does not control the linked pair.
Replacing the first conditional Laplacian by an ordinary adjoint
Laplacian simply introduces the combined local contact (11), whose
signed integral against the opposite current remains unbounded at
the scale (2).

Ordinary Haar integration by parts on this further Laplacian does
not make it zero. With the actual physical density, at each fixed
original link and color it gives instead

\[
\begin{aligned}
&\int W\,dH\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}
\big[(L_e^k)^2\mathbb E(\Phi\mid\operatorname{Ad}U)\big]
\mathbb E\!\left(\sum_y\chi(0,y)^T\,\middle|\,\operatorname{Ad}U\right)\\
={}&\int W\,dH\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}
\Bigg\{
\big[L_e^k\mathbb E(\Phi\mid\operatorname{Ad}U)\big]
\mathbb E\!\left(\sum_y\chi(0,y)^T\,\middle|\,\operatorname{Ad}U\right)\\
&\qquad\times\left[
\mathbb E\!\left(\beta L_e^k\sum_p
(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p)
\,\middle|\,\operatorname{Ad}U\right)
+\tfrac12\lambda^TC(L_e^kD_W)\lambda\right]\\
&\qquad-
\big[L_e^k\mathbb E(\Phi\mid\operatorname{Ad}U)\big]
L_e^k\mathbb E\!\left(\sum_y\chi(0,y)^T
\,\middle|\,\operatorname{Ad}U\right)\Bigg\}.
\end{aligned}
\tag{12}
\]

All factors are in their original source order. The conditional
gauge force is the derivative of the actual center partition;
the second term in its bracket is the full fermion-density
derivative. Thus this integration by parts returns the force and
four-gluino contacts together with the opposite-source response.
It does not supply a new small coefficient multiplying the whole
physical pairing.

Even a fixed-power suppression from small local center defects would
have zero logarithmic cost at speed `N log N`. The available current
floor can cost four at that speed. Such local suppression by itself
therefore supplies no relative estimate for this signed term. This
is a limitation of that inference, not a disproof of a further
integrated cancellation in the original Wilson theory.

## 4. Same-mass condition and exact scope

The original two-history numerator and determinant remain

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2
                -\widehat c_2\widehat\tau_1.
\]

They retain the separate `3N` sparse-area omission estimate at
rate `-5/2` in current-squared units and the explicit restricted
Ward mismatch from PR 226. The one-current derivative estimate
(10) cannot replace it: using only its absolute connection rate
for a two-history product would give

\[
8-\frac{16}{3}=\frac83,
\]

which does not establish a vanishing error. No derivative of the
sharp retained event is used in this note.

Neither actual opposite numerator signs nor a determinant margin
on the possible-zero set is established. No original small-ratio
criterion is verified. The score remains `1011/25=40.44` with no
new scored leaf; the ledger and independent BV lane are untouched.

## 5. Exact finite response checks

`verify_center_partition_response.py` evaluates two exact groups
over rational numbers. Its eight-state positive conditional law
has a nonconstant partition. The first and second derivatives of
the normalized expectation are obtained by direct division of
the numerator and denominator Taylor polynomials, independently
of the covariance formulas used for comparison.

1. For the one-face character, the actual first derivative is
   `-4187638/134119561`, while incorrectly freezing the conditional
   partition gives `-19798/11581`. The missing partition term is
   exactly `225093000/134119561`. The analogous two-face calculation
   and both logarithmic partition derivatives are also checked.
2. A source with nonzero first and second derivatives tests all
   four terms of (11). Their sum is exactly

\[
\mathbb E((L_e^k)^2\Phi)
 -(L_e^k)^2\mathbb E(\Phi)
=\frac{16271996144869}{18638863631292}\ne0
\]

   in this finite fixture. Omitting any one of the four contacts
   changes the answer.

These finite calculations select retaining the actual partition
derivative and the combined same-block contact (11) in the next
physical estimate. They do not evaluate the original Wilson gauge
integral, reject its possible integrated cancellations, or prove
any asymptotic result. The analytic rate (10) follows from the
pinned cofactor/current theorems and the complete coefficient
inventory, not from these fixtures. The saved receipt supports
read-only replay with `--check <receipt>`.

## Immutable input dependencies

- PR 226, `retained/connected_center_block_comparison.md`, equations
  (6)–(15), under `b08_retained_center_20261129/`: exact replica
  cancellation, both-arc surface threshold and full-current rate.
- Its unchanged `inputs/pr223/full_force_current_inventory.md`,
  equations (4)–(10): complete source/path/spinor coefficient counts,
  derivative placements, and six-plaquette force.
- Its unchanged `inputs/pr223/inputs/pr207/forest_center_window.md`:
  the original signed mass interval and fixed-fractional-tilt estimate.
- Its `matching/complete_insertions_and_common_center.md`, equations
  (12)–(17), and `center/same_mass_margins.md`: two physical histories,
  restricted Ward mismatch and original same-mass condition.
- This packet's companion `haar/` proof supplies the exact adjoint
  Haar identity with the actual conditional partition and full
  inverse-free density derivative.
