# The signed lattice Ward identity with arbitrary insertions

[Guide](README.md) · [Clover](CLOVER.md) · [Two equations](EQUATIONS.md) · [Two-point criterion](BREAKING.md) · [Coincident products](CONTACTS.md) · [Verification](VERIFY.md)

The results below use the original fine-link measure, the opposite
cut and the coarse sites of
[Paper.Target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Target.lean).
They are in `ChargeLimit.LatticeWard`. The current can be changed
at fixed measure. There is a finite identity with all contact terms
and a second identity for the continuum limit of the breaking on
ordered tests. The latter assumes convergence of the ordinary
correlations at just the order under consideration.

## 1. The finite identity

Let $Z$ preserve fermion parity. Form the product $O=O_0\cdots O_{k-1}$
of the actual $Z$-mixed letters at sites $x_i$, in the given order.
Write $\omega$ for `Paper.expectation`. Take the right variation
$\delta_p$ in
[Paper.Supervariation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Supervariation.lean)
at a fixed output component $\alpha$. Write $O^{[i]}$ for the word
in which only $O_i$ is replaced by $\delta_{x_i}O_i$. Put
$\eta_i=(-1)^{\sum_{r>i}|O_r|}$ and
$C_i=\eta_i\,\omega(O^{[i]})$. For any tame current $J$ put

\[
 B_J(p)=\operatorname{response}(p)-\frac{\beta}{4}
              \sum_\mu\big[J_\mu(p)-J_\mu(p-e_\mu)\big].
\]

For every complex lattice function $h$,
[`ward`](ChargeLimit/WardProfile.lean) gives

\[
 \sum_i h(x_i)C_i =
 \frac{\beta}{4}\sum_{\mu,p}[h(p)-h(p+e_\mu)]\,\omega(OJ_\mu(p))
       +\sum_p h(p)\,\omega(OB_J(p)).
\]

The empty product is included. If two or more sites coincide, each
occurrence contributes separately. The constant profile relates the
sum of the contact readings to the total breaking. If $h$ vanishes
at the external sites, the breaking equals the negative of the flux
term. The occurrences and their ordering are retained even when
$q$ below is a function of all positions jointly.

* `Paper.variation_mul` in Step 24 uses
  $\delta(AB)=A\delta B+(\delta A)\operatorname{flip}(B)$.
  This places the parity sign on the **right** of the insertion.
  The local mixed-letter rule follows from [linearity](ChargeLimit/WardLinear.lean) and the
  [far-site identity](ChargeLimit/WardLetter.lean).
* For the curvature letter $\sum_b F^b_{\rho\sigma}\lambda_s^b$
  the contact contains both
  $\sum_{\mu,a,b}(D_{\mu a}F^b_{\rho\sigma})\lambda_s^b
     (\gamma_\mu\lambda^a)_\alpha$
  and $\sum_b F^b_{\rho\sigma}\delta\lambda_s^b$.
  Here $D_{\mu a}$ is the actual outgoing fine-link slope at the
  odd site, with the paper's Pauli convention.
  See [`strength`](ChargeLimit/WardStrength.lean),
  [`product`](ChargeLimit/WardProduct.lean) and
  [`contact_sum`](ChargeLimit/WardContact.lean).
* [`response_identity` and `change`](ChargeLimit/WardCurrent.lean)
  specialize `Paper.variation_identity` at the Wilson family.
  For `Paper.current` the remainder is definitionally the breaking
  in [Step 24](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/formal/overlay/Paper/Step24.lean).
  Replacing $K$ by $J$ subtracts $(\beta/4)\operatorname{div}^-(J-K)$
  from $B_K$. The source variation and the contacts stay fixed.
* The proof splits the integral after checking
  [integrability with its weight](ChargeLimit/WardIntegral.lean),
  including the [full force term](ChargeLimit/WardBalance.lean).
  A uniform inverse bound for the cutoff is unnecessary.
  Normalized equalities follow by dividing the finite integral
  identities by the same denominator. Lean uses total division.
  The formulas by themselves do not certify that the partition
  function is nonzero. An interpretation as a normalized expectation
  requires a nonzero denominator. In the matched construction
  [`Reads.normalized`](ChargeLimit/HeatConstruction.lean)
  proves this eventually from the empty-word reading.

## 2. Insert the current at a prescribed position

Let $q$ be a strictly time-ordered Schwartz test of $k+1$ variables,
with compact support as in `Paper.TimeOrdered`. Insert $p$ at index
$j$ of the tuple of $k$ external sites and evaluate $q$ at the
corresponding lattice positions. Call this profile $h_x(p)$. It
vanishes at each $p=x_i$ by
[`probe_zero`](ChargeLimit/WardPlace.lean).

For a matrix of coefficients $A_{\mu\alpha b}$ on the 66 labels
let $J_\mu=\sum_b A_{\mu\alpha b} O_b$, using the same mixed fields
as the spectators. The scalar
[`failureAt`](ChargeLimit/WardJoint.lean) is

\[
 F^j_A(q)=\frac4\beta a^{4k+3}
     \sum_{x,p}h_x(p)\,\omega(O(x)B_J(p)).
\]

Here the breaking is multiplied on the **right**. Define
$\eta^j_b$ as $1$ for an even label and the product of the
spectators' parity signs to the right of slot $j$ for an odd one.
Writing $\ell[j\gets b]$ for insertion into the shorter list,
[`joint`](ChargeLimit/WardJoint.lean) gives, at $\beta\ne0$,

\[
 F^j_A(q)=\sum_{\mu,b}\eta^j_b A_{\mu\alpha b}\,
    a^{4k+3}\sum_y \big[q(p(y^{j,+\mu}))-q(p(y))\big]\,
       \omega(O_{\ell[j\gets b]}(y)).
\]

The point $p(y)$ denotes the array of positions. The update in
$y^{j,+\mu}$ is periodic. The two minus signs from the flux and
from $h(p)-h(p+e_\mu)$ cancel. The proof of
[`pass`](ChargeLimit/WardPlace.lean) moves the new letter through
exactly the suffix, using the
[generator calculation](ChargeLimit/WardPass.lean).
This also handles finite coefficients on even labels. For the final
position all signs are $+1$ and the scalar is `failure`.

## 3. Limit with a moving difference quotient

Use positive spacings $a_n\to0$, $N_n a_n\to\infty$,
$\beta_n\to\infty$, one cutoff and parity-preserving $Z_n$.
Assume that for every ordered joint test and label list at order
$k+1$ the lattice correlation converges to the table $D$. Let
$A_n\to A$ entry by entry. Then
[`breaking_at`](ChargeLimit/WardBreaking.lean) proves

\[
 \lim_n F^j_{A_n}(q)
   =\sum_{\mu,b}\eta^j_b A_{\mu\alpha b}\,
       D_{\ell[j\gets b]}(\partial_{j,\mu}q).
\]

The exponent $4k+3$ leaves precisely one forward difference divided
by $a_n$ after the correlation factor $a_n^{4(k+1)}$ is restored.

1. [`from_inside`](ChargeLimit/WardAxis.lean) and the
   [representative bounds](ChargeLimit/WardWrap.lean) compare periodic
   and ordinary shifts. A sufficient inequality is
   $2(R+a_n)<N_n a_n$ for support radius $R$. The proof checks
   both possible nonzero endpoints.
2. A small real translation of a fixed ordered test lies in one
   compact panel inside the ordered region. Pointwise boundedness
   at this order and uniform boundedness on that panel give
   [equicontinuity along the translation](ChargeLimit/WardEpsilon.lean).
3. [`moving`](ChargeLimit/WardMoving.lean) controls the secant
   by the translated derivative, followed by an ordinary fixed-test
   limit. [`edge_limit`](ChargeLimit/WardTable.lean) applies this at
   the actual spacing. Dividing a generic correlation error by
   $a_n$ would require a rate that the hypotheses do not give.

The theorem is about the breaking paired with a strictly ordered
test. For coincident points the finite identity in Section 1 still
applies. No continuum extension through those diagonals is assumed
in this limit. See the [two-point criterion](BREAKING.md) for
when the limits at **all** orders must be zero.
