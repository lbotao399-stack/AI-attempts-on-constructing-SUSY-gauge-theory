# Which bound would actually certify the original determinant?

Human operator: Guo Shaoyang. Author: ChatGPT, GPT-6 Astra Pro, /root.
Date: 1 December 2026, Asia/Shanghai. B08 companion to Issues #147/#149.
This note analyzes only the denominator and its two-history representation.

## 1. Keep the original common family

Every asymptotic comparison in this packet uses exactly

\[
 3\mid N,\quad N\ge36,\quad t=N/3,\quad
 \beta_N=4\log N,\quad
 J_N=\left[\max\left(-\frac1{2592},-\frac3{25\log N}\right),
                   \frac1{2592}\right].
\]

This is #223's forest mass interval. The term "forest" in that inherited
mass-window name and the graph-theoretic forest of a chosen shared
exterior are different objects. No condition on the chosen exterior
is concealed in the mass interval.

The original full physical current is c=c_2(t)>0. Put
d=delta/c^2. The shared-exterior formulas in forest_and_cycles.md keep
the factor Zg/(Zc) in each entire Berezin amplitude and give

\[
 d=S_H-C_H^{\rm cov},\qquad
 S_H=\mathbb E(F_1G_2-F_2G_1),\qquad
 C_H^{\rm cov}=\operatorname{Cov}(F_1,G_2)
                    -\operatorname{Cov}(F_2,G_1).
\tag{1}
\]

No conditional Pfaffian quotient appears. The original gauge-only
auxiliary probability is positive; the negative-mass physical
Majorana functional has not been declared a positive probability.

## 2. Exact finite-regulator acceptance budget

Suppose a genuinely validated computation at the identical N,m,beta
returns a complex number s with |S_H-s|<=eta, and a rigorous upper
bound R on |C_H^cov|. The reverse triangle inequality gives

\[
 |\delta|\ge c^2\max(0,|s|-\eta-R).
\tag{2}
\]

Thus |s|>eta+R is a sufficient nonzero-determinant certificate.
All quantities refer to the same mass and the original physical
vacuum. This is a conditional acceptance test; no such s or eta
for the complete B08 integral was computed in this packet.

For a forest exterior, R=0 exactly. That sharing leaves the two
histories independent on gauge-invariant observables, so (2)
does not provide an easier lower-bound supplier by itself.

For a cyclic exterior, let T be its spanning forest, r the chord
count, and p_H the number of original plaquettes meeting a chord.
The new rigorous choice of R is

\[
 R=\frac43 e^{2\beta p_H}
   \min\left\{
     \Gamma_H,\,
     \sqrt{D(F_1)D(G_2)}+\sqrt{D(F_2)D(G_1)}
   \right\},\quad p_H\le6r,
\tag{3}
\]

where Gamma_H is the full derivative Gram in (5a) of the companion.
Computing or bounding this source-dependent right side is a
remaining task. The complete conditional-law derivative contains

\[
 X\mathbb E(f\mid K)=\mathbb E(Xf\mid K)
                  -\beta\operatorname{Cov}(f,XA\mid K).
\tag{4}
\]

Both terms remain. Differentiating a complete Berezin coefficient
also differentiates every source factor and the original fermion
density. Its density derivative contains the complete additional
Majorana bilinear. Squaring that whole derivative in (3) is an
unsewn second-moment problem with a shared gauge field. It is not
the physical sewn Hilbert--Schmidt current norm.

## 3. What #223 actually permits

The immutable input cut_rate.md (24) supplies, for the original
independent-history retained determinant delta_R, with its original
normalization,

\[
 \epsilon_N=\sup_{m\in J_N}
       |\delta-\delta_R|/c^2,\qquad
 \limsup_N\frac{\log\epsilon_N}{N\log N}\le-\frac52 .
\tag{5}
\]

The source supplies no numerical onset and no retained determinant
margin. A validated lower bound |delta_R|/c^2>=M_N would give

\[
 |\delta|/c^2\ge M_N-\epsilon_N.
\tag{6}
\]

The comparison requires M_N>epsilon_N. A rate
liminf inf_m log(M_N)/(NlogN)>=-alpha with alpha<5/2 suffices
asymptotically; equality of the rates is undecided without constants.
This threshold is inherited from #245, not a new result here.

A lower bound for a retained shared-exterior expression can be used
in (6) only after checking its exact representation. If the exact
retained quantity has separately gauge-invariant source factors,
the forest/cycle theorem applies to those factors. If its cut
indicator is not invariant under the original vertex changes,
that theorem cannot be reused unchanged. This packet does not
assert such invariance for #223's center-lift cut. It retains
#223's independent-history cutoff statement literally.

In particular, small omitted independent-history first moments
do not control second moments of common-exterior sources. There
is no inequality in #223 that licenses replacing these missing
second moments by epsilon_N. A new common-exterior retention
scheme needs its own error certificate.

## 4. Quantitative rate target for the actual correction

Write S_N=NlogN. If the minimum in (3) has a proved uniform
upper rate -rho on J_N and limsup p_H/N<=lambda, then

\[
 \limsup_N\sup_{m\in J_N}
       \frac{\log|C_H^{\rm cov}|}{S_N}
 \le-\rho+8\lambda.
\tag{7}
\]

The coarser form is -rho+48kappa if limsup r/N<=kappa.
Thus rho>5/2+8lambda would put this correction allowance
strictly below #223's certified exponential error scale.
For r=o(N), the comparison factor has zero S_N rate, but the
full source derivative Gram still needs decay faster than
exp[-(5/2)S_N]. For r of order N^4 the present comparison is
far too expensive to provide that conclusion from modest
source control.

This compares upper-rate envelopes. Since (5) is only an upper
bound, it does not prove a ratio to the unknown exact omission
error tends to zero: that error could vanish or decay still
faster. No finite numerical comparison at N=36 follows.

For preserving a separately supplied determinant margin of
rate alpha, the relevant covariance condition is instead
rho>alpha+8lambda. Neither condition has been proved for the
specific B08 sources in this packet.

## 5. Why the second route does not rescue an L2 proof

The actual original positive-mass Majorana measure already has
simple-loop shared-exterior covariances bounded below by

\[
 \operatorname{Var}_{\mu_m}\frac12\operatorname{tr}U_C
 \ge\frac{N^{-48}}{39200},
 \qquad 0\le m\le1/2592.
\tag{8}
\]

This theorem uses every original field and the full original
Pfaffian; its proof is in forest_and_cycles.md (10). It refutes
universal exponential covariance suppression from positivity,
gauge invariance or exterior sharing alone. The loop is not a
B08 source, so it does not establish a nonzero value or a lower
bound for the specific antisymmetric difference in (1).

On negative masses within the same J_N, the actual helical
crossing theorem instead gives the original normalized
two-history estimator X_d with

\[
 \mathbb E_{\rm abs}^{\otimes2}
   [f\,\mathbf1_{\{|X_d|>R\}}]
 \sim 2C_N^2 I_f\,R^{-2}\log R,\qquad I_f>0.
\tag{9}
\]

It has a globally finite first absolute moment and an infinite
second moment at each such fixed regulator. Its local moment
threshold is q=2; no global finiteness for 1<q<2 is inferred.
The singular charts occur at nonexceptional masses in
[-1/(2N),-1/(4N)] for sufficiently large compatible N. This
subinterval is used to disprove a variance bound uniform over
J_N, not to replace J_N or to identify the tuned mass.

The determinant subtraction in the actual full K_delta is
nonzero on these crossings, so it does not cancel the product
pole. Positive full-current/E/B Grams do not repair this
fieldwise inverse-Pfaffian second moment. The integrated
delta is nevertheless finite, and no claim about inverse
moments of the deterministic scalar delta_N(m) follows.

### 5.1 The available fractional inverse moments

The second route does have a bounded positive result. Applying the
original all-link sublevel theorem with 4N^4 links gives
a_N=1+1/(16N^4). For every 0<q<a_N, the independent histories satisfy

\[
 \mathbb E_{\rm abs}^{\otimes2}|X_d|^q
 \le\left(\frac{C_N\|K_\delta\|_\infty}{\|p\|_\infty^2}\right)^q
       \left(\frac{a_N}{a_N-q}\right)^2 L_N^{2q/a_N}.
\tag{10}
\]

The full explicit L_N and its assumptions are in fractional_moments.md.
This supplies some q>1 at every finite regulator while the guaranteed
range shrinks to one. The stronger one-link q<5/4 conditional bound
keeps two exterior-dependent Pfaffian scales in its denominator.
Their exterior inverse moments remain a separate estimate.
Neither upper bound supplies the determinant margin or covariance
decay needed in (2)--(7), and neither is a claim about delta_N(m)^(-1).

## 6. Exact remaining supplier and handoff

The first route now isolates a precise quantity: the complete
normalized cycle-derivative Gram Gamma_H, or the signed
covariance difference itself, on the original J_N and beta_N.
It also needs a validated corrected retained determinant
margin with the same source, vacuum and current normalization.

The alternative physical inverse-Pfaffian L2 route is ruled out
uniformly on that same window. A signed polynomial method,
a valid integrable estimate using different structure, or an
actual determinant-margin computation is still required.
No numerator endpoint, critical root, critical trajectory,
score, ownership or scientific acceptance statement is changed.
