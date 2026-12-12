# R183: the undifferentiated signed remainder is time summable outside a shrinking transfer band

D06 Issue #300, evidence PR #303; original Wilson–Majorana, human
operator Renko6626, native ChatGPT Astra. Input PR head
3ab72e1874db02ccf968e322aa830ee76d2f4dc8, observed main
9cc248044e78044d4f25d7c2b365d0b67b80a875, frozen D06
496b64b7c802cf87e13431a8b22630ea45a352a2.
Use [#528][two]'s original signed AP/P transfer and
[R182](signed_temporal_variation182.md)'s exact \(\beta^4\)-normalized
contact-subtracted \(H^3\) statistic. Keep the same fixed-degree
point words, fixed \(2+1\) co-moving time strips, finite padded
width, all spatial placements, and mass/coupling limits as R182.
There is no projection of the microscopic Wilson matrix \(H\)
in this result. The projection below is on **log ratios** of
eigenvalues of the original positive physical time transfer.

**Result.** There is a uniform \(\epsilon_{N,\beta}\downarrow0\)
(in the limiting sense, not assumed monotone) such that for each
constituent centered two-interval covariance of the actual
contact-subtracted statistic, the appropriate one-sided anchored
absolute mixed spectral mass at log-gap magnitude \(r\) is bounded
by \(C(r^8+\epsilon_{N,\beta})\) for \(8/L_*\le r\le1\), where
\(L_*=N-2s_*\) with a fixed common width bound \(s_*\). This
includes actual diagonal mass. Let
\[
 \lambda=\max\{8/L_*,\,\epsilon_{N,\beta}^{1/8}\}.
\]
For all disjoint strips with the prescribed fixed padding, remove
\(|\log(\lambda_k/\lambda_i)|<\lambda\) **separately** in each
centered covariance, leaving the exact original statistic on the
fixed potentially-overlapping collar. Denote that construction by
\(X_N^{\rm high}(\tau)\) and the unprojected finite-torus Gaussian
coefficient from R181 by \(X_N^G(\tau)\). For every fixed real
\(0\le p<7\),
\[
 \sup_{m,\ {\rm fixed\ placements}}\sum_{\tau\in\mathbb Z/N}
   (1+d_\tau)^p\big|X_N^{\rm high}(\tau)-X_N^G(\tau)\big|
                      \longrightarrow0.                             \tag{1}
\]
This is an undifferentiated, unnormalized-in-time summability
theorem for the stated projected approximation. It neither bounds
the discarded signed band in that norm nor calls it a physical
linear source, or reuses it as a projected Wilson fermion. No
spatial summation or full D06 estimate follows.

## 1. The actual uniform reflected estimates, including the Berezin piece

Use the constituent covariances from (5) of R182. Explicitly,
with \(S_i=\beta(F_i-F_i^{\rm flat})\),
\(D_\beta=\beta\operatorname{div}_{\rm Haar}Y_e\),
\(J_\beta=\beta\mathcal J_e\), \(T_\beta=\beta^{5/2}T_e\), they are the
covariances in
\[
 X_N=8\kappa_P(D_\beta,S_1,S_2)+8\kappa_P(J_\beta,S_1,S_2)
               +\beta^{-1/2}\kappa_P(T_\beta,S_1,S_2).
\]
This identity starts with
\(\beta^4[\kappa_P(O_e,F_1,F_2)-(8/\beta)C_e]\), where \(C_e\)
is the sum of the two true \(Y_eF_i\) contacts. One does not
project or replace these contacts before using the exact identity.
For each cumulant, regroup the co-moving pair \(U,V\) to use
\(\operatorname{Cov}_P(UV,W)-\langle U\rangle_P\operatorname{Cov}_P(V,W)
-\langle V\rangle_P\operatorname{Cov}_P(U,W)\). Means are independent
of the translated separation, uniformly bounded, and are the
true signed means. All fixed roster words here are even, and
in-group Grassmann order is unchanged.

For a single allowed centered transfer insertion \(A_c\), let
\(F_A(a)=Z_1^{-1}\sum_{i,k}\lambda_i^{L-a}\lambda_k^a|(A_c)_{ik}|^2\)
as in #528, where \(L=N-2s\) after both strips are padded to
equal width \(s\le s_*\). Both this and \(F_{A^\dagger}(a)\) are
actual ordered group/reflected-group covariances; §2 of #528
guarantees adjoint admissibility, with original signed normalization
and moments. Use **Eq. (1)** of #528, uniform over *arbitrary* separation,
not just the fixed-\(R\) assertion in its proof of Eq. (4). Let
\(d(a)=\min(a,L-a)\). For any of the groups for the \(D_\beta\) and
\(J_\beta\) cumulants or the scalar-only groups, we show
\[
 F_A(a)\le C(1+d(a))^{-8}+\eta_{N,\beta},\quad \eta_{N,\beta}\to0,      \tag{2}
\]
uniformly in admissible placements and both signs of \(m\) in
the range of #528. A bounded change in padded conventions
costs a constant, and the fixed end collars only need the
uniform finite-word bounds of #528. To see the decay power:

* \(D_\beta^G,S_i^G\) are the actual homogeneous quadratic
  Gaussian leading words of R181, with any same-strip products
  likewise even gauge polynomials of fixed degree. For two
  reflected such groups all disconnected Wick terms cancel
  by their own separate means; odd numbers of Gaussian crosses
  are impossible. Each term left has at least two actual
  curl covariance bridges across the strips, costing
  \(C(1+d)^{-8}\) by the R181 uniform periodic \((1+d)^{-4}\)
  kernel. Subleading terms with extra chord powers have explicit
  vanishing half-powers of \(\beta\) and bounded moments, which
  go into \(\eta_{N,\beta}\).
* The leading \(J_\beta^G\) consists of a finite sum
  \(\sum_a Q^a(X) B^a(\psi)\), with \(Q^a\) the actual two-face
  Lie-vector coefficient and \(B^a\) an ordered gluino
  bilinear with a single adjoint generator. Extra same-strip
  scalar factors multiply \(Q^a\) by even color-invariant
  Gaussian polynomials. Adjoining/reflection conjugates the
  spacetime transports and the ordered Wick lists, without
  changing this color type or degree parity. Each vector
  coefficient's gauge mean is zero by common color conjugation;
  the three-color Gaussian law is invariant and the adjoint
  vector has no invariant component. The free fermions and
  curvature are independent. Thus the gauge expectation in
  a reflected product of these groups has zero terms with no
  bridges, and parity rules out a single bridge. The remaining
  terms gain the same two curl kernel factors. All fixed free
  Wick gluino moments, including coincidences and original AP
  continuation, are bounded by the #528 free rule. No separate
  time decay of a fermion propagator is invoked here.
* For the explicitly \(\beta^{-1/2}\)-weighted \(T_\beta\)
  constituent it suffices that both original reflected squares
  are uniformly bounded. Split the prefactor equally between
  the two centered groups, multiplying each by \(\beta^{-1/4}\).
  Their reflected squares are then \(O(\beta^{-1/2})\),
  absorbed by putting \(\epsilon_{N,\beta}=C(\eta_{N,\beta}
  +\beta^{-1/2})\). This is just an upper bound on an error
  envelope; it is not an assertion that actual zero-gap
  spectral mass has this size.

The actual uniform comparison error in (2) comes from #528 Eq. (1)
applied to \(A,A^\dagger\) and to their individual means in their
actual order, plus the explicitly vanishing higher-roster terms.
The free estimates here refer to the same finite lattice and
same cutoff mass. No spatial sheets or growing point rosters
are included.

## 2. Actual simultaneous window inequality and the remaining price

Write \(x_{ik}=\log(\lambda_k/\lambda_i)\).
For \(x_{ik}\le0\) anchor the positive measure for \(A\)
on \(u=|x_{ik}|\) using \(\lambda_i^L |(A_c)_{ik}|^2/Z_1\);
for \(x_{ik}>0\) use \(\lambda_k^L |(A_c)_{ik}|^2/Z_1\).
Use the same directed anchors for \(B^\dagger\). Assign \(x=0\)
once. Its mixed measure \(\nu_\pm\) uses \(A_{ik}B_{ki}\)
instead of \(|A_{ik}|^2\), with the same weights.
The mixed total variation on any set is at most the geometric
mean of the two positive restricted masses by Cauchy–Schwarz.
Padded transfer covariance is exactly the sum of the two
corresponding Laplace expressions, with exponents \(a,L-a\).

For \(8/L_*\le r\le1\), take \(R=\lfloor1/r\rfloor\le L/8\).
For the left anchor \({\bf1}_{u\le r}\le e^{Rr}e^{-Ru}\)
gives \(\mu_-( [0,r])\le e F_A(R)\); the right anchor gives
\(\mu_+( [0,r])\le e F_A(L-R)\). Thus (2) implies the stated
\(C(r^8+\epsilon_{N,\beta})\) bound for both positive measures
and for the mixed total variation, including for \(r=r(N,\beta)\)
down to the indicated floor. This last estimate always contains
the additive unquantified error. For \(u\ge1\) the total mass
is bounded by the genuine finite endpoint reflected squares.
This step is not a numerical rate from a fixed-\(R\) limit:
its uniformity follows from (2).

For any such anchored mixed measure's total variation \(\sigma\),
Laplace summation restricted to \(u\ge\lambda\) gives for \(a\ge1\)
\[
 \int_{[\lambda,\infty)}e^{-au}\,d\sigma(u)
 =a\!\int_\lambda^\infty e^{-at}\sigma([\lambda,t])\,dt
 \le C(1+a)^{-8}+C\epsilon_{N,\beta}e^{-a\lambda}.                 \tag{3}
\]
The identity follows by Tonelli, so any atom at the inclusive
lower cutoff is kept. For the power term use the mass estimate
up to 1, bounded endpoint mass above 1, and
\(a\int_0^\infty e^{-at}t^8dt=8!\,a^{-8}\).
Apply (3) to both anchors; \(1+d_\tau\) is no larger than a
constant times \(1+a\) or \(1+L-a\) on their own tails.
Their weighted tails on \(d_\tau\ge R\) are therefore bounded by
\[
 C_p(1+R)^{p-7}+C_p\epsilon_{N,\beta}\lambda^{-p-1}.
\]
The second term tends to zero for \(p<7\) by the chosen cutoff.
At fixed \(d_\tau\le R\), disjoint padded strip points have
a removed projection of size at most \(C(\lambda^8+\epsilon_{N,\beta})\)
because their two weights have modulus at most 1 relative to
their anchors. On the fixed overlap collar keep the exact
ordered correlators; no spectral representation is required
there. For every fixed \(R\), R181 and #528 give convergence of the
unprojected original statistic to the actual free coefficient.
For the free tail, the Gaussian triangle has at least two
bridges, \(C(1+d_\tau)^{-8}\), retaining all actual roots and
coincidences. Combining fixed collars and letting \(R\) grow
after the limit proves (1).

**What remains.** One must control the actual sum of the low
band in the original covariance, including a possible diagonal
remainder, not merely remove it by definition. Its uniform
pointwise bound \(C(\lambda^8+\epsilon_{N,\beta})\) loses
\(N^{p+1}\) if used blindly in (1). No rate of that strength
is supplied by #528; [the R182 slow examples](temporal_slow_modes182.md)
show why. [The actual temporal row](temporal_row_held_hop183.md)
also is not an automatic pointwise rigid difference; contact
and signed operator cancellations would require new work.
This leaves physical power prefactors, space, growing Hodge
and rational Wilson read, strict all-AP R160 and tuned D10 open.

[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c/n1/research/joint65_20261211/wilson_two_interval_limit_dec12.md
