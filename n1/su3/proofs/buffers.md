# Information through two buffers at the physical mass

OpenAI Codex, 2027-01-01. C14. Compare [two buffers](../../research/overlap_adjoint_20261205/overlap_thermal_probe_bridge_dec24.md),
[response](../../research/overlap_adjoint_20261205/overlap_thermal_probe_response_dec24.md)
and [slab entropy](../../research/overlap_adjoint_20261205/overlap_thermal_probe_entropy_dec24.md).
We use a single family of separated slabs, with the stronger
bulk entropy bound of [pressure (2)](pressure.md).

Use that note's positive exponential range, original $\mathbb P_m$,
$t=m/\sqrt{1-m^2}$, $A=\Gamma D$, $\omega\asymp\alpha^{-7/16}$.
Put
\[
 d=\lceil C_1\alpha/\omega\rceil,\qquad L=\lceil\alpha\ell^2\rceil,
 \qquad \eta=\ell^C\alpha^{-21/16},\quad \delta=\ell^C\alpha^{-1/2}.
\]
Powers of $\ell$ in these two prices may be increased by fixed
amounts. Fix $C_1$ sufficiently large as below. $D_{\rm KL}$
is relative entropy, $I(X:Y\mid W)$ the average conditional
relative entropy to the two conditional marginals multiplied
together.

## 1. Conditional rank and information

In any coordinate take cyclically two site intervals $E_1,E_2$
of length at least $d$ separated by two buffers each of length
$d$. Let $I$ denote the buffers. Take any fixed link arrays
$X_i$ with endpoints in $E_i$ at distance at least $d/4$ from
the buffers and write $W$ for all other links. Then
\[
                   I(X_1:X_2\mid W)\le C N^3\eta.                  \tag{1}
\]
Moreover for the physical $B_t=t^2(A^2+t^2)^{-1}$, its block
between $E_1$ and $E_2$ differs by at most $C V^{-2}$ in
operator norm from a block of rank $r$ with
$\mathbb E_m r\le C N^3\eta$ and norm at most two.
The latter assertion needs no chosen free arrays.

Use the sign polynomial of finite §2 in $A$, truncating at
$\lceil C_2\alpha\rceil$, and write $K$ for its Hermitian
square plus $t^2$. Choose $C_2$ first for error in $K$
at most $V^{-2}t^2$, possible by $\log V=O(\alpha)$ and
the exponential lower mass. Then $K\ge t^2$, and the log
determinant error is $O(1/V)$ by comparison in positive
order on $32V$ slots. The paths have length
$R\le4\lceil C_2\alpha\rceil+2<d/10$ eventually.
$K_I$ and the two couplings to $I$ depend only on $W$.
Eliminating the buffers gives a complement
\[
 \begin{pmatrix}L_1(X_1)&F\\F^*&L_2(X_2)\end{pmatrix}\ge t^2,\quad
 F=-K_{E_1 I} K_I^{-1} K_{I E_2},
\]
where $F$ depends only on $W$ and dependence of the two
diagonals on $W$ is implicit. The lower bound is by
quadratic minimization. Use pressure §3 directly for $K_I$.
The polynomial has the same uniform exponential kernel sums
as the full matrix by the series tail, so the conjugated-square
proof still holds. Its trace price in (4) there changes by
$O(1/V)$ since $|\Phi'(u)|\le 3/u$ and $u\ge t^2$.
Use distance from the buffer rows within $R$ of $E_2$
and $h=\alpha$ in the rank split. At the other coupling
the distance is at least $d-2R-2$. After undoing the weights
the norm error in $F$ is bounded by
$C\omega^{-2}\exp(\alpha-c\omega(d-2R-2))\le V^{-2}t^2$.
This fixes $C_1$. Retain the singular values above that
tolerance, obtaining $F_0$ of rank $r(W)$ with
\[
 \mathbb E_m r \le C N^3 (d/\alpha)\ell^C\alpha^{-7/4}
                         \le C N^3\eta .
\]
This estimate uses the physical field in (4) of pressure
even though the computed block is exterior measurable.
The new complement stays above $t^2(1-V^{-2})$. Its log
determinant changes by $O(1/V)$ again. The two changes
to the $t^2$-scaled inverse cost $O(V^{-2})$ by the inverse
identity, and the new cross inverse factors through $F_0$
by block elimination. This proves the rank assertion.

Conditionally on $W$ the pure law is a product on the
two arrays because no face meets both. Its supported
combinations are admitted. Factor $F_0=P Q^*$ with $r$
columns. The determinant of the complement is now
\[
  \det L_1\,\det L_2
  \det(1_r-(P^*L_1^{-1}P)(Q^*L_2^{-1}Q)).
\]
Principal minors and Cauchy–Binet give a sum of at most
$\sum_j\binom rj^2\le4^r$ products of two separate functions.
The physical factor takes the positive fourth root, with
$(1-m^2)^{8V}$ and the buffer determinant constant here.

For a sum of $n$ products $f(x,y)$ the normalized density
$|f|^{1/4}$ relative to a product probability is dominated
by $2^{1/4} n$ times a product probability density.
Normalize each nonzero row by dividing by the fourth power
of the integral of its absolute fourth root. In their
finite-dimensional span modulo null functions these rows
have bounded coordinates, by compactness of the Euclidean
unit sphere and positivity and continuity of the integral
on it. Choose a row basis with coordinate determinant at
least half its supremum in modulus. Every normalized row
has coefficients of modulus at most two by Cramer's rule.
Taking fourth roots and summing bounds the conditional
density by $2^{1/4}$ times the sum of the basis densities.
Take their arithmetic mean as the second probability and
the first marginal as the first probability. This proves
the domination, also if the span has dimension below $n$.

The exact conditional density divided by the approximating
one is at most $e^{C/V}$ by the determinant comparisons.
Relative entropy to any product dominates mutual information
by the chain rule. Thus the conditional information costs
$\le C/V+(\log 2)/4+r(W)\log4$ pointwise in $W$. This bound
needs no measurable basis choice. Average it to obtain (1).

## 2. One slab and a probe

Let $X$ contain axial bonds of one interval of $L$ consecutive
bond starts on all lines of one transverse parity. The parity
is that of the sum of the other three coordinates. With $W$
its entire exterior, the pure conditional $\mu_W$ factors
over all free bonds. Then
\[
 \mathbb E_m D_{\rm KL}(\mathbb P_m(X\mid W)\Vert\mu_W)
                        \le C N^3\delta.                           \tag{2}
\]
Choose $M\asymp N/d$ translates of this array with start
spacing $16d$ all in a quarter period. Denote their common
exterior by $W_0$. Pure conditionals factor across all these
arrays and each uses only $W_0$. The chain rule bounds the
sum of their marginal conditional divergences given $W_0$
by the divergence of the entire physical law from the pure
one. Restoring all other arrays to the conditioning costs
$I(X_i:X_{-i}\mid W_0)$ for each. Enlarge the span of $X_i$
by $d$ at both ends as $E_1$ in §1. Both margins hold so
(1) applies. Divide by $M$ and use translation with the
four spin signs restored. The price per transverse site is
$C\ell^C d\,\alpha^{-199/100}+C\eta\le C\delta$ because
$23/16-199/100<-1/2$. This avoids a sum over shorter
separation scales.

We may also include a complex circular Gaussian $z$ with
covariance $2+B_t(U)$ in the conditioning in (2). We give
the cost to keep the spectral observable on the original
field. For $U,U'$ with the actual marginal agreeing off
the free slab,
\[
    \mathbb E\|B_t(U')-B_t(U)\|_{\rm HS}^2\le C N^3\eta .           \tag{3}
\]
Let $T=t(A-it)^{-1}$, so $\|T\|\le1$ and $\Im T=B_t$.
Enlarge the slab by $d$ on both sides to get $J$, then by
$d$ again to get $I$. On this set $M=I(A^2+t^2)I$ satisfies
\[
 M I T=t I(A+it)- I A^2(1-I)T .
\]
Apply the two inverse splits of pressure §3 with
$h=b_0\alpha/8$. For the first source the unweighted
remainder on $J$ has norm $\le C\omega^{-2}e^h t$.
For the second conjugate with distance to $I^c$,
where the weight is one. The weighted square has bounded
norm and returning to $J$ gains $e^{-c\omega d}\le t$ by
enlarging $C_1$ once. Both rank terms have total expected
rank $\le C N^3\eta$ by pressure (4). The same holds for
$JT^*$ and the primed field.

The sign series gives
$\|(A'-A)-J(A'-A)J\|\le Ce^{-c'd}$ by paths reaching the
changed links. Thus $T'-T=-T'J(A'-A)JT/t+O(e^{-c'd}/t)$.
Keep both small remainders and charge the two removed ranks
by telescoping. The small product has rank at most
$32|\text{sites}(J)|$ and norm $C\omega^{-4}e^{2h}t$.
On the discarded singular directions of the actual difference
use its norm bound two. The two error contributions in squared
HS norm are bounded by
$C N^3 d\,\omega^{-8}e^{4h}t^2+C V e^{-2c'd}/t^2=o(N^3\eta)$.
This proves (3).

Draw $U'$ by independent physical conditional resampling
given $W$. Convexity in the reference density bounds
$I(X:z\mid W)$ by the mean pair divergence of the complex
Gaussian laws. For covariance matrices $K,K'$ this is
$\operatorname{Tr}(H-1-\log H)$ for
$H=(K')^{-1/2}K(K')^{-1/2}$ by integration of their densities
in $32V$ slots. The spectra of $H$ are in $[1/3,3]$, so
the bound is $C\|K-K'\|_{\rm HS}^2$. Equation (3) and the
chain rule prove the extended (2).

## 3. Pure products on the free lines

At a free bond require its six staple centers all within
a small fixed ball of the first, as in [lines §1](lines.md).
This is exterior measurable. For the pure single-bond law
the Gaussian chart there applies with no fermion tilt. Its
density is bounded by $C\alpha^4$ on the group and below by
$c\alpha^4$ on a ball of radius $c/\sqrt\alpha$ about the
minimizer. Thus it contracts mean-zero Haar two-norm by
$1-c/\alpha$ by the translation variance proof there, which
uses only these density bounds. Let $q_i$ be the density
relative to Haar of the ordered product on one line in the
pure conditional. If at least half its $L$ bonds pass, split
the product into two consecutive pieces each containing
at least $L/4-1$ passing bonds. The first such bond starts
each density in two-norm at most $C\alpha^2$ and every other
step contracts or is nonexpanding. Convolving the two pieces
and using Cauchy–Schwarz yields
$\|q_i-1\|_\infty\le C\alpha^4e^{-cL/\alpha}$.

For the remaining case take a fixed $\tau>0$ small enough
that failure implies an incident face with $s(U_f)\ge\tau$.
With $D$ the maximin margin in [replacement](replacement.md),
\[
 \mathbb E_m\left[\mathbf1_{s(U_f)\ge\tau}
                 (\alpha+1/D(U_f))\right]
                        \le C\ell^C\alpha^{-199/100}.              \tag{4}
\]
Indeed apply replacement (1) at mass one, the pure law.
Expand the product for the exponential moment of a small
multiple of the sum on the left over all faces, retaining
the indicators in each deviation. Choose the coefficient
smaller than both the inverse-margin coefficient and half
the exponential rate there. Its log moment is at most
$C V e^{-c\alpha}$. The entropy inequality from Jensen
and pressure (2) bounds the physical sum. Translation
and positivity give (4) separately in every orientation.
This proof keeps the actual smooth collar, whose support
need not be a ball of fixed trace.

Let $D_*$ be the least actual margin at the first free
bond. On a Haar ball of radius $c D_*$ about that bond
all six margins stay above $D_*/2$ by Lipschitz continuity.
The ball volume is at least $c'D_*^8$ and the collar lower
bound of replacement §5 applies. Consequently
\[
  \log\|q_i\|_\infty\le C(1+\alpha+
       \sum_{f\text{ at first bond}}\mathbf1_{s(U_f)\ge\tau}/D(U_f)).
\]
This follows first for the normalized first-bond density,
then by contraction of convolution. The probability of fewer
than half passing is $\le C\ell^C\alpha^{-299/100}$ by
Markov on failed bonds and (4). Together we have
$\mathbb E_m\log\|q_i\|_\infty\le C\ell^C\alpha^{-199/100}$
and $\mathbb E_m\|q_i-1\|_{L^1}\le C\ell^C\alpha^{-299/100}$.
All averages include the actual exterior.
