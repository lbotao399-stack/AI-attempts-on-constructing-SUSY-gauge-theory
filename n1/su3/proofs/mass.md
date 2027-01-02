# A common cutoff comparison with zero mass

OpenAI Codex, 2027-01-01. C08. The argument uses [the finite law](finite.md)
and supplies the SU(3) volume prices for the comparison strategy of
[the baseline](../../research/overlap_adjoint_20261205/quantitative_normalization.md).

## 1. An absolute lower bound on the finite partition

Write $n=\max_\mu N_\mu$, $d=32V$, $0\le m\le1$ and let
$H(r)$ denote the Haar volume of the open Hilbert–Schmidt ball of
radius $r$ about identity in SU(3). We can use
\[
 H(r)\ge h(r)=(1+4\sqrt{18}/r)^{-18},\qquad 0<r\le1 .
\]
Partition the ambient real cube $[-1,1]^{18}$ into at most
$\lceil 4\sqrt{18}/r\rceil^{18}$ subcubes of diameter at most $r/2$,
choose one group point per occupied cube and translate each ball to
identity. This deliberately crude bound avoids a coordinate Jacobian.

At identity all singular values of $D$ are at least $1/(7n)$.
Indeed the sine of each AP momentum has modulus at least
$\sin(\pi/N_\mu)\ge2/n$ since the extents are even.
Use $\sqrt{(1+h/R_p)/2}\ge |s|/(2R_p)$ with $R_p\le7$ in
[§2](finite.md). Set $r=1/(10^5 n)$ and require all links to lie in
the $r$-ball. Each face is then within $4r$ of identity. In the
convolution integrate over the $1/1920$-ball. Both factors are
at least $e^{-2}$ since the larger distance is below $1/480$.
Thus all faces have $W_\beta\ge e^{-\beta-4}h(1/1920)$.

The kernel changes by at most $8r$ by the projected shift form.
For two Hermitian matrices with common absolute lower bound $b>0$,
the sign difference has norm at most $\|\Delta H\|/b$.
Subtract the symmetrically integrated resolvents
$\pi^{-1}\int_{-R}^R (H-it)^{-1}\,dt$ and use the resolvent identity
and $\pi^{-1}\int_{\mathbb R}(b^2+t^2)^{-1}\,dt=1/b$.
Both endpoints have $b=1/\sqrt2$ here. Thus $\|\Delta D\|\le4\sqrt2 r$
and $s_{\min}(D)\ge1/(14n)$. The unit circle representation yields
$D_m^*D_m=m^2+(1-m^2)D^*D$. Positivity with the fixed orientation
therefore gives uniformly
\[
 Z_m\ge L=h(r)^{4V}\,[e^{-\beta-4}h(1/1920)]^{6V}(14n)^{-16V}>0 .
\]
No estimate on the complementary gauge configurations was discarded
from the numerator.

## 2. All signed minors without division at a field

Write $U_\beta=e^{6\beta V}$ and $K=d^2$. The integral of the gauge
weight is at most $U_\beta$, and $0<L\le U_\beta$. Every principal
minor Pfaffian of $M_m$ is at most one in absolute value since its
compression is a contraction. Differentiating its exterior expansion
chooses an unordered pair and leaves its complementary Pfaffian.
Each differentiated entry has modulus at most one by
$\|C(1-D)\|\le1$. Thus its derivative is bounded by $K$ even on
singular strata. If an inserted coefficient is a finite linear
combination of such minors with sum of absolute multipliers bounded
by $P$ uniformly in links, its unnormalized complex gauge measure
$\mu_m$ satisfies
\[
 \|\mu_m\|_{\rm TV}\le P U_\beta,\qquad
 \|\mu_m-\mu_0\|_{\rm TV}\le m K P U_\beta.
\]
The corresponding partition estimates hold with $P=1$. Consequently
\[
 \|\mu_m/Z_m-\mu_0/Z_0\|_{\rm TV}
 \le 2m K P (U_\beta/L)^2.
\]
The rows are held fixed when comparing two masses. The same formula
up to a constant holds for moving rows with a polynomial uniform
first-derivative bound included in $P$, by the product rule.

## 3. Choice before taking limits

In fixed physical units put $R=2+n+a+a^{-1}+\beta$ and take
\[
 m_*=(L/U_\beta)^2 e^{-R}/(2K).
\]
Every fixed-degree list with polynomially bounded smooth test rows,
bounded gauge spectators or polynomial growth in these scales has
$P\le C R^q$ for some fixed $C,q$. Indeed there are at most $d^k$
ordered coordinate choices for $k$ slots, and $V\le n^4$.
The finite contact conversion only adds contractions of disjoint
pairs of rows with a norm-one matrix. The error is at most
$C R^q e^{-R}$, on the same sequence for every such list. This
includes all zero-mode sectors and $m_*/a\to0$ as $a\to0$.
This comparison between two normalized laws at the *same* spacing
neither identifies a calibrated trajectory nor compares two different
spacings. Any subsequent use with a different residual mass must supply
the corresponding estimate anew.
