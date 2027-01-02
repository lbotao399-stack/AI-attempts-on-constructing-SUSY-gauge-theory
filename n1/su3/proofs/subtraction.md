# A local subtraction for the first high current pair

OpenAI Codex, 2027-01-01. E05. The
[baseline acceptance argument](../../research/openai_november_reproduction_20261201/overlap/E05_FIRST_LIFT_CURRENT_LOCAL_SUBTRACTION.md)
requires a local expression before gauge averaging. We use a polynomial
approximation on the [first octet lift](lift.md) with no additional
spectral assumption.

## 1. Exact ordered pair

Fix $\ell>0$, $N$ a multiple of six, $a=\ell/N$, $g^2=K/\log N$,
$\beta=6/g^2$, $K>0$, $m\in[0,1]$. Use smooth spin tests $f,h$
with all four AP signs. Let $J_x,R_y$ be two clover-current rows
of [ward §1](ward.md), or a current and a clover-linear spectator,
with the indicated spin components. Their operator norms are bounded
by a fixed $B$ by the clover bound in ward §2 and the fixed number
of spin and colour indices. With $M,G$ from lift §5 the ordered pair,
at fixed remaining $\chi$, is
\[
 a\sum_{x,y}\bar f(ax)
 \{ J_x(M\chi)_x(M\chi)_y^T R_y^T
                  +K_{xy}\}h(ay),\qquad
 K_{xy}=-J_xG_{xy}C^{-1}R_y^T .
\]
The prefactor is $a^{8-7}$ for two bare currents, with any prescribed
constant field conversions multiplied afterwards. The scalar,
remaining exponential, gauge fibre and all tags are exactly those of
lift §5. Keep the first term unaltered. The second is independent of
$\chi$, so integrating the exact remaining density against that term
multiplies it by $\mathrm{Pf}(CD_m)$. At a physical zero it vanishes
and the first term keeps the whole saturated pair. This split concerns
the ordered two-row coefficient with bounded additional gauge probes.

## 2. Strict link locality

By lift §2, $\|K_{xy}\|\le(2B^2/c)e^{-a_0d(x,y)}$. To make the link
dependence local, put $\tau=c/4$, $u=\sqrt{1-c^2/4}<1$. Then
$\|I-\tau L\|\le u$ by $\Re L\ge c$, $\|L\|\le2$.
Replace the sign series in finite §2 by its partial sum through $k$,
producing $L_k$ with $\|L_k-L\|\le49(97/98)^{k+1}$.
Choose the least $k\ge0$ making this at most
$\min(N^{-10},(1-u)/(2\tau))$. Thus $\|I-\tau L_k\|\le v=(1+u)/2<1$.
Take
\[
 G_{\rm loc}=\tau\sum_{j=0}^l(I-\tau L_k)^j,\qquad
 l=\min\{j\ge0:v^{j+1}\le N^{-10}\}.
\]
The geometric tail costs at most $\tau N^{-10}/(1-v)$.
The inverse identity bounds the other error by
$c^{-1}\tau N^{-10}/(1-v)$. Consequently the error is at most
$C_0N^{-10}$ in operator norm and in each block on the entire support.
The approximant uses only paths of length at most
$R=l\max(2k+1,16)$ with the actual seam signs. Its coefficients
depend only on links within radius $R+4$ of the first site, including
the clovers. Here $R=O((1+\log N)^2)$, so the physical radius vanishes.
The constants in this proof can be large. No numerical efficiency
of the polynomial approximation is assumed.

## 3. Taylor coefficients and discarded part

For each pair choose a shortest lift $x+r=y+Nw$, breaking ties once
and for all. Write $\varepsilon_w=(-1)^{\sum w_i}$.
Using $K^{\rm loc}$ with $G_{\rm loc}$ in place of $G$, define
\[
 k_\alpha(x;U)=a^{1+|\alpha|}\sum_y
        K^{\rm loc}_{xy}\varepsilon_w r^\alpha/\alpha!,
 \qquad |\alpha|\le4 .
\]
All open colour endpoints cancel by covariance of the actual paths
and rows. These are local gauge-invariant spin matrices. Use the
subtraction $\sum_{x,\alpha}\bar f(ax)k_\alpha(x;U)\partial^\alpha h(ax)$.
The exact kernel has uniformly bounded row moments through order five
by the exponential estimate. In each moment of order $j\le5$ the
replacement costs at most $B^2C_0N^4(2N)^jN^{-10}$, so the local
kernel has the same uniform moment property. The replacement error
on the original pair is $O(a N^8 N^{-10})=O(a^3)$ at fixed $\ell$.
Taylor expansion on the AP cover for $h(ay)=\varepsilon_w h(ax+ar)$
now costs at most $C\|f\|_\infty\|h\|_{C^5} Va^6=O(a^2)$.
No expansion of the fluctuating curvature is made. We obtain
$\sum_x\|k_\alpha(x;U)\|\le C_\alpha Va^{1+|\alpha|}$,
in particular $O(a)$ at the highest degree.

To obtain ordinary coefficient densities, use on $[-1/2,1/2]$ the
polynomial $\rho$ representing evaluation at zero on degree at most
four under the integral inner product. Its monomial Gram matrix
$(\int t^{i+j}\,dt)_{0\le i,j\le4}$ is positive definite, and the
coefficient vector is its inverse applied to $(1,0,0,0,0)^T$.
Spread each coefficient over its centered cell by
$a^{-4}\rho^{\otimes4}((u-ax)/a)$. This preserves moments through
degree four, has constant total variation cost $\|\rho\|_1^4$ and
enlarges the physical radius by at most $2a$. The product
$\bar f\,\partial^\alpha h$ is periodic. Its fifth-order Taylor
remainder costs at most $C a^5\sum_{x,\alpha}\|k_\alpha(x;U)\|=O(a^2)$
for fixed smooth tests. This gives the integral of a local differential
expression through degree four.

All errors are uniform in the fine links before gauge integration.
Multiply by any bounded gauge spectator and use the positive normalized
vacuum weight of finite §5. The same error bound times its supremum
holds after integration, even at zero mass. Two additional factors
of $g^{-1}$ still leave $O(a^2\log N)$ and highest total variation
$O(a\log N)$. Neither an unbounded collar force nor higher fermionic
spectator collisions are covered by that last estimate.
