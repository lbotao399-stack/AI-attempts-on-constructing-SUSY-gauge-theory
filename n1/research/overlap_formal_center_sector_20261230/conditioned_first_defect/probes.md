# Simultaneous gauge rank readings and the first two coefficients

Use CE = conditional_excess_counts at
`93a114007a00833e22d218fd022e851dee9551d4`, with the fixed events,
original corrected links and four AP seams of CE/README and top
laws of CE/defects (C1)–(C2). Keep the hard determinant, accidental
kernels, $t=(a\rho^2)^{r/2}$ and $k_T=h,r$ in the two sectors.
Write $P_T=P^T_t$, $G=\mu_B/G_B$, $w_T=dP_T/dG$ and $V=N^4$.
Use the **second moment** in the proof of CE/history (H3), with
its tube and fitted-trajectory assumptions including that the fixed
residual contains the indicated tube
$$
 G w_T^2\le \exp(C V s_*),\qquad
 s_*=(1+\log\beta)^{33}\beta^{-3/2}.                             \tag{H1}
$$
Indeed $w_T$ is the divided clip on $T$ over its mean under $G$.
The numerator is at most $\beta^{k_T}C(1/\beta)$ and the lower
mean costs in CE/history fit $C V s_*$ in the exponent.
The argument also applies to the width-three calculation with
its own normalized law and hard factor at fixed power $p\ge1$
by CE/pencil (P5).

## A family of rank probes at polynomial precision

Take the $d=V/8$ links in one direction with prescribed transverse
parities as in CE/history §2. No plaquette sees two of them.
Observe at each link the conditional pure-gauge rank of a specified
incident corrected plaquette trace. Given the exterior off this
class the conditional laws factor into Haar times the actual
corrected face factors, normalized separately. The traces have
no atoms by the Haar trace law, so the ranks are independent
uniform variables even given that exterior. For fixed $P>0$
set $l=\lceil P\log_2 N\rceil$ and let $X_i\in\mathbb F_2^l$
be the first $l$ binary digits of each rank. Write $Z$ for the
exterior or any observation of it, including the empty observation.
One may use a later block of $l$ digits and include preceding
digits in $Z$. Only the independent uniform law of $X$ given
$Z$ under $G$ is used.

Choose a uniform permutation of the $d$ labels, taking disjoint
consecutive groups $B_j$ of $k$ labels for $1\le j\le n=\lfloor d/k\rfloor$.
Choose independently at each label a uniform invertible binary $l$
by $l$ matrix $R_i$. Draw this recorded design $S$ independently
of the gauge field. Read
$$
 H_j=\sum_{i\in B_j}R_i X_i\quad\text{in }\mathbb F_2^l,
 \qquad k=\left\lceil C_0\log N/\log\beta\right\rceil.          \tag{H2}
$$
These are scrambled bitwise sums, one $l$-bit reading per group,
with no raw individual result. The groups can have large spatial
diameter. Given $Z,S$, the law of $H$ under $G$ is uniform product $U$.

For $W=Z$ or $(Z,H)$ at fixed design let $g_{T,j|W}$ be computed
using $P_T(\cdot\mid W)$, with norm $|f(0)|+\int_0^1|f'|$ in
the sweep variable $x$ of CE/defects. For every fixed $L>0$
and sufficiently large $C_0$,
$$
 \mathbb E_S\mathbb E_{P_T}\sum_{j=1,2}
 \|g_{T,j|Z,H}-g_{T,j|Z}\|=O(N^{-L})
 \qquad (T=\mathcal I,\mathcal A).                               \tag{H3}
$$
This is weighted over actual histories including the exterior.
There is no pointwise exterior assertion. For $Z$ empty we can
use the **same** histories in both sectors. Except for an $O(N^{-L})$
fraction under the design and uniform readings, both conditional denominators are positive
and
$$
 \sum_{j=1,2}\|(g_{\mathcal A,j|H}-g_{\mathcal I,j|H})-
             (g_{\mathcal A,j}-g_{\mathcal I,j})\|\le N^{-L}.     \tag{H4}
$$
The exceptional fraction under either actual joint design and
reading law is also $O(N^{-L})$. Increase $L$ before applying
Markov's inequality to choose a fixed design satisfying both
sector bounds, including (H4) with only the reading random.
A comparison on a fixed positive fraction of those common
readings suffices. Such a comparison remains open.

## How many joint observations can be controlled

For any fixed real test $|f|\le w_T$ put $h(Z)=G[|f|\mid Z]$
and $b(Z)=G[f^2\mid Z]^{1/2}$. For prescribed $B>0$ we prove
$$
 \mathbb E_S\int |G[f\mid Z,H]-G[f\mid Z]|\,dG_Z\,dU=O(N^{-B}).
                                                                     \tag{H5}
$$
Here $G_Z$ is the pure marginal and the conditional means use
the fixed design. Constants are uniform in the test, which must
be chosen independently of the design. Take for example
$C_0=4(B+P+10)$ and use $B=3L+20$ for (H3)–(H4).

For a nonzero output frequency $v=(v_1,\ldots,v_n)$ supported
on $j$ groups put $s=kj$ and
$$
 c_v=G[f(-1)^{\sum_i v_i\cdot H_i}\mid Z].
$$
The $U$-squared norm of the difference in (H5) at fixed $Z,S$
is $\sum_{v\ne0}|c_v|^2$. For $s\le d s_*$ and $0<\theta\le1$
we claim
$$
 \mathbb E_S |c_v|^2\le\left(\frac{2s}{d\theta}\right)^s
                       \|f\|_{1+\theta\mid Z}^2.                   \tag{H6}
$$
First randomly partition the labels into $j$ bins of sizes
$\lfloor d/j\rfloor$ or $\lceil d/j\rceil$ assigning one bin to
each active group. Choose a uniform $k$-subset independently
in each bin. By permutation symmetry this reproduces the law
of the active groups. Given the bins and matrices, each label in
a bin now supplies just one sign, its character for that bin's
frequency. The signs are independent uniform under $G$ given $Z$.
The expectation of $f$ given the signs and $Z$ has degree-$s$
Walsh coefficients including every group choice. There are at
least $(d/(2s))^s$ choices by $\binom{a}{k}\ge(a/k)^k$.
The sum of their squares is at most
$\theta^{-s}\|f\|_{1+\theta\mid Z}^2$.

For this inequality the sign noise operator multiplying Walsh
level $q$ by $\theta^{q/2}$ has norm $L^{1+\theta}\to L^2$ at
most one. Indeed for a uniform sign $\epsilon$ and $p=1+\theta$,
$\|a+u b\epsilon\|_p^2$ has second derivative at least
$2(p-1)b^2$ away from zero hits. Differentiate twice, discard the
nonnegative outer second derivative term and apply Jensen to get
$\mathbb E|a+u b\epsilon|^{p-2}\ge\|a+u b\epsilon\|_p^{p-2}$.
The first derivative is continuous across hits and vanishes
at zero. Integrating to one proves the one-bit inequality.
Tensorize by applying the first-coordinate inequality at each
remaining argument, moving $L^p$ outside $L^2$ by Minkowski
and using the remaining-coordinate inequality. Conditional
expectation is contractive. This proves (H6).

Take $\theta=s/(d s_*)$. Interpolate to obtain
$\|f\|_{1+\theta\mid Z}\le h(Z)^{1-u} b(Z)^u$ for
$u=2\theta/(1+\theta)$. Hölder in $Z$, $G h\le1$ and (H1)
therefore cost at most $e^{Cs}$ after integrating this norm.
There are at most $(n 2^l)^j$ frequencies of support $j$.
By Cauchy in the design and readings followed by integration
over $Z$, this level contributes at most
$$
            (n 2^l)^{j/2}(C s_*)^{kj/2}.                           \tag{H7}
$$
Thus we average square roots **before** integrating the exterior.
Since $C s_*\le1/\beta$ eventually, $n\le N^4$ and
$2^l\le2N^P$, the sum of (H7) is $O(N^{-B})$.

For $s>d s_*$ keep the active groups fixed. The $s$ characters
$R_i^\mathsf T v_j$ on labels $i\in B_j$ of active groups are
independent and uniform on the $2^l-1$ nonzero input frequencies.
Their products range over an orthonormal family given $Z$ under $G$.
Thus $\mathbb E_S |c_v|^2\le b(Z)^2/(2^l-1)^s$. Summing squares
and applying Cauchy, the cost of level $j$ in (H5) is at most
$$
 e^{C d s_*}(n 2^l)^{j/2}(2^l-1)^{-kj/2}.
$$
Since $k\to\infty$, $P>0$ is fixed and $kj>d s_*$, this is
$\le e^{-c_P kj\log N}$ eventually, sufficient even after
summing all levels. This proves (H5).

## Conversion to the actual covariance

Write $p=G[w_T\mid Z,H]$, $p_0=G[w_T\mid Z]$.
For fixed $|Y|\le1$ let $Y_1,Y_0$ denote its conditional means
in $P_T$ with and without $H$, set to zero if undefined. Then
$$
 p(Y_1-Y_0)=G[w_TY\mid Z,H]-G[w_TY\mid Z]-(p-p_0)Y_0.
$$
Use (H5) twice. The $L^1(P_T)$ cost of this change averaged over
designs is $O(N^{-B})$. In particular for every design-dependent
$|\phi(Z,H)|\le1$ the absolute conditional covariance
$|\operatorname{Cov}_{P_T}(Y,\phi\mid Z)|$ costs that much on
average over $P_T$ exteriors and designs. One can take a supremum
over $\phi$ **inside** the average since the conditional absolute
difference dominates that supremum.

Let $D_0=3V$, $U_m=\sum_i d_i(x)^m$ and $K_x=U_1'(x)$ counting
$d_i(1)>x$ almost everywhere. The three bounded tests
$$
 K_x/D_0,\qquad 2x K_x/(2D_0),\qquad 2U_1 K_x/(2D_0^2)
$$
give the derivatives of the raw conditional means of $U_1,U_2,U_1^2$
up to these normalizations. Integrate the absolute estimates in $x$
by Tonelli. These means vanish at zero. The square of the first
conditional mean costs at most another $2D_0$ times its change in
norm by the product inequality in CE/defects. Inserting
$g_1=-E U_1$ and $2g_2=E U_1^2-(E U_1)^2-E U_2$ yields (H3),
with costs $O(V N^{-B})$ and $O(V^2 N^{-B})$ respectively.
When $Z$ is empty, (H5) for $w_T$ gives total variation distance
$O(N^{-B})$ from $U$ averaged over designs. Transfer the exceptional
set from Markov's inequality in each sector to this common law, then
take a union. This proves (H4), counting undefined histories as
exceptions.

These estimates remove the contribution of a specified family of
high-order rank correlations to *changes* of the conditional defects.
They do not estimate the covariance with raw unsummed link readings
or the value already present given the exterior. The smallness here
uses both the group design and (H1).
