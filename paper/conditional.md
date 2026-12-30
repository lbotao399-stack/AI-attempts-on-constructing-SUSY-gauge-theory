# A local large-field estimate at fixed two-link transports

[First gauge integral](retained.md) · [Cutoff](cutoff.md) · [Unconditional finite-volume estimate](large-fields.md)

Keep the two-link products $V$ of the massless theory fixed. Use
the [Haar autocorrelation](cutoff.md#a-concrete-choice) with radius
$0<\varepsilon_0\le 2^{-20}$ and the article's $\beta=4/g^2>0$.
Write $r(U)=\|1-U\|$ in the doublet operator norm. Assume

$$
 \max_{\text{retained squares }p}r(V_p)\le d\le\varepsilon_0/64 .
$$

Let $\mathbb P_V$ denote the probability on the remaining fine links
with the fine Wilson weight and cutoff, divided by $W_{\rm eff}(V)$.
This denominator is positive as shown below. The gluino operator is
constant on the fibre. No positivity of its Pfaffian at this $V$ is needed.

For a nonempty set $S$ of distinct fine plaquettes, counted once, and
$\delta>0$, the following bound is independent of the surrounding volume.
Use $\alpha=2^{-14}$ and
$K=((1+e^{-\alpha})/(1-e^{-\alpha}))^4$. The finite constant $C$ below
depends only on the cutoff. If $96K d^2\le\delta^2$, then

$$
\boxed{\displaystyle
 \mathbb P_V\{r(U_p)\ge\delta\ \text{for all }p\in S\}
 \le\exp\left[\left(\frac{CK}{3}-\frac{\beta\delta^2}{24}\right)|S|\right].}
$$

The argument gives a sharper bound with the **local** retained
curvature in place of $d$. No independence between plaquettes is used.

## Fix the gauge within each cell

Use $2x+\mathbf 1+s$ with $s\in\{0,1\}^4$ for the sixteen fine sites
in the cell of $x$. The root is the gluino site, $s=0$. Use increasing
axis order for the tree path to $s$. Set its links to one by gauge
changes at all nonroot sites. This leaves the retained transport and
all plaquette norms unchanged.

There are $64$ positive edges based in a cell. The tree has $15$ edges.
Each of the four straight two-link paths has its first edge in the
tree. Its second edge now equals $V(x,i)$. Thus $45$ free edges remain
per cell, with product Haar probability before the weight. To see the
Jacobian directly, keep each straight **first** link as a variable
and solve for the second by left multiplication and inversion. This
gives the same fibre law as solving for the first, since, at fixed $V$,
$U_1\mapsto U_1^{-1}V$ preserves Haar probability. Convert the tree
variables successively to vertex rotations, each by a Haar translation
or inversion. Given these rotations the free edges undergo only left
and right translations. The argument also works at $N=1$.

Use as reference links one on all internal edges and $V(x,i)$ on
each edge crossing from cell $x$ to $x+\hat i$. A reference plaquette
is one unless it crosses in both of its directions. For each of the six axis pairs, the two crossing coordinates are
fixed at one and either value is possible for each transverse coordinate.
Thus $24$ fine squares per cell read retained plaquettes, four copies
of each. In
particular the reference configuration has positive weight. The cutoff
is strictly positive at $r\le\varepsilon_0/8$ since the two bumps in
the autocorrelation are both positive near the identity of integration.

Here is a local estimate on every configuration in the positive set.
For a free edge $e$ based in cell $x$ let $U_e^0$ be its reference
value. Write $r_p=r(U_p)$ and $d_p=r(U_p^0)$. Then

$$
 \|U_e-U_e^0\|\le 6\max_{\text{fine squares based in }x} r_p .
$$

For an internal edge, append it to the tree path to its tail. Sorting
the new step into order costs at most three adjacent interchanges. The
sorted path is the tree path to its head. For a crossing in direction
$i$ the word is $u\,i\,v\,i$, with $u$ the smaller transverse axes
present at the tail and $v$ the larger ones. Compare with $i\,i\,u\,v$,
which reads $V(x,i)$. Slide the last $i$ past $v$, then the two copies
of $i$ past $u$. The cost is $|v|+2|u|\le6$. Each interchange costs
the distance $r_p$ of that plaquette from one by bi-invariance. Its base is still in the
original cell because a transverse step occurs at most once and at
most one $i$ precedes the swapped pair. The proof uses positive edges
with their base sites, including when the period is two.

Write $U_e=\exp(X_e)U_e^0$ on free edges, with $X_e$ the principal
skew logarithm, and set $X_e=0$ on fixed edges. With
$|X_e|^2=-\operatorname{tr}(X_e^2)/2$ the half-angle identity gives

$$
 |X_e|\le2\|U_e-U_e^0\|
 \le12\max_{\text{fine squares based in }x}r_p
 \le12\varepsilon_0 .
$$

The product of cutoffs therefore has support strictly inside the
product of exponential charts. The normalized Haar density in each
chart is a constant times $(\sin |X_e|/|X_e|)^2$, radially decreasing.

## Why the derivative of the cutoff has the right sign

For SU(2) viewed as the unit sphere in the real quaternions, chordal
distance is $r(g^{-1}h)=\|g-h\|$. The bump in the autocorrelation is
decreasing in distance. If $r(g)<r(h)$, reflect in the hyperplane
bisecting $g,h$, and call the reflection $R$. It preserves surface
measure and swaps $g,h$. Pairing points on the sphere gives

$$
 \eta(g)-\eta(h)=
 \int_{\|x-g\|\le\|x-h\|}
 [b(x)-b(Rx)] [b(g^{-1}x)-b(h^{-1}x)]\,dx\ge0 .
$$

Indeed the half containing $g$ contains the identity, so both
differences are nonnegative. Here $b$ is the cutoff bump. Denote the
smooth radial profile of $\eta$ as a function of
$\phi=r^2/2=1-\operatorname{Re}\operatorname{tr}(U)/2$ by $k(\phi)$.
Thus $k'\le0$ in the interior. Define

$$
 C=135+96\max_{0\le u\le\varepsilon_0^2/128}
                     |k'(u)/k(u)| .
$$

The maximum is taken only where $k$ is strictly positive. No estimate
on a logarithmic derivative at the edge of the support will be used.

## A weighted radial derivative

Let $w_x$ be $\exp(-\alpha\,\mathrm{dist}(x,S))$, using the shortest
number of retained lattice steps from $x$ to a cell containing the
base of a marked square. Set $W=\sum_{\text{cells }x}w_x$. Each
$0<w_x\le1$, the neighboring ratios are at most $e^\alpha$, and

$$
 W\le |S|\left(\sum_{\substack{n\in\mathbb Z\\\text{one-axis offsets}}}
                     e^{-\alpha|n|}\right)^4=K|S| .
$$

For the inequality first use the sum over marked bases in place of
the maximum, then choose one shortest lift of every cell displacement.
Write $w_p,w_e$ for the weights of the cells containing the respective
bases. For an inverse occurrence use the base of the stored positive
edge, even when traversing it in reverse. Differentiate along the vector field $Y X_e=w_e X_e$ on the
free logarithms. Put $a_p=\sum_{\substack{e\in\partial p\\\text{edge occurrences}}}|X_e|$, counting
boundary occurrences. Then $a_p\le48\varepsilon_0$.

Along the simultaneous radial change $X\mapsto tX$ the product of
four unitary factors for $U_p$ has first and second derivative norms
at most $a_p,a_p^2$. This follows by differentiating the product,
including inverses. Integration of the second derivative with weight
$t$ on $[0,1]$ bounds the difference of the derivative at one and the
secant. Replacing the common weight by the four edge weights then gives

$$
 \begin{aligned}
 \|YU_p-w_p(U_p-U_p^0)\|
 &\le w_p\left[(e^\alpha-1)a_p+\tfrac12 a_p^2\right]\\
 &\le w_p\,2^{-13}a_p .
 \end{aligned}
$$

Every edge base is in the same or a neighboring cell.
Here $e^\alpha-1\le\alpha/(1-\alpha)$ and
$\alpha/(1-\alpha)+24\varepsilon_0<2^{-13}$.
On real quaternions the operator norm is Euclidean, with inner product
$\operatorname{Re}\operatorname{tr}(A^\dagger B)/2$.
For $\phi_p=r_p^2/2$, pairing the last estimate with $U_p-1$ gives

$$
 |Y\phi_p-w_p r_p^2|\le
     w_p r_p(d_p+2^{-13} a_p).
$$

If $r_p\ge\varepsilon_0/8$ then
$d_p+2^{-13}a_p\le\varepsilon_0(1/64+48/8192)<r_p$. Hence $Y\phi_p\ge0$ there
and the cutoff derivative can only decrease the density. For smaller
$r_p$ the same estimate gives $|Y\phi_p|\le w_p$. There are $96$
fine squares per cell. Adding the Euclidean divergence $3\cdot45W$
and the nonpositive derivative of the logarithm of the Haar density
gives an upper bound $CW$ on the divergence plus both logarithmic
derivatives. Equivalently multiply through by the product density.
At its zeros the first derivative is zero by smooth nonnegativity.

## Control by the Wilson action

Write $E=\sum_{\text{fine squares }p} w_p\phi_p$ and
$D=\sum_{\text{fine squares }p} w_p d_p^2$, with each face counted once. Each positive edge occurs six times.
The cell estimate gives

$$
 \begin{aligned}
 \sum_{\text{free edges }e} w_e|X_e|^2
 &\le45\cdot 12^2\sum_{\text{fine squares }p}w_p r_p^2,\\
 \sum_{\text{fine squares }p} w_p a_p^2
 &\le4\cdot6\cdot2\cdot45\cdot12^2
       \sum_{\text{fine squares }p} w_p r_p^2
 < 2^{20}\sum_{\text{fine squares }p}w_p r_p^2
 \quad (E>0).
 \end{aligned}
$$

The factor two bounds $e^\alpha$. At $E=0$ both sides vanish.
Cauchy–Schwarz now bounds $2^{-13}\sum_{\text{fine squares }p} w_p r_p a_p$ by
$\tfrac18\sum_{\text{fine squares }p} w_p r_p^2$, and $r_p d_p\le r_p^2/4+d_p^2$.
Introduce $Z_t$ by multiplying the fixed-$V$ gauge integral by
$\exp(t\beta E)$ inside the integral. Its other exponential factor,
up to a constant, is $\exp(-\beta\sum_{\text{fine squares }p}\phi_p)$. For
$0\le t\le1/4$ one has $3/4\le 1-tw_p\le1$. Use the lower bound
on the main term and the upper bound on the two errors to get

$$
 \begin{aligned}
 \sum_{\text{fine squares }p}Y\phi_p-tYE
 &=\sum_{\text{fine squares }p}(1-tw_p)Y\phi_p\\
 &\ge(3/4-1/8-1/4)\,2E-D=3E/4-D .
 \end{aligned}
$$

Integrate the Euclidean divergence of $Y$ times the complete tilted
density. There is no boundary term by the chart support bound. Dividing
by the positive $Z_t$ and writing $\mathbb E_t$ for expectation gives

$$
 0\le CW-\beta\mathbb E_t[3E/4-D],
 \qquad
 \frac{d}{dt}\log Z_t=\beta\mathbb E_t E\le 4(CW+\beta D)/3 .
$$

Integrate from zero to $1/4$. On the marked event $E\ge |S|\delta^2/2$,
so

$$
 \mathbb P_V\{r_p\ge\delta\ \text{for every }p\in S\}
 \le \exp\left(\frac{CW}{3}+\frac{\beta D}{3}
                       -\frac{\beta\delta^2|S|}{8}\right).
$$

Each retained face occurs four times, so $D\le24d^2W$. Hence
$\beta D/3\le8\beta Kd^2 |S|\le\beta\delta^2|S|/12$ by the
threshold condition. Since $1/8-1/12=1/24$, this proves the claim.

## What survives the physical normalization?

Let $\delta=g\,s(g)$ with $s(g)^2/\log(1/g)\to\infty$ and
$g\,s(g)\to0$. For any fixed power $q>0$, once
$s(g)^2/6\ge CK/3+q\log(1/g)$ the bound is at most $g^{q|S|}$.
It applies on the set of retained fields satisfying both displayed
conditions on $d$. The full massless probability of this set **and**
the marked event obeys the same bound. Indeed the remaining factor
$W_{\rm eff}(V)$ times the [oriented vacuum coefficient](large-fields.md)
is nonnegative. Integrate it over the set and bound its integral by $Z_A$.

For a gluino polynomial supported on the marked event, with sum of
absolute coefficients at most $B$, the [ordered minor estimate](large-fields.md#one-word-at-a-fixed-gauge-field)
bounds the absolute top coefficient after the inner integration by

$$
 B\,W_{\rm eff}(V)
 \exp\left(\frac{CW}{3}+\frac{\beta D}{3}
                     -\frac{\beta\delta^2|S|}{8}\right)
$$

on the same retained set. Apply the pointwise absolute bound before
the tree gauge change, so the coefficients need not be invariant.
At a zero mode this need not contain a factor
of the vacuum Pfaffian. Integrating this majorant and dividing by $Z_A$
therefore need not give the same probability bound for gluino words.
The unrestricted retained field, this source comparison, and stability
after later noisy block steps are still required for Step 9.
