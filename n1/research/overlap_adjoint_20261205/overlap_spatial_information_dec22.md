# Conditional information for slabs in all four overlap directions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.

Use [the two degrees (1)–(5)](overlap_spatial_expansion_dec22.md)
and [the separation estimate (1)](overlap_spatial_separation_dec22.md).
All logarithms are natural. Let $P$ be any law in
[short interval (1)](overlap_short_slab_entropy_dec22.md).
Thus, with $m=e^{-N^2}$, on the torus $N=32\cdot3^i$,
$A=N^3$, $V=N^4$, $\ell=1+\log\beta$,
$s=\ell^{33}/\beta^{3/2}$ and $\beta/\log N$ in a fixed compact
positive interval,
$$
 D_{\rm KL}(P\Vert\mathbb P_{\rm g})\le C Vs,\qquad
             h_P=\log\|dP/d\mathbb P_m\|_\infty=o(A).              \tag{1}
$$
Relative entropy is integrated against its first probability.
Use the original smooth gauge law, antiperiodic gluino time,
periodic space and one positive Majorana power. This includes the
massless vacuum and the original fixed-grid terminal top law with
all saturated fields by short interval §1. In particular no spatial
spin change is made when using a spatial axis below.

## 1. Absolute square roots of separated sums

Consider probabilities $\mu,\nu$ and a bounded complex kernel
$f$ given by a sum of $R$ products of bounded functions of the
separate variables. The density
$$
                 g(x,y)=|f(x,y)|^{1/2}+\epsilon,\qquad\epsilon>0,
$$
after probability normalization against $\mu\otimes\nu$,
is bounded by $1+\sqrt2 R$ times **a product probability density**.

Indeed let $b(x)=\int |f(x,y)|^{1/2}d\nu(y)$. For $b(x)>0$
use the rows $f(x,\cdot)/b(x)^2$ in their complex span modulo
$\nu$-null functions, of dimension $n\le R$. In any basis their
coordinate vectors are bounded: the square-root integral is
continuous in the finite coordinates by subadditivity and is
positive on the compact unit sphere. Select $n$ such rows with
coordinate determinant at least half the supremum in modulus.
When $n>0$ this supremum is positive and finite. By Cramer's
rule every other normalized row has expansion coefficients of
modulus at most two. Thus its absolute square root is bounded
by $\sqrt2$ times the sum of the absolute square roots of the
chosen rows. Each of these has integral one. For the conditional
$y$-density of $g$ add the constant one to that envelope, also
covering $b(x)=0$. The zero-dimensional case uses just the
constant. Normalize the envelope, and use the actual first
marginal as the other factor. This proves the claim.

For any probability $P_1$ absolutely continuous relative to the
resulting normalized law $Q_1$, the mutual information, namely
the relative entropy to the product of its own marginals, satisfies
$$
              I_{P_1}(X:Y)\le D_{\rm KL}(P_1\Vert Q_1)
                                           +\log(1+\sqrt2 R).       \tag{2}
$$
Use the product just constructed as a competitor. Both marginal
divergences to the competitor are nonnegative by the chain
rule. We will use (2) conditionally, so there is no need to select
these bases measurably across conditioning values.

## 2. Restoring the physical density

For any two arrays $X,Y$ separated by at least
$\beta\ell^2/4\le d\le N/2$ in the axial coordinate, write $W$
for all other links and use the associated filter. Put
$$
 \begin{aligned}
 g &=\mathbf1_{\mathcal G} \exp(-\mathrm{Tr}\,J_c/2)
                           |F_*|^{1/2}+e^{-V^2},\\
 dQ &=g\,d\mathbb P_{\rm g}/\mathbb E_{\rm g}g,\qquad
 E_d=C V e^{-c\omega d}.
 \end{aligned}
$$
This is a comparison probability only. At each fixed $W$ the
pure conditional is a product. The first summand in $g$ is
the absolute square root of a separated kernel of rank at most
$R$ of separation (1), because the indicator and exponential
factor by [filter §§2–3](overlap_spatial_filter_dec22.md).
By filter (5) that summand lies between $e^{-E_d} p_*$
and $e^{E_d}p_*$. By the integrated estimate (5) of the two
degrees and the vacuum lower bound in filter (1),
$$
 \mathbb E_{\rm g}g\le 2e^{E_d} Z_m/Z_{\rm g},\qquad
 \mathbb P_m\{p_*<p_m/2\}\le 2e^{-cD_*}.                             \tag{3}
$$
The probability of the same event under $P$ is at most
$2e^{h_P-cD_*}$, where $D_*=a+V(1+\log T)/T$, $T=\beta^6$.
In particular $D_*/A\to\infty$. Off this event the logarithm
of $dP/dQ$ is at most $h_P+2E_d+\log 4$. Everywhere on the
support of $P$ use $p_m\le1$ and the added constant to bound
it above by $h_P+E_d+\log 2+V^2$. This gives
$$
              D_{\rm KL}(P\Vert Q)\le h_P+2E_d+C .
$$
Apply (2) at each $W$, average, and drop the nonnegative
marginal divergence of $W$. Hence for the conditional mutual
information, averaged under $P$,
$$
 \boxed{\displaystyle
 I_P(X:Y\mid W)
 \le h_P+C\left[V e^{-c\omega d}+\log V+
                     \frac r d(\ell K+\beta K')\right].}           \tag{4}
$$
Here $r=\lceil C_1\ell/\omega\rceil$, $\omega=s^{1/4}$,
$K=\lceil C_2 Vs\ell\rceil$ and $K'=K$ for $d<\beta^{12}$,
$K'=\lceil C_2 D_*\rceil$ otherwise. This reasoning uses
integrated absolute errors. Neither the conditional density
at a vacuum zero nor its logarithm needs to be compared to
a positive number pointwise.

## 3. Interleaving intervals

Choose any integer length $L$ with $L\ge\beta\ell^2$ and
$Ls\to0$. In the selected direction the interval starting at
$j$ has slices $j,\ldots,j+L-1$. Let $X_j$ be all axial links
internal to it and all transverse links in its interior slices,
omitting the transverse links on both end slices. For a link
array $X$ write
$$
 d_P(X)=D_{\rm KL}\big(P(X\mid X^c)\Vert
                           \mathbb P_{\rm g}(X\mid X^c)\big)
$$
averaged under $P$, with $X^c$ the complete link complement.
We prove without conditioning away an exceptional event
$$
 \boxed{\displaystyle
    \frac1N\sum_{j\ {\rm starts}}d_P(X_j)
         \le C h_P+C A\big[Ls+\beta^{-1/8}\ell^{40}\big]=o(A).}    \tag{5}
$$
The constants can depend on the entropy bound in (1).
For $\mathbb P_0$ this holds for **each** $j$, by translating
the links, restoring the temporal seam by site signs, and
using invariance of the two probabilities.

At any start $b$ let $M_0$ here denote the largest power of two
at most $N/(8L)$. Take the $M_0$ intervals with starts
$b+2Li$, $0\le i<M_0$. Given the other links the pure conditional
is a product between the intervals, since their incident faces
are disjoint. At level $p$ of a binary subdivision group the
indices $i$ by residue modulo $2^p$. Split each group into
its two residue classes modulo $2^{p+1}$. Write $X,Y$ for the
two unions of arrays and $W$ for all remaining links. The
separation is at least $d_p=2^pL$, also across the wrap, since
the combined span is at most $N/4$. At every such split
$$
              d_P(X)+d_P(Y)=d_P(X\cup Y)+I_P(X:Y\mid W).           \tag{6}
$$
Indeed the reference kernels depend only on $W$. The joint
conditional divergence is the sum of the two conditional
marginal divergences given $W$ and one mutual information.
Conditioning each child on its sibling adds that information
twice instead. All these quantities are finite by (1).

Sum (6) down the tree. The root costs at most $C Vs$ by (1)
and the chain rule. After division by $M_0$, level $p$ costs
at most the right side of (4) multiplied by
$2^p/M_0\le16 d_p/N$. The sum of the multipliers is at most
one. Thus $h_P+C\log V$ suffices for the first and logarithmic
terms. The exponential term costs
$CA\sum_{p\ {\rm levels}}d_p e^{-c\omega d_p}$, smaller than
$A\beta^{-2}$ eventually since $\omega L/\ell\to\infty$.
For the degree terms divide also by $A$.
There are at most $C\log N\le C\beta$ total levels and
at most $C\ell$ with $d_p<\beta^{12}$. Their summed cost is
at most
$$
 C\left[\beta r\ell\,K/V+
             \ell\beta r K/V+\beta^2 r(D_*+1)/V\right]
                             \le C\beta^{-1/8}\ell^{40}.
$$
In fact $\beta r s\ell^2\le C\beta s^{3/4}\ell^3
=C\beta^{-1/8}\ell^{111/4}$, and
$(D_*+1)/V\le C(\ell/\beta^6+1/N)$.
Here $s^{3/4}$ gains strictly more than one power of
$\beta^{-1}$. Using the small-distance price $K'=K$
on all levels would lose this conclusion. The root divided
by $M_0$ costs $C ALs$. Averaging the result over all $b$
makes every individual start uniform. This proves (5).

In particular (5) holds for the top on its given grid and
for the massless vacuum, without any change to the spatial
spin signs. Only the latter conclusion has been made uniform
in each individual start by symmetry. Conditional entropy of
an entire interval alone does not estimate the terminal
Pfaffian in original vacuum units.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
