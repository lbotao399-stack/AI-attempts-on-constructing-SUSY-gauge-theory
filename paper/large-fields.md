# How much of the large-field bound follows before blocking?

[Step 9](main.tex) · [Cutoff](cutoff.md) · [Ordered sources](sources.md) · [Free symbol](november.md#gap-locality-and-the-free-pole) · [Exact finite checks](check_large.py)

There are $N^4$ matter sites, $(2N)^4$ gauge sites and $96N^4$
plaquettes counted once. Use the article's antiperiodic gluino and
$W_\beta(U)=e^{\beta\operatorname{Re}\operatorname{Tr}U/2}\eta(U)$
with $\beta=4/g^2$. Integrate with Haar **probability** on each fine
link. Here $\|1-U\|$ is the operator norm in the doublet. The fixed
cutoff $\eta$ is a nonnegative continuous class function, positive at
one, supported in the admissible domain and maximal at one. The
[positive-type construction](cutoff.md#positive-type) has the last
property by its two-point Gram inequality. The bare definition
`IsCutoff` by itself does not require that maximum.

In the massless partition function $Z_A$ use the vacuum coefficient
$\operatorname{Pf}(CD)/\operatorname{Pf}(C)$ with both top coefficients
in the same order. At $m=1$ it equals one, as in
[Step 3](sources.md#which-coefficient-the-code-extracts).
For $0<g\le 2^{-11}$ require also
$\eta(U)\ge\eta(1)/2$ whenever $\|1-U\|\le g/2$. This holds for
all sufficiently small $g$ at the same cutoff, independently of $N$.
The following bounds use only the finite theory.

$$
\boxed{
2^{-1184N^4-17}g^{144N^4+3}
\le \frac{Z_A}{W_\beta(1)^{96N^4}}
\le (2g^3)^{48N^4-3}.}
$$

For a finite source polynomial $F$ in ordered gluino words, assume
the sum of the absolute values of its measurable coefficients is
at most $B$ at each gauge field. Suppose these coefficients vanish
unless at least $k$ different plaquettes have $\|1-U_p\|\ge\delta$,
where $\delta\ge0$. No fixed choice of these plaquettes is required.
With the **physical** denominator the bound is

$$
\boxed{
|\langle F\rangle|
 \le B\,2^{1232N^4+14}g^{-12}e^{-k\delta^2/g^2}.}
$$

This controls rare configurations with many large plaquettes. For a
fixed number of specified plaquettes the volume factor prevents a
uniform small bound. The last section gives a different estimate for
one plaquette in the probability measure without insertions.

## One word at a fixed gauge field

For a skew matrix $A$, denote its ordinary top Berezin coefficient by
$\operatorname{Pf} A$, with an orientation used consistently in each
dimension. Two elementary changes of variables give its modulus. Put

$$
R=\begin{pmatrix}1&-1/2\\1&1/2\end{pmatrix},
\qquad
R^T\begin{pmatrix}-A&0\\0&A\end{pmatrix}R
=\begin{pmatrix}0&A\\A&0\end{pmatrix}
=\begin{pmatrix}1&0\\0&A\end{pmatrix}^{T}
 \begin{pmatrix}0&1\\-1&0\end{pmatrix}
 \begin{pmatrix}1&0\\0&A\end{pmatrix}.
$$

Scalar entries stand for multiples of the identity. Subtract the first
row of blocks from the second to obtain $\det R=1$. The central skew
form on the right has exponential
$\prod_{\text{slots }j}(1+\theta_j\xi_j)$ and top coefficient of
modulus one. Replacing every variable by $\mathrm i$ times itself
takes $A$ to $-A$ without changing that modulus. A top monomial under
a linear substitution acquires its determinant even if the substitution
is singular. Taking absolute values on both sides therefore gives

$$
|\operatorname{Pf} A|^2=|\det A| .
$$

With a word of distinct generators inserted, only pairings of its
complement survive. The word order gives one sign. A repeated label or
an odd unfilled degree gives zero. Every compression of a contraction
is a contraction. Its determinant has modulus at most one by taking
the product of the eigenvalues of its positive square and then the
square root.

On the support of the gauge weight, $D=(1+\gamma_5\operatorname{sign}H)/2$
is the mean of two unitaries, and $C$ is unitary. Expanding
$(2D-1)^\dagger(2D-1)=1$ gives $D^\dagger+D=2D^\dagger D$.
For **real** $m$, substitute $D_m=m+(1-m)D$ to get

$$
 \|D_m v\|^2=m^2\|v\|^2+(1-m^2)\|Dv\|^2\le\|v\|^2
 \qquad (|m|\le1).
$$

Apply the preceding calculation to $A=CD_m$. Every ordered insertion
thus has unnormalized coefficient of modulus at most one, including
at a zero of the vacuum coefficient. At $m=0$ the oriented vacuum
coefficient itself lies in $[0,1]$.

The SU(2) identity $2-\operatorname{Re}\operatorname{Tr}U_p=\|1-U_p\|^2$
now gives

$$
 \frac{W_\beta(U_p)}{W_\beta(1)}
 =e^{-2\|1-U_p\|^2/g^2}\frac{\eta(U_p)}{\eta(1)}
 \le e^{-2\|1-U_p\|^2/g^2}.
$$

In particular the absolute numerator is at most
$B W_\beta(1)^{96N^4} e^{-2k\delta^2/g^2}$, since the total Haar mass
is one. This first bound pays for each marked plaquette but loses the
entire integration volume of the small fields. To divide by $Z_A$, keep
half of the Wilson exponent for that volume.

The Lean proofs of [orientation](../formal/overlay/Paper/Orientation.lean),
[the independent pairs](../formal/overlay/Paper/Hyperbolic.lean),
[the two changes of variables](../formal/overlay/Paper/DoubleIntegral.lean)
and [the uniform minor bound](../formal/overlay/Paper/MinorBound.lean)
use the literal target top coefficient. [The Wilson cost](../formal/overlay/Paper/Marked.lean)
and [the integrated polynomial bound](../formal/overlay/Paper/LargeField.lean)
give the unnormalized estimate. The estimates that follow require
additional arguments.

## How many independent plaquettes can be integrated?

Use coordinates $0,\ldots,2N-1$. From the origin travel in increasing
axis order without crossing a seam. The prefixes give a spanning tree.
The positive nonwrapping edge in direction $i$ starting at $x$ is on
the tree precisely when every coordinate after $i$ is zero. Fix these
links to one. Each successive vertex rotation is an incoming Haar link
multiplied by known group elements or inverted. The other links undergo
left and right translations, hence retain product probability Haar
measure. This argument applies to the invariant denominator. For
the numerator first use the pointwise word bound to obtain a gauge
invariant majorant.

There remain $4(2N)^4-((2N)^4-1)=48N^4+1$ links. Leave one seam edge
per direction free, the one with all transverse coordinates zero.
Each other link can be replaced by a distinct elementary plaquette.

1. For a nonwrapping nontree $i$-edge at $x$, take the largest $j>i$
   with $x_j>0$. Use the $i,j$ square based at $x-\hat j$. Its two
   $j$-edges are on the tree. The earlier $i$-edge has smaller
   coordinate sum.
2. For an $i$-edge crossing the seam choose a transverse $j$ with
   $x_j>0$, for instance the largest. In the same square both
   $j$-edges are nonwrapping. The other seam edge has smaller
   transverse coordinate sum.

Order the free seam variables first, then the first list by coordinate
sum and the second by transverse sum. Each new square contains one
previously unused link, exactly once. This proves distinctness too.
For fixed earlier variables the change is multiplication on the two
sides, possibly after inversion. It preserves Haar measure. The rule
also works at $2N=2$, where the two positive edges joining a pair of
neighbors are distinct. There are $48N^4-3$ integrated squares. The
four remaining variables account for the difference of twelve in
the two powers of $g$.

Drop every other normalized weight and retain the factor
$e^{-\|1-U_p\|^2/g^2}$ on each of these squares. By writing
$U=\cos\theta+\mathrm i\sin\theta\,n\cdot\sigma$ with $n$ a unit
three-vector and $\sigma$ the Pauli matrices, Haar probability is the
uniform probability on the unit three-sphere. The angular density is
$2\sin^2\theta/\pi$ for $0\le\theta\le\pi$. Since
$\|1-U\|=2\sin(\theta/2)\ge 2\theta/\pi$,

$$
 \int_{\mathrm{SU}(2)} e^{-\|1-U\|^2/g^2}\,dU
 \le\frac2\pi\int_0^\infty\theta^2 e^{-4\theta^2/(\pi^2g^2)}\,d\theta
 =\frac{\pi^{5/2}}{16}g^3<2g^3 .
$$

This proves the upper bound for $Z_A$. For the source numerator the
other half of the exponent pays $e^{-k\delta^2/g^2}$, in addition to
the same integral bound.

## Free Pfaffian without a volume-dependent minimum eigenvalue

For the free symbol write $q_\mu=1-\cos p_\mu$ and
$b=\sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}q_\mu-1$.
Denote the positive square root of the free Wilson square by $R(p)$.
The Clifford relations give

$$
 1\le R(p)^2=b^2+
 \sum_{\substack{\mu=0,\ldots,3\\\text{axes}}}\sin^2p_\mu
 =1+2\sum_{\substack{\mu<\nu\\\text{axis pairs}}}q_\mu q_\nu
 \le49 .
$$

Here $0\le q_\mu\le2$. Hence $R(p)+b\ge 1+b\ge q_0$ and
$2R(p)\le14$. In each of the twelve spin and color slots the squared
singular value of the free overlap operator is

$$
 \frac{R(p)+b}{2R(p)}
 \ge\frac{1-\cos p_0}{14}
 =\frac{|1-e^{\mathrm i p_0}|^2}{28}.
$$

The antiperiodic phases in a single direction are exactly the $N$
roots of $z^N+1$. At $z=1$ the product of distances is two. Each such
phase occurs at $N^3$ choices of the other momenta. Take the square root
of the absolute determinant for the oriented Pfaffian. Its value at
the free field is at least

$$
 2^{6N^3}\,28^{-3N^4}\ge2^{-15N^4}.
$$

Using only the smallest free singular value in every slot would lose
a power of $N$ per slot.

## Interpolation to real link variables

On the tree-fixed slice restrict each remaining link to the angular
ball $\theta\le g/8$. Write it as $\exp(\mathrm i X_e)$,
$X_e=\theta\,n\cdot\sigma$, and replace it by
$\exp(\mathrm i z X_e)$ with a common complex parameter $z$. Tree links
stay fixed. Write $f(z)=\operatorname{Pf}(CD(z))/\operatorname{Pf}(C)$
with the same generator order in both factors. For real $0\le z\le1$
the plaquette bound is $4g/8=g/2$. In particular the
cutoff is positive and $f(z)\ge0$ there.

For complex $z$ continue each reverse link by the inverse, keeping $z$ holomorphic. On the adjoint the generator norm is at most
$2\|X_e\|$, by diagonalizing the two fundamental eigenvalues. Multiplying
the two exponential series for a hop and dropping their joint constant
gives an error at most $e^{4|z|g/8}-1$ in either orientation. Each of
the eight Wilson hopping coefficients has spin norm one. For $|z|\le4$,

$$
\begin{aligned}
 \|H(z)-H(0)\|&\le8(e^{2g}-1)\le8/1023<1/120,\\
 \|H(z)^2-H(0)^2\|&\le(14+1/120)/120<1/8,\\
 \|1-H(z)^2/64\|&\le 63/64+1/512=505/512 .
\end{aligned}
$$

The exponential bound uses $e^u\le(1-u)^{-1}$ for $0\le u<1$.
The binomial series in $1-H(z)^2/64$, multiplied by $1/8$, gives a
holomorphic continuation of $(H^2)^{-1/2}$ on a neighborhood of the
closed disk, with norm at most $\sqrt{8/7}$. Thus the continued
$D=(1+\gamma_5 H(H^2)^{-1/2})/2$ has norm below 16. Skew symmetry
of $CD$ continues entry by entry from the real segment. Since
$|\operatorname{Pf}C|=1$, the determinant bound gives
$|f(z)|\le16^{6N^4}=2^{24N^4}$ throughout the disk.

Take $n=40N^4$ distinct nodes
$t_j=1/2+j/(2(n-1))$ for $0\le j<n$. For their Lagrange polynomials
$L_j$ the values at zero satisfy

$$
 \sum_{\substack{0\le j<n\\\text{nodes}}}|L_j(0)|
 \le\sum_{\substack{0\le j<n\\\text{nodes}}}
 \frac{[2(n-1)]^{n-1}}{j!(n-1-j)!}
 =\frac{[4(n-1)]^{n-1}}{(n-1)!}
 \le(4e)^{n-1}<2^{4n}.
$$

The factorial inequality follows by keeping one term in the series
for $e^{n-1}$. Integrate
$f(z)z^{-1}\prod_{\text{nodes }j}\frac{-t_j}{z-t_j}$ around $|z|=4$.
Its residues at zero and at the nodes are $f(0)$ and $-L_j(0)f(t_j)$.
Consequently

$$
\begin{aligned}
 \left|f(0)-\sum_{\substack{0\le j<n\\\text{nodes}}}L_j(0) f(t_j)\right|
 &\le 2^{24N^4}3^{-n}\le 2^{-16N^4},\\
 \sum_{\substack{0\le j<n\\\text{nodes}}}|L_j(0)| f(t_j)
 &\ge 2^{-15N^4}-2^{-16N^4}\ge2^{-16N^4}.
\end{aligned}
$$

The same nodes work for **every** choice of link directions and angles
in the ball. This is why the estimate survives integration.

## Integrate before dividing

The Haar mass of one ball is at least
$8(g/8)^3/(3\pi^3)>(g/8)^3/24$ by $\sin\theta\ge2\theta/\pi$.
Under $\theta\mapsto t_j\theta$ its pushed density relative to Haar
on the smaller ball is bounded by

$$
 \frac{\sin^2\theta}{t_j\sin^2(t_j\theta)}
 \le t_j^{-3}\le8,
$$

using concavity of the sine on this interval. The density refers to
the restriction of Haar to the ball **without dividing by its mass**.
Integrate the preceding lower bound over the product of $48N^4+1$
balls. Every node integral is bounded above by $8^{48N^4+1}$ times the
integral of $f(1)$ over the same product of balls by positivity. Thus

$$
 \int_{\text{product of balls}} f(1)\,dU
 \ge 2^{-176N^4}\left(\frac{g^3}{24\cdot8^3\cdot8}\right)^{48N^4+1}
 \ge 2^{-176N^4-17(48N^4+1)}g^{144N^4+3}.
$$

Each normalized plaquette weight there is at least
$e^{-1/2}/2\ge1/4$. Include all $96N^4$ such factors. The negative
exponent of two is
$176N^4+17(48N^4+1)+192N^4=1184N^4+17$. This proves the asserted
lower bound. Division into the numerator estimate gives the exponent
$1184N^4+17+48N^4-3=1232N^4+14$ and the factor $g^{-12}$.

## A single plaquette and the large-field threshold

The oriented vacuum coefficient and gauge weight define a probability
law after division by $Z_A$. Leave half the action in the integral as
above. Without any union bound one obtains

$$
\begin{aligned}
\mathbb E\exp\left(g^{-2}
 \sum_{\substack{p\\\text{plaquettes}}}\|1-U_p\|^2\right)
 &\le2^{1232N^4+14}g^{-12},\\
\sum_{\substack{p\\\text{plaquettes}}}\mathbb E\|1-U_p\|^2
 &\le g^2\left[(1232N^4+14)\log2+12\log(1/g)\right].
\end{aligned}
$$

The second inequality controls the curvature term in the
[small-mode count](low-modes.md#the-sharp-and-smooth-laws).
It follows from Jensen's inequality, or directly by applying $e^x\ge1+x$
to the exponent minus its expectation. Translations by two fine lattice
units in any direction permute the matter sites. Moving the antiperiodic
cut is conjugation by a diagonal matrix of signs. The induced change of
basis acts on twelve components per site, so the determinant of each
site permutation and each sign change is one. The gauge weight and
Haar measure are invariant as well. Each plaquette lies in an orbit of
$N^4$ plaquettes of the same orientation and base parity. No translation
by a single fine link is used. For every fixed plaquette $p$ and $s>0$,

$$
 \mathbb P\{\|1-U_p\|\ge gs\}
 \le\frac{1232\log 2+(14\log2+12\log(1/g))/N^4}{s^2}.
$$

For the article's Step 9, the statement that $e^{-c\,s(g)^2}$ beats
every power of $g$, for fixed $c>0$, requires exactly

$$
 \frac{s(g)^2}{\log(1/g)}\longrightarrow+\infty .
$$

Indeed the logarithm after division by $g^q$ is
$q\log(1/g)-c\,s(g)^2$. If the ratio stays bounded along a subsequence,
choose $q$ above $c$ times that bound. In particular $s(g)=\sqrt{\log(1/g)}$
gives exactly $g^c$ and fails. The choice
$s(g)=\exp[(\log\log(4/g^2))^2]$ has the required growth and $g s(g)\to0$.
It uses the scale function of Step 8 at $x=4/g^2$.

If $k\ge\rho N^4$ with a fixed $\rho>0$, take $\delta=g s(g)$ in the
normalized source bound. For any fixed $q>0$, choose $g$ small enough
that

$$
 \rho s(g)^2\ge1246\log2+(12+q)\log(1/g).
$$

Then $|\langle F\rangle|\le B g^{qN^4}$ for all $N$. No summation over
subsets is needed for the event that at least this many squares are bad.

For a **single** square the probability estimate tends to zero uniformly
in $N$, but at the displayed Step 8 threshold it does not yield a bound
by $g^q$. For a small connected region the factor $2^{1232N^4+14}$ in
the polynomial estimate is still global. Step 9 requires estimates
charged to the region itself, with its sources and the weights produced
by previous steps. The bare argument does not give that locality.
