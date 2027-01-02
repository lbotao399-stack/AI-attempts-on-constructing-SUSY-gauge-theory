# Locality under changes of gauge links

[Regulator](regulator.md) · [November source](november.md) · [Finite sources](sources.md)

An entry can be small at large separation and still depend on every link.
November Lemma 116.4, pp. 930–931, asks for more. Its expansion must pay for
every site that can change the entry. Here is a direct bound for the operator
used in Step 2, followed by the general inverse argument.

## The three sums

Use the operator norm on each fixed spin and color block. Associate to each
term in an entry a connected support containing its endpoints, both ends of
all links read and every site used to decide whether the term is present.
Its cost $\ell$ covers the size of the support and the path length **before**
reducing modulo the period. For grouped paths use their maximum length and
include their whole stencil. At rate $a$ weight each term by $e^{a\ell}$
times the supremum of its norm over allowed inputs.

Add the supremum of the row sums, the supremum of the column sums and the
supremum, over sites, of the sum of all terms whose support contains that
site. Denote this expansion norm by $\|\cdot\|_a$. Here $a$ is the locality
rate of §116.4. Distances and costs in the next calculation use fine lattice
units.

For products, concatenate at the contracted site and add costs. A site can
occur in the first factor, the second, or both. For the first case sum the
second factor along its row, and for the second sum the first along its
column. Counting the intersection twice gives an upper bound. Together with
the row and column bounds this proves

$$
\|AB\|_a\le\|A\|_a\|B\|_a .
$$

The ordinary operator norm is bounded by the geometric mean of the unweighted
row and column bounds, by Cauchy–Schwarz. Passing from the operator norm back
to the expansion norm needs an additional argument.

## One explicit contraction for the two-link kernel

For the Wilson kernel of [Step 2](regulator.md), put
$T=1-H_W^2/256$ as in the inverse argument. The gap gives
$\|T\|_{\rm op}\le511/512$. Fix $k=2^{18}$. **Group each entire block
entry of $T^k$ before taking absolute values.** Every contributing path has
length at most $4k$. Its starting point determines a stencil with at most
$(8k+1)^4$ fine sites. Use the common cost and positive rate

$$
\ell=(8k+1)^4+4k,\qquad a=1/\ell .
$$

For each row or column there are at most $(8k+1)^4$ possible other
endpoints. A given site permits at most $(8k+1)^4$ starting points, each
with at most $(8k+1)^4$ endpoints. The grouped block norm is bounded by the
operator norm, also on a small torus with winding paths. Hence

$$
\begin{aligned}
\|T^k\|_a
&\le e\big[2(8k+1)^4+(8k+1)^8\big]\,(511/512)^k\\
&< 3e\,2^{176}2^{-512}<2^{-332}.
\end{aligned}
$$

Indeed $8k+1<2^{22}$ and $(512/511)^{512}\ge1+512/511>2$.
All shorter powers have finite uniform bounds from the same stencils.
Writing the binomial index as $jk+r$ in the sign expansion gives

$$
\operatorname{sign}H_W=\frac{H_W}{16}
\sum_{\substack{0\le r<k\\\text{residues}}}
T^r
\sum_{\substack{j\ge0\\\text{binomial series}}}
\frac{\binom{2(jk+r)}{jk+r}}{4^{jk+r}}(T^k)^j .
$$

Take any fixed number $p$ of link derivatives in the left Lie coordinates
$U_e\mapsto e^{u_e}U_e$. The derivatives of each short block through order
$p$ are bounded uniformly in the period. They are finite sums of products
of at most $4k$ link factors and their derivatives on a compact group,
on a fixed stencil. With $C_p\ge1$ bounding their three sums, including
the prefactor $H_W/16$, the terms for fixed $j,r$ after differentiation
are bounded in total by

$$
(j+2)^p C_p^{p+2}
(2^{-332})^{\max(0,j-p)} .
$$

There are $j+2$ choices of a factor at each differentiation. At least
$\max(0,j-p)$ of the $j$ long blocks retain their contraction. The displayed
series in $j$ converges at the same positive rate for every fixed $p$.
Retaining the positions of differentiated links in the hit sums works on
the same stencils. Termwise differentiation is valid on a slightly larger
plaquette domain for the target, since $1/125<1/60$.

Thus the spectral projector $(1+\operatorname{sign}H_W)/2$ and the overlap
operator $(1+\gamma_5\operatorname{sign}H_W)/2$ have all three bounds.
In particular, when two configurations differ only on a set of links,
terms missing that set cancel. The absolute change in a block at $x,y$ is
bounded by twice its row bound times $e^{-ad}$ if every connected support
joining $x,y$ to a changed link has cost at least $d$. No interpolation
through inadmissible gauge fields is needed.

## General inverse in Lemma 116.4

Let $Q$ have the three bounds at a rate $a>0$. Suppose it is invertible
with singular values in $[m,M]$, $0<m\le M$, uniformly in the period.
On the cover assume bounded invertibility. Retain the source's
$c_0=M^2$, $T=1-Q^\dagger Q/c_0$ and $q=1-m^2/c_0<1$.
Take $C_0\ge\max(1,\|T\|_a)$. Discard terms of cost at least $D$ and
write $T_{<D}$ for the remainder. Then

$$
\|T-T_{<D}\|_0\le C_0e^{-aD},\qquad
\|T_{<D}\|_{\rm op}\le q+C_0e^{-aD}.
$$

Split the product expansion of $T^k$ according to the first discarded factor.
The part containing one or more discarded factors has zero-rate bound at most
$k C_0^k e^{-aD}$. Choose

$$
D=\left\lceil\frac{k(1+\log C_0)+\log(2C_0/(1-q))}{a}\right\rceil .
$$

The tail is at most $k e^{-k}(1-q)/(2C_0)$ and the short operator
norm is at most $(1+q)/2$. Each grouped entry of $T_{<D}^k$ has support
in the ball of radius $kD$ about its start. If there are at most
$C(1+r)^d$ possible indices in a ball of radius $r$, its three sums at
zero rate are bounded together by

$$
\big[2C(1+kD)^d+C^2(1+kD)^{2d}\big]
\left(\frac{1+q}{2}\right)^k .
$$

The sum of the two bounds tends to zero. Fix $k,D$ when their sum
$q_0$ is below one. At rate $a$ the grouped terms have a finite common
cost bound and the tail retains the product bound. Call the resulting
finite upper bound $M_a\ge1$. Hölder's inequality for the three sums
gives

$$
\|T^k\|_{\theta a}\le q_0^{1-\theta}M_a^\theta<1
\quad\text{for}\quad
0<\theta<\frac{-\log q_0}{\log M_a-\log q_0}.
$$

Consequently

$$
Q^{-1}=c_0^{-1}
\left(\sum_{\substack{0\le r<k\\\text{residues}}}T^r\right)
\left(\sum_{\substack{j\ge0\\\text{Neumann series}}}(T^k)^j\right)Q^\dagger .
$$

Multiplication on the right by $Q$ telescopes to the identity. The derivative
argument above applies with $\|T^k\|_{\theta a}$ as contraction factor,
provided the input derivative bounds hold at $a$. When a grouped calculation
fits in a common lifted box, it uses the same paths and signs on each torus.
Winding terms stay in the series. On a compact contour separated uniformly
from the spectrum of a Hermitian matrix, the singular values of the resolvent
denominator are the distances to the real eigenvalues. The same choices
therefore work along the contour, and contour integration preserves the three
bounds. For an isomorphism between two projected spaces extended by zero,
with domain projection $P_1$, the inverse on the range, extended by zero,
is $(Q^\dagger Q+1-P_1)^{-1}Q^\dagger$ by restriction to the two summands.

The rate depends on the gap and the input bounds. These estimates give no
uniform inverse for the massless gluino at a zero mode.
