# Four common compact tests from ordered Euclidean profiles

This is a paper proof of [`Products`](Products.lean). It applies to
the exact [`Continues` boundary condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean).
The proof uses the spectral representation and uniqueness in
[SECTORS §4.1, including Lemmas 5 and 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/SECTORS.md).
We give the extra factorization argument. Lemma 5 by itself
gives a single Schwartz function of **all** points. A linear
combination of general tensor products for each row would
leave a gap in the fourth-cumulant argument.

## 1. What has to be common

Fix [`Profiles`](Packet.lean). There are four smooth compact
Euclidean profiles $f_i$, $i=0,1,2,3$, and their reflected
conjugates
$$
  f_i^-(\tau,\mathbf x)=\overline{f_i(-\tau,\mathbf x)} .
$$
Each $f_i=g_i-T_{y_i}g_i$ with $g_i$ smooth compact,
$(T_y g)(x+y)=g(x)$, and $(y_i)_0=0$. The translates are
also compact. In each of the seven rows and seven doubled
rows the supports are strictly ordered in Euclidean time.
A doubled row uses the reflected profiles in reverse order
followed by the row. The time-coordinate convention here is
the one in `euclid`.

We construct **one** sequence of four compact real-time test
functions $h_{i,N}$ from these profiles alone. Their values can
be complex. For a negative slot use $\overline{h_{i,N}}$.
The functions will be translate differences. For every theory
with [`Fields`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Sectors.lean)
and forward spectrum and every choice of labels on a row,
the real-time word at these tests converges to the integral of
its continuation against the Euclidean profiles of the row.
Rows with a zero profile have zero integral. The construction
below takes $h_{i,N}=0$ for that index.

## 2. A separate multiplier on each field

Use $\widetilde h(k)=\int e^{i(k_0t-\mathbf k\cdot\mathbf x)}
h(t,\mathbf x)\,dt\,d\mathbf x$ and set
$$
   L_f(k)=\int e^{-k_0\tau-i\mathbf k\cdot\mathbf x}
                       f(\tau,\mathbf x)\,d\tau\,d\mathbf x .
$$
Choose a real even smooth compact cutoff $\chi$, one on the
unit ball. For a positive integer $N$ take the Schwartz function
$H_{i,N}$ with transform $\chi(k/N)L_{f_i}(k)$. These transforms
are smooth of compact support, even though $L_f$ alone can grow
exponentially. Two identities are crucial.
$$
 L_{f_i^-}(k)=\overline{L_{f_i}(-k)},\qquad
 L_{T_{y_i}g_i}(k)=e^{-i\mathbf k\cdot\mathbf y_i}L_{g_i}(k).
$$
Consequently conjugation of $H_{i,N}$ supplies the correct
negative slot. Also $H_{i,N}=G_{i,N}-T_{y_i}G_{i,N}$ for the
Schwartz function obtained using $g_i$. This is why the
centering difference is made in space.

## 3. Convergence after multiplying the factors

Consider a nonzero row of length $l$. Write $b_j$ for its profiles,
now indexed by $1\le j\le l$, including any reflections.
For the $l-1$ difference momenta put $p_0=p_l=0$ and
$k_j=p_{j-1}-p_j$. Then
$$
  \sum_j\langle k_j,x_j\rangle
     =\sum_{j=1}^{l-1}\langle p_j,x_{j+1}-x_j\rangle.
$$
For the selected labels, iteration of `field_bound` and the
Schwartz kernel theorem give a tempered distribution for
the word. Translation invariance removes the first position.
In the convention of SECTORS §4.1, the remaining distribution
$\widehat w$ has support in the product of the closed forward
cones. This follows by inserting a smeared translation between
successive fields and applying the spectrum condition to its
Fourier multiplier.

Let $\beta$ equal one in a neighborhood of the closed cone and
vanish outside its unit neighborhood, with all derivatives
bounded. Such a cutoff is obtained by convolving the indicator
of a slightly thickened cone with a compact smooth mollifier.
The value of the real-time word at the $H$'s is
$$
  \widehat w\left(
   \left[\prod_{j=1}^{l-1}\beta(p_j)\right]
   \prod_{j=1}^l \chi(k_j/N)L_{b_j}(k_j)\right).
  \tag{1}
$$
Indeed, integrating over the first position gives the product
of the individual transforms at the $k_j$. The linear map $p\mapsto k$
is injective, so at finite $N$ the product has compact support
in $p$. Inserting the $\beta$'s preserves the value including
for distributions of positive order.

Let $\Theta$ denote the argument of (1) without the $\chi$'s.
The common minimal time difference on this product of supports
is some $s_0>0$. The real exponential in the integral defining
the product of the $L$'s is
$$
  \exp\left(-\sum_{j=1}^{l-1}p_{j0}(\tau_{j+1}-\tau_j)\right).
$$
On the support of the $\beta$'s, $p_{j0}\ge c|p_j|-C$.
Thus the exponential is bounded by $C'\exp(-c s_0\sum |p_j|)$
with constants depending on the fixed supports. Momentum derivatives
insert bounded coordinates. The same exponential bound holds
with new constants for every derivative of $\Theta$.
In particular $\Theta$ is Schwartz. In every Schwartz seminorm
$\Theta\prod_j\chi(k_j/N)\to\Theta$. The difference and the
derivatives of cutoff terms are supported where some $|k_j|\ge N$,
hence some $|p_j|\ge N/2$, and the derivatives of the cutoffs
are uniformly bounded.

By continuity (1) tends to $\widehat w(\Theta)$. By the spectral
formula and uniqueness in SECTORS §4.1 this is the integral of
**any** `Continues` function against these $b_j$ at `euclid`.
In particular the continuation supplied by the programme works.
This step uses uniqueness with the one boundary direction in
the definition. It requires no extra growth assumption on the
given holomorphic function.

## 4. Compact support in real time

At fixed $N$, cut off each $G_{i,N}$ by a smooth compact cutoff
equal to one on a ball of radius $A$ in real spacetime. Form
the **difference after cutting off** and use its conjugate for
the negative slot. As $A\to\infty$ these tests converge in
Schwartz space to the $H$'s and their conjugates. The product
on each row converges in Schwartz space on that product of
spacetimes, by continuity of finite tensor products. Choose
$A=A_N$ large enough to make the error less than $1/N$ in
the first $N$ seminorms of a defining countable family for
each of the fourteen product spaces. Keep zero profiles zero.
This choice depends only on the profiles and cutoffs. It works
even when individual seminorms of $H_{i,N}$ grow very rapidly
with $N$.

Every fixed word distribution therefore reads a difference
tending to zero. This proves the claim for every theory and
all labels with a single sequence $h_{i,N}$. Neither a rate
uniform in the theories nor an exchange with an integral over
vacua is needed.

[`Packet.both`](Fetch.lean) identifies the negative half with
the list of adjoints. [`product_access` and `tie_access`](Products.lean)
turn the approximation into membership in a closed set of
simultaneously attainable values. Everything after this paper
input uses compact tests in the averaging clause of `Decomposes`.
