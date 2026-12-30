# The exact price of the all-link quantifier

This is a written finite theorem complementary to the
[Lean two-test witness](rows.md). It gives a criterion at
**each fixed row count**. It also allows gauge-covariant
adaptive rows. It makes no locality or support assertion.

Let $N_*=12 n^4$ be the complex dimension. On the admitted
part write $\sigma_1\le\cdots\le\sigma_{N_*}$ for the singular
values of the actual ordered $A_m$. Count each skew pair twice.
As in [Pressure](pressure.md) the physical spacing is $a>0$
and the original even-side denominator $Z_0$ is positive.
Let $S_k(a)$ be the supremum of the absolute normalized
expectation over continuous arrays of $k$ physical tests
of length at most one. For even $0\le k\le N_*$,

$$
 \boxed{\displaystyle
 S_k(a)=\frac{1}{Z_0}\int
    g_\beta\, a^{k/2}\prod_{i>k}\sqrt{\sigma_i}\,dU .}              \tag{1}
$$

The same supremum holds when the arrays must transform as
rows under every site gauge transformation. Odd and overfull
words vanish. The integrand in (1) is undivided on a
singular background. In particular one cannot replace it
by an expectation of an inverse product under $\pi_0$
without checking the omitted zero strata.

## 1. The pointwise maximum

Use the physical smeared rows $F_i=a^2\sqrt a\,f_i$, with
counting length at most $\sqrt a$. By
[cut_word](../mass_gap_u04_actual_ward_gram_20261230/WardGramSoft.lean),
at every positive clipping level $u$,

$$
     |W(A_m,F)|\le (a/u)^{k/2}
                              \prod_i\max(u,\sigma_i)^{1/2}.
$$

Choose $u$ between $\sigma_k$ and $\sigma_{k+1}$, inclusive,
with zero and infinity as the external endpoints.
If $\sigma_{k+1}=0$ let $u\downarrow0$, giving zero because
more than $k$ modes vanish. Otherwise one can choose a
strictly positive $u$ on that interval. This proves the
upper bound, including ties.

For equality, write $U_0^T A_m U_0$ in unitary skew blocks
$\left(\begin{smallmatrix}0&\lambda\\-\lambda&0\end{smallmatrix}\right)$,
ordered with the zero blocks first and then by increasing
$\lambda$. To see existence take a unit right singular
vector $v$ of positive height $\lambda$ and
$w=-\overline{A_m v}/\lambda$. These are orthonormal by
skewness and $A_m w=\lambda\bar v$ follows from
$A_m^\dagger=-\overline{A_m}$. Thus the pair splits off
under congruence, with zero cross entries against its
orthogonal complement. Iterate and pair the remaining null
vectors arbitrarily. In this frame take the first $k$
coordinate rows times $\sqrt a$, that is
$F=\sqrt a\,[I_k\ 0] U_0^\dagger$ before congruence.
By the alternating definition the basis change multiplies
the ordered top coefficient by $\det U_0$ of modulus one.
In the new basis the unused pairs give exactly the product
in (1). For $k>0$ a phase on the first test makes the
coefficient nonnegative real. For $k=0$ the vacuum is
already nonnegative. This argument also treats full
saturation of all zero pairs.

## 2. One sequence of continuous arrays

An optimizer chosen separately at every link configuration
need not be continuous. Here is the approximation argument.
Use the compact product $Y$ of the $k$ closed counting balls
of radius $\sqrt a$, with a fixed countable dense sequence
$y_i$. The function
$H(U,y)=g_\beta(U)W(A_m(U),y)$ is continuous jointly.
Use the continuous extension for the matrix everywhere,
since it agrees on the admitted part and the prefactor
vanishes off that part. Thus
$G(U)=\max_{y\in Y}\operatorname{Re}H(U,y)$ is continuous
by compactness and equals the integrand of (1).
For arbitrary $\epsilon>0$ take merits
$e_i=\operatorname{Re}H(U,y_i)-G(U)+\epsilon$.
At every $U$ at least one merit is strictly positive.
Run the finite reverse blending of [Rows §2](rows.md) on
these **whole arrays**, using the same scalar coefficient
for all slots of one array. The result is continuous,
bounded in $Y$ by convexity, and stabilizes pointwise to
the first candidate with positive merit. Its word converges
to a value of real part greater than $G-\epsilon$.
No linearity of the word under blending is asserted.
Use dominated convergence with the compact maximum of
$|H|$. The real part of the integral approaches at least
$\int G-\epsilon$ since product Haar has mass one.
Letting $\epsilon$ decrease proves (1). If the length
condition is imposed only on the live support, the same
upper bound holds, and our lower construction satisfies
it everywhere.

## 3. Gauge-covariant arrays

The following refinement is specific to the actual
unquotiented product of $SU(2)$ links. Let $Q_h$ denote
the real orthogonal spin-site-color matrix of a gauge
transformation $h$ in slot order. The adjoint blocks
have determinant one, so $\det Q_h=1$. From the hopping
definition and polar functional calculus on the admitted
set, $A_m(hU)=Q_h A_m(U)Q_h^T$, since charge commutes
with color. The collar and Wilson density are invariant.
Consequently
$H(hU,y Q_h^T)=H(U,y)$ on all links by the alternating
basis change. This also proves invariance of $G$.

Fix a root and the two based cycles winding once along
coordinate axes one and two. They have disjoint link
sets. Their products under product Haar are independent
Haar matrices, by invariance and independence of the
links. Write each as a unit quaternion and take its
three imaginary components $v_1,v_2$ in the original
adjoint basis. Root conjugation rotates these vectors by
the adjoint. The event $b_*=\|v_1\times v_2\|=0$ is Haar
null. Indeed either the first product is central, or after
fixing it the second lies on the circle in its commuting
subgroup. Both have zero three-dimensional Haar volume.
Thus the open set $b_*>0$ has full Haar measure, also
for all integrals with the continuous weights here.

On this open set take the oriented orthonormal frame
obtained from $v_1,v_2$ by Gram–Schmidt and the cross
product. Transport it along a fixed spanning tree from
the root to each site using the actual adjoint transports,
with inverse on reversed steps. The frame at each site
transforms by the local left rotation since the right
root rotation cancels. Repeat over spin and conjugate by
the slot permutation to get a continuous orthogonal frame
$R(U)$ with $R(hU)=Q_h R(U)$. No spin sign is applied to
this color frame.

Replace $y_i$ in §2 by $y_i R(U)^T$. This is still dense
in $Y$ at each such $U$, each merit is invariant, and
the blended arrays transform as rows. At depth $j$ multiply
the output by $\min(1,j b_*)$ and set it to zero at
$b_*=0$. The uniform row bound proves continuity there.
On the open set the cutoff is eventually one, so the same
dominated convergence argument proves (1) with covariance.
Everything is in the original integration variables.
No gauge fixing of the law or determinant of a coordinate
change enters. This construction can read distant loops
and the entire operator, even for a single pair.

## 4. Degrees and thresholds

On the event of [Pressure (1)](pressure.md), if
$2j\le 2k$ and $\sigma_{2k}\le u$ with $u>0$, (1) gives
$S_{2j}(a)\ge c(a/u)^j$ by pointwise comparison on that
event, including a zero right side before normalization on
singular links. In particular use
$u=\sqrt{m^2+b^2}$ with $b=q x^\gamma$ and $0<\gamma<1$.
At any fixed positive even degree the optimum diverges
on [the selected sequence](growth.md). More generally,
for each $\sigma<4\gamma$ with $\sigma\ge0$ the rank
event works simultaneously up to $2j\le x^\sigma$.
The arrays realizing near equality may depend on $j$.

There is also a converse interpretation of the **hard**
clip. Let $Z^{\rm hard}_t=\int g_\beta
\prod_i\max(t,\sigma_i)^{1/2}\,dU$. Since the sorted
singular values occur in pairs, the integrand is the
largest over $0\le j\le N_*/2$ of
$g_\beta t^j\prod_{i>2j}\sqrt{\sigma_i}$.
For $0<c<1$ this implies

$$
 \max_j S_{2j}(a)\le Z^{\rm hard}_a/Z_0,\qquad
 Z^{\rm hard}_{c a}/Z_0
     \le\sum_j c^j S_{2j}(a)
     \le (1-c)^{-1}\max_j S_{2j}(a).
$$

It is important that the last maximum allows **all**
degrees. At a fixed degree cap the sharp criterion is
the list (1) through that cap. The smooth determinant
of the profile majorizes the hard clip, and no reverse
estimate for that smooth determinant is being assumed.
A local source problem has further restrictions on $F$,
for which these global suprema may be much too large.
