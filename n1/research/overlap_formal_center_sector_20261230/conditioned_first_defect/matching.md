# Removing the low-order covariance by matched observations

Keep the exact top laws $P_T$ and raw conditional gauge ranks
of [raw](raw.md), using the second-moment input of [probes](probes.md).
The following cancellation uses **ordinary equality** of individual
rank bins between the two samples. All history lengths used grow.
Use the same per-label binning and rank function at every length.
No clipping or index event depends on the observed bins. We bound
the cost of canceling the low-support correlation in (U3), even
though it is not separately bounded at order one.

## 1. Statement

Fix $a>0,b\ge0$ with $a+b<1/2$ and $q$ a power of two in
$[2,C\beta^b]$. Set $m_*=\lceil\beta^a\rceil$.
For any desired precision $N^{-D_0}$ with $D_0>0$ use
$$
 K=\left\lceil\frac{8(D_0+40)}{1/2-a-b}
                     \frac{\log N}{\log\beta}\right\rceil,
 \quad n=2K,\quad m_j=m_*(1+j^2),\quad
 \lambda_j=\prod_{0\le i\le n,\ i\ne j}\frac{m_i}{m_i-m_j}.
                                                                    \tag{T1}
$$
For example $a=1/4$, $b=1/8$ permit both increasing resolution
and increasing numbers of links. The largest design has
$O(\beta^{a+2}/(\log\beta)^2)$ links among $V/8$.

For a uniform ordered sample $S$ of $m$ different labels, use
$H_S$ for its vector of individual readings. On **independent**
fields $X\sim P_{\mathcal I},Y\sim P_{\mathcal A}$ take the finite
measure $\Omega_m$ on $(S,X,Y)$ obtained by multiplication by
$$
                   q^m\mathbf1_{H_S(X)=H_S(Y)}.
$$
Write $P(m)=\Omega_m[1]$. Thus within each design and common
reading the two laws are the actual conditional ones. The
weight on a reading is $p_{\mathcal I}p_{\mathcal A}$ times
the uniform measure of [raw](raw.md). Unmatched readings
have weight zero here. They were included in the calculations
leading to the normalization below.

Put $U(X)=\sum_i d_i(x)$ and $V_2(X)=\sum_i d_i(x)^2$. The two
matched integrands are
$$
 \begin{aligned}
 f_1&=U(X)-U(Y),\\
 f_2&=\tfrac14[(U(Y)-U(Y'))^2-(U(X)-U(X'))^2]
          -\tfrac12[V_2(Y)-V_2(X)] .
 \end{aligned}
$$
Primes denote an **independent** second triple including its own
design and common reading, at the same length. Use $\Omega_m$
for the first calculation, $\Omega_m^{\otimes2}$ for the second.
Then for $s=1,2$ in AC norm,
$$
 \boxed{\quad
 g_{\mathcal A,s}-g_{\mathcal I,s}=
 \frac{\sum_{j=0}^n\lambda_j\Omega_{m_j}^{\otimes s}[f_s]}
      {\sum_{j=0}^n\lambda_j P(m_j)^s}
       +O(N^{-D_0}).\quad}                                         \tag{T2}
$$
The signs follow from CE/defects (C6). In particular this tests
the entire second variance correction, including the variation
of the conditional means. With the displayed normalization,
$$
 \sum_{j=0}^n\lambda_j P(m_j)^s=1+O(N^{-D_0-10}),\qquad
 \sum_{j=0}^n|\lambda_j| P(m_j)^s\le C.                             \tag{T3}
$$
In (T2) the two global normalizers can be omitted completely by
using the restricted unnormalized top measures in numerator and
denominator. They cancel as a common factor. The sign-changing
combination is applied only to measured quantities, with no change
of the gauge action.

A sufficient input for each matching is now
$$
 \|\Omega_{m_j}^{\otimes s}[f_s]\|
        \le C (1+j)^\theta P(m_j)^s\quad(0\le j\le n),\qquad
                      0\le\theta<1.                               \tag{T4}
$$
This allows deterioration on longer histories. For $P(m_j)=0$
the test is automatic. The estimate concerns averages, without
any uniform requirement over exteriors. It remains unproved.
One may instead retain just the signed numerator of (T2),
an equivalent boundedness test with the explicit error there.

## 2. Proof

Use $D_0+30$ for $L$ in (U1), exponents $a+2,b$ and empty $Z$.
For each pair of fixed, design-independent scalar functions
$|A(X)|,|B(Y)|\le1$, let
$F(m)=\Omega_m[A(X)B(Y)]$. By the Walsh identity on raw ranks,
$$
 F(m)=\sum_{s=0}^m\binom ms c_s(A,B).
$$
Here $c_s$ is the sum over all $s$-tuples of **nonzero**
characters of the product of the two expectations with those
characters inserted, averaged over an ordered uniform design
of length $s$. Indeed the marginal of the original ordered
sample on any $s$ specified positions is exactly such a
sample. In particular the coefficients have no $m$ dependence.
By (U1) in root mean square, applied separately with the two
tilted densities times the tests, the tail starting at $K$
is at most $C N^{-2D_0-78}$ by Cauchy over designs and
characters. The argument for (U1) works at equality with
the ceiling prescription of (T1). Thus a single polynomial
of degree $<K$ recovers each $F(m)$ to this precision at
all nodes and is exact at zero.

For AC-valued $A$ among $1,U,V_2,U^2$ and $B=1$, or conversely,
apply this to the initial values and to the derivatives divided
by $C V^2$ as in the proof of (H3) of probes. Integrate in $x$
to obtain AC error $O(V^2 N^{-2D_0-78})$. With both tests one,
(U2) and Cauchy at each support size give
$$
 P(m)\le (1+Cq s_*)^m\le\exp(Cm q s_*),\qquad
 s_*=(1+\log\beta)^{33}\beta^{-3/2}.                              \tag{T5}
$$
Thus each AC quantity here is at most $C V^2 \exp(Cm q s_*)$ in
norm, also for lengths exceeding the range of (U3). For $m\le m_n$
this is $N^{8+o(1)}$ since $a+b<1/2$.
The second reading and its mass are finite linear combinations
of products of two such averages by independence. The AC product
inequality and the preceding error give polynomial approximation
of degree $<2K$ with error $O(N^{-D_0-20})$ for both readings
and masses. The approximations are again exact at zero, where
the readings equal the left sides of (T2) by the independent-copy
variance identity and the masses are one.

The interpolation weights at zero in (T1) obey
$$
 |\lambda_0|\le e^2,\qquad
 |\lambda_j|\le\frac{2e^2}{j^2}
       \frac{(n!)^2}{(n-j)!(n+j)!}
 \le \frac{2e^2}{j^2}e^{-j^2/(2n)}\quad(1\le j\le n).
$$
Separate the factor $i=0$, use $\prod_{i\ge1}(1+i^{-2})\le e^2$
and factor each $i^2-j^2$. The factorial ratio is
$\prod_{i=1}^j(1-j/(n+i))$. Thus the absolute weights sum to
$O(1)$. They even absorb (T5) twice since $n m_* q s_*=o(1)$.
Lagrange interpolation and the approximation errors prove (T3)
and (T2), including the error after division since the true
readings have norm $O(V^2)$. The bound with the extra factor
$(1+j)^\theta$ still sums, proving the implication of (T4).

The same proof works with the remaining spatial score $Y_1$
of (M3) replacing $U$ for $s=1$, provided this score is chosen
independently of the rank design. Its derivative is still
bounded by $3V$. In that form add the explicit vanishing error
of (M3) when returning to the original coefficient. This
isolates the remaining comparison on growing raw observations
without an additional low-order covariance assumption.

## 3. A stronger statement for tests of joint fields

After integrating the random designs, even an arbitrary function
of both fields can be tested in (T2), provided the test is fixed
independently of the design. To see this use the same individual
rank map and resolution $q$ at every node. Write $d=V/8$.
Take expectations in the independent actual product law and put
$$
 z_i=q\mathbf1_{H_i(X)=H_i(Y)}-1,\quad
 Z_\ell=\binom d\ell^{-1}\sum_{|J|=\ell}\prod_{i\in J} z_i,\qquad
 Z_0=1 .
$$
Here $H_i$ is the reading on a single label. The density of the
pair after averaging over designs is exactly
$W_m=\sum_{\ell=0}^m\binom m\ell Z_\ell$. For $s=1,2$,
$$
 \left\|\sum_{j=0}^n\lambda_j W_{m_j}^{\otimes s}-1\right\|_{L^2}
       \le C N^{-D_0-20}.                                         \tag{T6}
$$
The norm uses the independent pair law or its independent square.
In particular, signed interpolation does not require a product
decomposition of an observable of the two spectra. For any
joint AC test bounded in AC norm by $C V^2$ the error in reading
its mean is $O(N^{-D_0})$ by Cauchy.

Indeed for $\ell\le2m_n$, (U2) at length $\ell$ and full support,
with Cauchy between the laws, gives
$|E Z_\ell|\le\alpha^\ell$, $\alpha=C q s_*$. Expand each $z_i$
as the sum of its nonzero matched Walsh characters to see this
directly. For two independent uniform $\ell$-subsets condition
on their overlap size $j$. Since $z_i^2=(q-2)z_i+(q-1)$,
permutation symmetry of the subset sampling bounds the absolute
average of this term in $E Z_\ell^2$ by
$\alpha^{2\ell-2j}[(q-2)\alpha+q-1]^j$. No permutation symmetry of
the actual fields is used. By the union bound on $j$ specified
members of the first set the chance of that overlap is at most
$(2\ell^2/d)^j$. Thus for $\ell\le m_n$
$$
 E Z_\ell^2\le\alpha^{2\ell}
 \sum_{j=0}^\ell (4\ell^2 q/(d\alpha^2))^j\le2\alpha^{2\ell},
$$
since $m_n$ and $q/\alpha^2$ are polylogarithmic.
Consequently the $L^2$ norm of $W_m$ is $O(e^{m_n\alpha})=N^{o(1)}$
and its tail from $K$ costs $O((C m_n\alpha/K)^K)$
by the binomial bound. Eventually $C m_n\alpha/K\le
\beta^{-(1/2-a-b)/2}$. Interpolate the truncated density and its
independent tensor square as above to get (T6).
This controls the **design average**. Keeping a particular
design inside the test would invalidate the permutation argument.
