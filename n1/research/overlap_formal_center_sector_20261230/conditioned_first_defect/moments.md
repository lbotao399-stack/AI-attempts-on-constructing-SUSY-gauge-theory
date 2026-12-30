# The controlled part of the first two coefficients

Use (R1)–(R7) of [response](response.md) with either fixed
law at the single physical height. Let $u=N^{-1/20}$ and
$p=3$ for $h=0$, $p=1$ for $h=1$.

Call a link **active** if its rank $p$ response is at least $u$
and $\kappa_{\{e\},1}\ge\beta^{-99}$.
For the second moment use any measurable subset of these links such that
every pair retained satisfies $\kappa_{\{e,f\},2}\ge\beta^{-99}$.
One may, for example, drop both ends of all failed pairs.
On the full index events all links with the indicated response
and affected faces in a compact inner collar qualify together.
For a fixed residual, checking a $c/\beta$ neighborhood within
the restriction for every pair suffices. For the usual PI masks
of common size $o(\beta)$ one simple sufficient setting is uniform
corrected chords $O(\beta^{-1/2})$ everywhere, since then even
after the two variations the affected regional energy on *any*
such mask is $o(1)$, precluding the different-index completions
of PI/repair by PI/geometry (G2). This last setting addresses
only geometric eligibility, without asserting a response or
typical probability there.

Let $H$ count retained links. Put $b=p+2$ and
$A_*=V(t/u)^b$. We prove
$$
 E H\le L^{O(1)} A_*,\qquad
 E H^2\le L^{O(1)}(u^{-2}A_*+A_*^2).                             \tag{M1}
$$
The first inequality requires only the single-link test. At fixed
physical side $A_*=N^{-3/4+o(1)}$ for even parity and
$N^{-7/20+o(1)}$ for odd. The second bound thus vanishes even
with polynomial factors in $L=1+\log N$.
No count bound is imposed on nonresponding spectator lines.

## Proof for pairs

The first inequality follows from (R2) and $4V$ possible links.
At any field and for any fixed unit vectors $a,b'$ in the
input and output respectively,
$$
 \sum_f\sup_{|v|=1}
 \left(\|B_f(v)a\|^2+\|B_f(v)^\dagger b'\|^2\right)\le C.          \tag{M2}
$$
Indeed the derivative of $F$ is $K_f L_f K_f$ on the restricted
domain with $\|L_f\|\le C$ by the contour estimate of
Q/local (L4) applied to the Wilson projection itself.
Here $K_f$ multiplies by $e^{-\kappa d(\cdot,f)}$, at fixed
small $\kappa>0$, with $\sum_f K_f^2\le C$. Chirality commutes
with these weights. The outer projections in (R1) have norm
one and are common to every link. This also proves
$\|B_f(v)\|\le C|v|$.

For retained $e$ choose a witnessing plane and $p$ real tests
$\ell_i(B)=\Re\langle b_i,B a_i\rangle$ on unit vectors, satisfying
$$
        \max_i|\ell_i(B_e(v))|\ge u|v|/p
$$
on that plane. Maximize the absolute determinant of these tests
on the plane. It is positive by the response hypothesis and
real tests norm the operator. Every other test on the plane is
a combination with coefficients of modulus at most one by
replacing columns. Also fix one unit direction $v_e$ with
a quaternion singular pair $a,b'$ of $B_e(v_e)$ at
$s\ge u$. Use the pair together with their Kramers partners.

Declare $f$ exceptional from $e$ if any of the following exceeds
$\eta u$ in any unit direction of $f$,
$$
 |\ell_i(B_f)|,\quad \|B_f a\|,\quad\|B_f^\dagger b'\|.
$$
Take $\eta>0$ a sufficiently small fixed constant. The same
bounds apply on the quaternion lines by symmetry. By (M2)
there are at most $C u^{-2}$ such $f$ per $e$.
One may use arbitrary witnesses here, since only a pointwise
upper bound by a measurable pair count below is needed.

For any pair exceptional in neither direction, on the direct
sum of the two planes the largest of the two test bounds gives
$$
 \|B_e(v)+B_f(w)\|\ge (1/p-\eta)u\max(|v|,|w|).
$$
There is also a direction with two quaternion singular values
$\ge c u$. In fact compress orthogonally off $a,b'$ in the
domain and range. In a unit direction of $f$ giving norm
$\ge u$, this compression of $B_f$ retains norm
$\ge(1-2\eta)u$. Choose a second pair of unit vectors witnessing
that norm in the compression. In these two quaternion input
and output lines the first operator $B_e(v_e)$ is diagonal,
with first entry $s$. Choose the sign of the $f$ direction
so the second diagonal entry of the sum has norm
$\ge(1-2\eta)u$, by the parallelogram law. The first has norm
at least $(1-\eta)u$ and the off-diagonal errors have norm
at most $2\eta u$ together. Normalize the direction by $\sqrt2$
and apply min–max. Thus (R2) applies with $p'=2p,l=2,u'=cu$.
Consequently
$$
 H^2\le (1+C u^{-2})H+
 \sum_{e\ne f}
  \mathbf1_{E_{\{e,f\}}(2p,2,cu)}
  \mathbf1_{\kappa_{\{e,f\},2}\ge\beta^{-99}} .
$$
Take expectations to obtain (M1). This accounts for arbitrarily
strong responses to the same soft mode on several links.

## Spatial decomposition and the remaining covariance

At each positive link take the site at its tail with weight $1/4$.
For $j=1,2$ let $Y_{j,e}$ be one quarter of the local quaternion
trace (half the complex trace) of
$\min(xI,(I-F^\dagger F/t^2)_+)^j$ at that site. This is the
color-summed singleton of CE/spatial for $j=1$. The sum over all
links is $U_j=\sum_i d_i(x)^j$. Each increasing function vanishes
at zero and has AC norm at most $3/4$. Define $Z_j$ to be the
sum over retained links and $Y_j=U_j-Z_j$. All selections are
fixed throughout the $x$ sweep. More generally one may assign
to a retained link a ball of radius $L^{O(1)}$ about it and use
the union of these tail sites with full weight once per site.
Or assign spectral lines instead of sites with at most
$L^{O(1)}$ lines per retained link, counting each at most once.
These variants still have
$\|Z_j\|\le L^{O(1)}H$ and $Y_j,Z_j$ increasing. For example
one may cover all lines in any fixed measurable orthonormal
quaternion eigenbasis having at least $L^{-c}$ squared mass in
one of these balls by the projection trace bound. No localization
is assumed for the remaining lines. If desired, average the
estimates over auxiliary frames or gauge transforms.

Since $g_{T,1}=-E_T U_1$,
$$
 \left\|g_{\mathcal A,1}-g_{\mathcal I,1}
             -(E_{\mathcal I}Y_1-E_{\mathcal A}Y_1)\right\|
        \le L^{O(1)} A_* .                                         \tag{M3}
$$
This uses **only the one-link test** in each law. Thus the
first comparison is equivalent up to vanishing error to the
one on the remaining spatial or spectral trace. For the second
coefficient with the pair test, use
$$
 2g_{T,2}
   =\operatorname{Var}_T Y_1-E_T Y_2
       +2\operatorname{Cov}_T(Y_1,Z_1)+O_{\rm AC}(L^{O(1)}
         (u^{-2} A_*+A_*^2)).                                     \tag{M4}
$$
Indeed $\operatorname{Var}Z_1$ costs at most twice the expected
squared norm by submultiplicativity. The exclusion term costs
$E\|Z_2\|$. In particular the retained-only variance and exclusion
terms are negligible. Put
$B_T=(E_T\|Y_1-E_TY_1\|^2)^{1/2}$. The mixed term has norm at most
$$
          B_T L^{O(1)}(u^{-1}\sqrt{A_*}+A_*)                        \tag{M5}
$$
by Cauchy applied after centering $Y_1$. It is $o(1)$ for
$B_T=O(N^\alpha)$ with $\alpha<13/40$ in even parity or
$\alpha<1/8$ in odd. This fluctuation bound is **additional**.
An unbounded value in a single event need not obstruct matching
of the two covariances. Neither matching of the remaining trace
nor its variance is inferred from rare responsive links.

## A stronger estimate of the mixed term

There is an improvement on (M5) using the **conditional** one-link
estimate. Resolve the retained part $Z_1=\sum_e Z_{1,e}$ into
terms supported on retention of $e$, each with AC norm bounded
by $L^{O(1)}$. For unions or assigned lines break ties by the
first eligible link. For $\mathcal E_e$ the exterior of $e$ put
$$
     P=\sum_e E_T[Z_{1,e}\mid\mathcal E_e] .
$$
The exterior sigma fields differ with $e$. The conditional
version of (R2) gives the almost sure estimate
$\|P\|\le L^{O(1)} A_*$. No coverage of the whole exterior by
one small history is required.

Any two admitted completions in $T$ on that link satisfy
$\|U_1(X)-U_1(Y)\|\le C L$. Indeed truncate the difference of
overlaps at order $C L$ in PI/determinant (D3). The truncated
rank is $O(L)$ and the operator error at most $t/V$ for a
sufficiently large fixed constant. Apply (W2), interlacing and
the $2/t$ Lipschitz bound for the cut endpoint of each slot.
Thus $\|U_1-E_T[U_1\mid\mathcal E_e]\|\le C L$ almost surely.
By conditioning each summand separately,
$$
 \begin{aligned}
 \operatorname{Cov}_T(Y_1,Z_1)+\operatorname{Var}_T Z_1
   &=\operatorname{Cov}_T(U_1,Z_1)\\
   &=\operatorname{Cov}_T(U_1,P)
       +\sum_e E_T[(U_1-E_T[U_1\mid\mathcal E_e])Z_{1,e}] \\
   &=\operatorname{Cov}_T(U_1,P)+O_{\rm AC}(L^{O(1)}A_*).
 \end{aligned}
$$
With the pair test and $B'_T=E_T\|Y_1-E_T Y_1\|$ this yields
$$
 \|\operatorname{Cov}_T(Y_1,Z_1)\|
      \le L^{O(1)}\big(A_* B'_T+u^{-2}A_*+A_*^2\big).           \tag{M6}
$$
Here $E_T\|U_1-E_T U_1\|\le B'_T+L^{O(1)}A_*$ by (M1).
Even an $L^1$ bound $B'_T=O(N^\alpha)$ with $\alpha<3/4$ in
even parity or $\alpha<7/20$ in odd suffices. What remains
is a covariance with a uniformly small sum of exterior conditional
profiles. Neither this fluctuation bound nor decorrelation from
those profiles is assumed as a consequence of (R2).
