# A field-dependent interval, with no cost for searching over scales

Throughout use [local](local.md) (L1)–(L6). Here $s=\sigma_r$,
$r=h+2$. Work where $H_r>0$, $|\nu|=2h$ and $s<1/2$.
The mark $e$ includes one Lie axis. We first prove (L3), then
give an adaptive estimate with an arbitrary finite order of
opening. This uses the actual $B$-corrected gauge density $g_B$
relative to product probability Haar $dU$. Write $\Phi_{e,t}U$
for the right translation of this link. The statement does
not model the link as independent under the weighted law.

## 1. Variable interval inequality

For each mark take a nonnegative measurable function $b'_e$
of the **endpoint** links with $\sum_e b'_e\le C_b$ everywhere.
It will measure where a singular subspace is seen. Put
$$
 f_e=(b'_e c_h g_B)^{1/2},\qquad
 {\cal M}_e f_e(U)=\sup_{T>0,\ \epsilon=\pm1}
          \frac{1}{T}\int_0^T f_e(\Phi_{e,\epsilon t}U)\,dt .
$$
Extend by zero wherever the density vanishes. The following is
uniform in the dimension of the link space:
$$
           \int\sum_e({\cal M}_e f_e)^2\,dU\le 8 C_b z_h.              \tag{A1}
$$

Here is a proof linked to [Maximal.lean](Maximal.lean).
For a finite string of nonnegative numbers $x_i$ let $m_i$ be
the maximum of all forward initial averages starting at position
$i$ and ending inside the string. For integral $x_i$ replace
$m_i$ by its floor. At an integer level $l>0$ form the backward
sum $S_i=(x_i+S_{i+1}-l)_+$ with zero terminal value. A threshold
is hit iff $x_i+S_{i+1}\ge l$, by maximizing a prefix sum after
subtracting $l$ per term. Thus
$$
 l\mathbf1_{m_i\ge l}+S_i\le x_i\mathbf1_{m_i\ge l}+S_{i+1}.
$$
Summing positions and levels gives
$\sum m_i(m_i+1)\le2\sum x_i m_i$, so
$\sum m_i^2\le4\sum x_i^2$. The finite proof uses the exact
threshold certificate `QuartetMax.Correct`, the backward equivalence
`crossing` and the squared estimate `maximal`. Scaling by a
common unit and letting it tend to zero gives the real inequality
by continuity of finitely many averages and the rounding error.
The certificate is constructed by taking the floors of those maxima.

For one sign, sample a Haar orbit with time step $q>0$.
Bound the maximum over lengths $1,\ldots,J$ at each of the
first $m$ points by the finite-string estimate on $m+J$
points. Integrate over the starting field. Translation invariance
**of Haar** gives the factor $4(m+J)/m$, tending to four.
For continuous $f$, let $q$ tend to zero so any finite set
of positive rational lengths is approximated by these Riemann sums.
Then pass to $L^2$ functions for that finite set by density since
each average is a contraction and a finite maximum is continuous
in $L^2$. Monotone convergence and local integrability along
almost every orbit give the full supremum, including the choice
of interval after seeing the field. The two signs cost a sum of
two squares. Sum over marks using the endpoint bound to obtain
(A1). The real and measure-theoretic steps here are on paper.

## 2. Genuine opening coefficients and a favorable sign

The compact collar convention of local.md suffices. One can
also use *every* link at a positive field with a variable radius.
Choose a measurable $0<r_e\le1$ so along $|t|\le r_e$ the
affected corrected plaquettes remain positive and
$$
 \sup_{|t|\le r_e}\big|(\log g_B(\Phi_{e,t}U))''\big|
       \le r_e^{-2}.
$$
Use the first acceptable decreasing dyadic radius.
On the original compact inner collar $1/r_e\le C(1+\sqrt\beta)$:
there are six affected plaquettes with uniformly bounded log bump
derivatives and Wilson log derivatives $O(\beta)$. Everywhere else
this radius test uses only those same plaquettes and their positive
weights. Use $R=R_e+1/r_e$ for this extension. On the original
inner collar $R\asymp R_e$, so (L3) uses $R_e$ as printed there.
For $0\le t\le r_e$ choose the sign of the first derivative of
$\log g_B$ at zero, either sign if zero. On that half-interval
the true density is at least $e^{-1/2}g_B(U)$. No inverse
weight at the collar boundary is taken.

Let $Y(t)$ denote the one quaternionic Schur column $Y_t$ of
local.md, with the **original** hard and soft spaces held fixed
in the parallel frame. For each fixed $p\ge1$ put $Y_j=Y^{(j)}(0)/j!$.
Writing $a_*=a_e$, $b_*=b_e$,
$$
 \|Y_j\|\le C_p a_*b_* R^{j-1}\quad (1\le j\le p),\qquad
 \left\|Y(t)-\sum_{j=0}^p t^j Y_j\right\|
       \le C_p a_*b_* R^p |t|^{p+1},\quad |t|R\le c.                 \tag{A2}
$$
Each fixed positive derivative of the transported matrix again has
two $K_e$ factors by the resolvent and ODE proof of (L4).
In the product $B_t G_t^{-1} C_t$ every derivative on the inverse
inserts a differentiated hard matrix between two inverses.
The $K_e$ factors adjacent to the inverses pay $C R$ per
inverse by (L5). Each undifferentiated off-diagonal factor
carries $|t|$ and cancels one such cost. The two ends supply
$b_*,a_*$ respectively. This gives the derivative bound also
at intermediate real points and Taylor gives (A2). Nothing
requires a lower bound on the next singular value.

Define an available amplitude
$$
 q_e=c_p\max_{1\le j\le p}
       \frac{\|Y_j\|^{(p+1)/(p+1-j)}}
            {(a_*b_* R^p)^{j/(p+1-j)}}.                             \tag{A3}
$$
Use zero if no tested derivative is nonzero or the link is not
allowed. The constant $c_p>0$ is sufficiently small. In particular
at $p=1$ this is $c_1d_e^2/(a_*b_*R)$. At $p=2$ it includes
$c_2\|Y_2\|^3/(a_*b_*R^2)^2$ even if $Y_1=0$.
For any $u\le q_e$ with $0<u$ and $s\le u$ choose
$$
       T=\min_{1\le j\le p,\ Y_j\ne0}(u/\|Y_j\|)^{1/j}.
$$
For the maximizing index in (A3) one has
$a_*b_* R^p T^{p+1}\le\epsilon_p u$ by making $c_p$ small.
The minimizing index in $T$ and (A2) imply
$u\le C_p a_* b_* T$ once $TR\le1$. To see this condition
without circularity, use (A2) on the maximizing index in
(A3). It gives
$R(u/\|Y_j\|)^{1/j}\le c_p^{1/j} C_p^{1/(p+1-j)}$.
Hence $TR$ can be made arbitrarily small. In particular
$Ru\le C_p TR\,a_*b_*$.

On the favorable sign of $[T/2,T]$ there is a set of lengths
of measure at least $c'_p T$ on which
$$
                    c'_p u\le\|Y(t)\|\le C'_p u.                   \tag{A4}
$$
Indeed the rescaled polynomial on $[1/2,1]$ has coefficients
bounded by one, with a nonconstant coefficient of norm one.
Evaluate quaternionic columns on a fixed unit vector.
The scalar monomial Gram matrix on this interval is positive
definite, hence the integrated squared norm is bounded below
independently of the vector dimension and the choice of sign.
The uniform pointwise upper bound then gives a subset of fixed
positive measure. First choose these constants for the polynomial,
then choose the errors in (A2) sufficiently small. For $p=1$
one may equally use the interval of scales $4u/d_e$ to $5u/d_e$
with the larger threshold constant. By (L6), (A4) gives
$c_h(\Phi_{e,t}U)\ge c H_r(U)u^2$ on the stated subset.
Both the $Y_1$ and $Y_2$ tests can be used, for example by taking
the larger of the two available amplitudes from $p=1,2$ and using
its own proof with common constants.

## 3. Counting only an annulus

For clarity the projection arguments take place in the initial
spaces until the last step of transporting back. Let $\Pi_{\rm mid}$
be the right singular projection of $F_t$ onto $[u/L,Lu]$ for a
large fixed $L$. For any $t$ in (A4),
$$
       \|K_e\Pi_{\rm mid}\|_{\rm HS}\ge c a_* .                      \tag{A5}
$$
Indeed set $v'=(v,-G_t^{-1}C_t v)$ for a unit vector $v$ in the
initial quaternionic line $S$. Then $\|v'-v\|\le C |t|R a_*$,
$\|F_t v'\|\le C'_p u$, and $\|K_e v\|=a_*/\sqrt2$ by spin
pairing. Decompose $v'$ into singular pieces. The piece above
$Lu$ has norm at most $C'_p/L$. For the piece $x$ below $u/L$,
the top-row elimination gives
$\|Y(t)x_s\|\le(1+\|B_tG_t^{-1}\|)\|F_tx\|\le C u/L$
for its soft component, so $\|x_s\|\le C_p/L$ by (A4) and
the quaternionic single column. For *either* discarded piece
the hard row gives
$$
      \|K_e x_g\|\le C_p R(u+|t|a_*)\le C'_p TR\,a_* ,
$$
using the hard inverse bound in (L5), $\|x\|\le2$ and
$\|F_tx\|\le\|F_tv'\|$ since $x$ is a right singular projection of $v'$.
Choose $L$ large then $TR$ small. This proves (A5) by subtracting
the discarded $K_e$ norms. Endpoint parallel transport changes
these weighted norms by at most a fixed factor, by (L4).

The triangular factorization
$$
 F_t=\begin{pmatrix}1&B_tG_t^{-1}\\0&1\end{pmatrix}
     \begin{pmatrix}Y(t)&0\\0&G_t\end{pmatrix}
     \begin{pmatrix}1&0\\G_t^{-1}C_t&1\end{pmatrix}
$$
has uniformly bounded outer factors and inverses. Since
$G_tG^{-1}$ and its inverse are also bounded, min–max gives
two-sided fixed-factor comparison of each ordered singular
value with that of $\operatorname{diag}(Y(t),G)$.
Thus the quaternionic endpoint count in $[u/L,Lu]$ is at most
$k_u(U)$ of (L3) for a suitable fixed $C_1$. In particular the
count uses **no** spectator below $u/C_1$.

For a fixed $u$ take $b'_e$ in (A1) to be
$\|K_e\Pi_{\rm mid}\|_{\rm HS}^2$ divided by its quaternionic
rank, read at the endpoint, zero at rank loss or outside minimal
index. This projection is determined there by the actual Wilson
matrix, independent of the choice of mark or the preimage.
The sum of the endpoint weights is bounded by $\sum K_e^2\le C I$
with the three axes counted once each. The interval, (A4), (A5)
and the gauge likelihood now give pointwise on each valid start
$$
       ({\cal M}_e f_e)^2\ge c\, g_B H_r u^2 a_*^2/k_u .
$$
This proves (L3) by (A1), with the full allowance
$A_u=\sum_{e:q_e\ge u}a_e^2$ for any fixed finite menu of orders.
The same proof without the rank divisor bounds the integral of
$u^2 H_r A_u$ on this event by
$C\int c_h\,\operatorname{rank}_{\mathbb H}\Pi_{\rm mid}\,d\mu_B$.
No field-dependent change of variables in Haar has been made.

## 4. An adaptive estimate on the original law

There is another choice of endpoint weights. For a fixed integer
$m\ge1$ use the projection onto the first $m$ quaternionic
right singular lines at the endpoint, or all lines if fewer.
Resolve ties measurably in a fixed fashion. Use this projection
in the numerator of $b'_e$, dividing by $m$. At a starting
field let $v_m$ be the $m$-th smallest singular value of the
**hard** map $G$, taking $v_m=1$ if there are fewer than $m$.
For a fixed sufficiently small $\alpha>0$ put
$$
       u_e=\min(q_e,\alpha v_m,1/4).
$$
When $0<u_e$ and $s\le u_e$, use (A4) at this scale separately
for each mark. The number of endpoint singular values at most
$Lu_e$ is at most $m$, by the same comparison with
$\operatorname{diag}(Y(t),G)$, with a strict upper cutoff
below $v_m$ on the hard spectrum. The endpoint projection
therefore includes the entire middle band used in (A5).
This costs $m$, **with no sum over scales**. Where $s>u_e$
use $H_r u_e^2\le c_h$ and $\sum a_e^2\le C$ directly.
Consequently
$$
 \boxed{\displaystyle
 \int_{|\nu|=2h} H_r\sum_e a_e^2
       \min(q_e,\alpha v_m,1/4)^2\,d\mu_B\le C m z_h .}             \tag{A6}
$$
Use zero weights off the declared domain. The constants do not
grow with $m$. In particular the auxiliary scale searched for
each field, mark and derivative order does not have to be
recoverable at the endpoint. A conditional dependence of that
scale on arbitrarily many other links is allowed. What makes
the estimate possible is the square of a **maximal average of
a square root**, instead of a maximal density in $L^1$.

The argument also gives a test independent of differentiation.
Take any fixed measure-preserving one-parameter link motion
with the Haar transference property used in §1, for example
simultaneous one-parameter translations on a fixed list of
links. For a unit endpoint weight, if on some sign and at least
a fixed fraction of $[0,T]$ the same hard compression obeys
$$
   g_B(U_t)|\det_{\mathbb C}G_t|\ge c\,g_B(U)H_r(U),\qquad
   \|Y(t)\|\ge u ,
$$
with $G_t$ invertible and constant index along the relevant chart,
then (L6) in its exact determinant form and (A1) give
$u^2\int_{\rm event}H_r\,d\mu_B\le C z_h$.
The first condition is a **joint** hard determinant and gauge
test. It permits compensation of their variations. There is no
argument for selecting arbitrary field-dependent directions in
this last statement. A family of directions needs weights summable
at the endpoint as in §1 or pays its cardinality.

One can even search over $m$ with an explicit, summable cost. Take
nonincreasing $w_i\ge0$ with $\sum_iw_i\le1$ and, in a fixed measurable
resolution into endpoint quaternionic lines $P_i$, use
$b'_e=\sum_i w_i\|K_e P_i\|_{\rm HS}^2$.
For *each* permitted $m$ on the same orbit, the portion through
$m$ pays at least $w_m$ times the middle projection weight.
On choices with $s>u_e$ use the direct $c_h$ bound as before.
Taking the supremum inside the mark gives
$$
 \int_{|\nu|=2h} H_r\sum_e a_e^2
       \sup_{m\ge1} w_m \min(q_e,\alpha v_m,1/4)^2\,d\mu_B
       \le C z_h .                                                \tag{A7}
$$
Uniform weights on a prefix recover (A6). For example weights
proportional to $1/(m\log^2(2m))$ allow simultaneous testing at
all ranks. Ties at the prefix boundary do not cut the band needed
in the proof, since its *entire* upper sublevel has rank at most $m$.
