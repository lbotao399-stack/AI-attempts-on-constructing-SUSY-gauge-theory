# The signed Wilson law through a smaller one-loop mass remainder

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08, D01 and D02. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **0f5e9b52f496bce4b2857d8d1adfb1f4e71025e3**.

## 1. Original law and conclusion

Use [physical transport §§1–6](../transport_bounds_20261216/wilson/README.md)
and [point costs (9)](../transport_bounds_20261216/wilson/point.md),
respectively blobs **8314fd03ce72e8798f90ec03964a687ad25e4123**
and **55964469de207915df011b6bd93d714bf72042dd** at the input.
The original periodic SU(2) gauge integral is
$d\mu_{\rm g}=e^{-S_W/g^2}dU$ with product probability Haar.
Use the negative Majorana exponent, original source ordering and
charge divisor, and set
$$
 p_\eta=\operatorname{Pf}(-CD_W^\eta(m))/\operatorname{Pf}(C),
 \qquad Z_\eta=\int p_\eta\,d\mu_{\rm g}
$$
for each of the sixteen real spin signs $\eta$. Let
$\beta=4/g^2$ with $\beta/\log N$ in a fixed compact positive
interval. Use the coefficient $\alpha_*=2G_0+4I_W$ from
[residual symbol §§1–2](wilson_residual_symbol_dec13.md).
With a sufficiently large fixed $C_*$, set
$$
 \epsilon=g^{4/29},\quad h_0=(\alpha_*-C_*\epsilon)g^2,\quad
 d=\epsilon g^2,\quad b=m+h_0-d,\qquad
 \boxed{-\alpha_*g^2+(C_*+1)g^{2+4/29}\le m\le0.}                  \tag{1}
$$
Thus $b\ge0$, including the left endpoint. Put
$\delta_N=N^4\exp(-c\epsilon^6/g^4)$ for sufficiently small fixed
$c>0$, $A_N=(1+\delta_N)/(1-\delta_N)$. For all sufficiently large
$N$, uniformly on (1),
$$
                 Z_\eta>0,\qquad
 1\le Z_\eta^{-1}\int|p_\eta|\,d\mu_{\rm g}\le A_N.                \tag{2}
$$
Transport (2), (3), (8), its §5 history and contact bounds, and
point (9) hold with these parameters.

Explicitly let $P_m$ be the undivided source polynomial on a finite
matrix $F$ of rows. Its squared norm $\|P_m\|_t^2$ weights the
squared modulus on each subset $I$ of rows by $t^{|I|}$, $t\ge0$.
Write $s_i(F)$ for the row matrix singular values. For the ordered
coefficient $J_{2h}$ of $2h$ nonzero rows $r_i$, write $D$ for the
least total Euclidean torus distance between their supports over
pairings, and $d_\tau=d+(1-\tau)b$ for $0\le\tau\le1$. In particular
$$
 \begin{aligned}
 \frac1{Z_\eta}\int\sup_{F,t}
 \frac{\|P_m\|_t}
 {\prod_{i\ {\rm singular\ values}}
        (1+4t^2s_i(F)^4/(b+d)^2)^{1/4}}\,d\mu_{\rm g}&\le A_N,\\
 \frac1{Z_\eta}\int\sup_{h,r_i,\tau}
 \frac{e^{\tau(b+d/2) D}|J_{2h}|}
 {C_2^h\prod_{\substack{1\le i\le 2h\\{\rm source\ rows}}}
 \min(d_\tau^{-1/2}\|r_i\|_2,\,
             \sum_{x\ {\rm sites}}\|r_i(x)\|_2)}
               \,d\mu_{\rm g}&\le A_N .                            \tag{3}
 \end{aligned}
$$
The constants are independent of rank and rows, which may depend
on all links. No unshifted singular field is excised.

## 2. Disjoint boxes and both failure counts

Take $L=\lceil\epsilon^{-1}\rceil$, $\delta=a/L$ and
$\rho=\epsilon^{-2}$ from [the chart](wilson_orbit_chart_dec22.md).
Partition the torus into boxes of side lengths from $R$ to $2R$ by
[residual boxes §1](wilson_residual_boxes_dec13.md), with
$$
 R=\lfloor K_0\epsilon^{1/4}/g\rfloor=\lfloor K_0\epsilon^{-7}\rfloor .
$$
For a box of $n_B$ sites, fix all but the internal links. Use any
positive weight satisfying chart (1). Tile the strict interior
by aligned $L$-cubes leaving at most $C L/R$ of the sites uncovered
including the collar. Set $k=\lceil\epsilon n_B/(3 L^4)\rceil$.
Fail the box if either at least $k$ cubes are nonsmooth or at least
$k$ are smooth failures of [the dual test (1)](wilson_orbit_dual_dec22.md).
The latter probability by dual (2) is at most
$$
 \left(\frac{e n_B}{k L^4}e^{-cL^{1/3}}\right)^k
                         \le e^{-c'\epsilon^5 n_B}.
$$
For the former event $S_W$ has at least $2k\delta^2$ on distinct
internal faces. In the denominator restrict internal links to chord
at most $g$ from identity. Each costs at most $C(1+|\log g|)$
in negative log Haar volume and rescaled internal action per site.
There are at most $C n_B/R$ touching boundary faces of bounded action.
Compare the auxiliary weight by the full internal diameter in (1)
of the chart. The resulting upper bound on the log probability per
site is
$$
 -c_a\epsilon^7/g^2+
 C\left(1+|\log g|+\epsilon^{-17/8}+1/(R g^2)\right)
                   \le -c'_a\epsilon^{-15/2}.                       \tag{4}
$$
Indeed $\epsilon^7/g^2=\epsilon^{-15/2}$ and
$1/(R g^2)\le 2\epsilon^{-15/2}/K_0$. Fix $K_0$ large after $a$,
since the surface constant is independent of $K_0$. Together the
two counts cost probability at most $e^{-c\epsilon^5 n_B}$. On
passage the total omitted fraction is at most
$2(k-1)L^4/n_B+C L/R\le\epsilon$ eventually.

## 3. Controlling the omitted norm

Write $K_B(v)$ for the internal kinetic energy, half the squared
covariant increments. For $f=|v|$ and its box site mean $\bar f$,
$$
             \|f-\bar f\|_4\le C K_B(v)^{1/2}.                       \tag{5}
$$
Here norms use counting measure. To check the constant, interpolate
$f-\bar f$ multilinearly on the unit hypercubes of the rectangle.
On the unit cell the integral fourth norm of a multilinear polynomial
is equivalent to the fourth norm of its vertex list by finite
dimensionality and injectivity. Summing gives the needed lower bound
since each vertex belongs to at least one cell. The integral squared
gradient is bounded by a constant times the sum of squared neighboring
differences, by differentiation of the multilinear interpolant and
bounded overlap. The integral squared norm is bounded by a constant
times its nodal counterpart. The ordinary four-dimensional
$W^{1,2}\to L^4$ inequality on the unit cube, rescaled along each axis
of comparable length, bounds the integral fourth norm by $C$ times
the gradient norm plus $C/R$ times the integral second norm.
Finally the discrete Poincaré estimate of
[residual boxes §2](wilson_residual_boxes_dec13.md) and the reverse
triangle inequality bound $\|f-\bar f\|_2$ by $C R K_B(v)^{1/2}$.

For any $U_B$ of at most $17\epsilon n_B$ sites, $\|v_B\|^2=n_B$
and $K_B(v)\le2\alpha_*g^2 n_B$, we obtain
$$
 \begin{aligned}
 \|v_{U_B}\|_2^2
 &\le 2|U_B|\bar f^2+2 |U_B|^{1/2}\|f-\bar f\|_4^2\\
 &\le C(\epsilon+\sqrt\epsilon R^2g^2)n_B
 \le C_{K_0}\epsilon n_B.                                           \tag{6}
 \end{aligned}
$$
Indeed $\bar f\le1$ and $R^2 g^2\le K_0^2\epsilon^{1/2}$.
The full box variance alone would cost $\epsilon^{1/2}$.

On a passing box retain any subcollection of passing cubes whose
complement $U_B$ has the indicated size. Let $P$ retain only their
interior Dirac sites. The disjoint cube inequalities give
$$
 K_B(v)+\rho\|(P D_0 v)_B\|^2
        \ge h_0\|v_B\|^2+\tfrac12 K_{U_B}(v) .                       \tag{7}
$$
For a normalized counterexample the bound on $K_B$ in (6) follows
from $K_{U_B}\le K_B$. Subtracting half of $K_{U_B}$ preserves
all retained cube terms. Their sum is at least
$(\alpha_*-C_3/L)g^2(1-C_{K_0}\epsilon)n_B$ by (6).
Choose $C_*>C_3+\alpha_* C_{K_0}$. This proves (7) by homogeneity
and includes the undeleted case. Unit scalar seams can be removed
on the boxes.

## 4. Return to the signed law

For a covering set $S$ of all failed boxes let $P_S$ project on
its $n_S$ sites. Write $D_S=D_0+h_0P_S$ and $K=\operatorname{Re}D_0$.
Equation (7) and positivity across boxes imply
$$
 K+h_0P_S+2\rho D_S^\dagger D_S\ge(h_0-2\rho h_0^2)1 .
$$
Use [moving exclusion §§2–4](wilson_moving_exclusion_dec15.md)
at **1404a44f59046f1b6c84db17166b9c9de54104bd**.
For a perturbation of norm at most $b+d/4$, the norm of its sum with
$m$ is at most $h_0-3d/4$. The quadratic loss relative to $d$ is
bounded by $C\rho g^4/d=C\epsilon^{23/2}$. Its §2 therefore gives
inverse norm $\le4/d$ and projected trace norm $\le C\epsilon^{-2}n'$
on any $n'$ sites, since $N^4g^4\to\infty$. These estimates hold
also at $b=0$. The shifted Pfaffian ratio $p_{\eta,S}$ is positive
by continuation to positive mass. With all exterior boxes passing
and every internal assignment on the covered boxes, its log variation
per chord is $\le C\epsilon^{-2}\le\epsilon^{-17/8}$ by the projected
bound on the two endpoints. This checks the precise chart hypothesis.

Let $\Omega_S$ specify exactly the failed boxes and $G=\Omega_\varnothing$.
Condition on all but the separate internal links of the indicated
boxes. Under the shifted weight the probability of their simultaneous
failure is at most $e^{-c\epsilon^5 n_S}$ by §2, and that of their
simultaneous passage at least $1-N^4e^{-c\epsilon^5 R^4}\ge1/2$.
In fact $\epsilon^5 R^4\ge K_0^4\epsilon^{-23}/16$, whereas
$\log N=O(\epsilon^{-29/2})$. The unweighted comparison also gives
positive Haar measure to $G$. For the shifted integral on $G$ and
shift removal on $\Omega_S$, determinant comparison in the indicated
directions costs at most $\exp(C g^2\epsilon^{-2} n_S)$ each, including
an unshifted zero. We can pay the larger cost of any fixed multiple
of $g\epsilon^{-1} n_S$ since
$$
       g^2\epsilon^{-2}=\epsilon^{25/2},\qquad
       g\epsilon^{-1}/\epsilon^5=\epsilon^{5/4}.
$$
Taking the conditional ratio, integrating and summing subsets as in
moving exclusion (4) proves for any fixed $A_0>0$
$$
 \sum_{\substack{S\ne\varnothing\\{\rm box\ subsets}}}
 e^{A_0 g\epsilon^{-1} n_S}
        \int_{\Omega_S}p_{\eta,S}\,d\mu_{\rm g}
              \le\delta_N\int_G p_\eta\,d\mu_{\rm g}.                \tag{8}
$$
Indeed the subset cost is at most
$2[(1+e^{-c\epsilon^5 R^4/2})^{N^4}-1]$, and
$\epsilon^{-23}=\epsilon^6/g^4$. This gives (2).

## 5. Every original row

We verify the remaining scale dependencies of the proofs cited in
§1. For transport (5)–(6), smoothing the Euclidean matching potential at
length $1/g$ and tilting by $\tau b$ costs at most $\tau b$ in the
leading Clifford multiplication. The additional error relative to the
reserve is bounded by
$$
       C(\rho g^4+g^3)/d=C(\epsilon^{23/2}+\epsilon^{25/4}) .
$$
Thus the inverse bound $2/d_\tau$ and the weighted bound (6) there
hold. The larger tilt $\tau(b+d/2)$ retains gap at least $d_\tau/2$
before this error, with a fixed enlargement of inverse constants.
Use the original zero tilt for the first inequality of (3).
The common determinant argument of transport (7) controls all
exterior ranks with the single trace cost $C g\epsilon^{-1}n_S$,
paid in (8). The skew normal form, determinant comparison and
one-divisor estimate in §§3–4 there are unchanged. This gives
transport (2), (3) and its nonempty version (8). The same full
history and contact bounds of its §5 apply by positive kernel
integration. In the fixed-period shrinking-block example use
$d^{-1}=O((\log N)^{31/29})$, still permitting every
$0<\gamma<1/6$.

For point (9), delete cubes around specified point sites as in
[point §§2–4](../transport_bounds_20261216/wilson/point.md).
At most $\epsilon n_B/L^4$ points in a nondense passing box cost
at most $16\epsilon n_B$ additional sites, so (7) applies with
the same constants. The scalar Neumann heat trace bound there
holds since $h_0R^2\le\alpha_* K_0^2\epsilon^{1/2}$.
For $2h$ rows the discarded complex dimension on dense boxes is
therefore
$$
                 r\le C h L^4/(\epsilon R^4)\le C' h\epsilon^{23}.
$$
In point (14), the losses $\epsilon^2 h_0+g^3+\rho g^4$ divided
by $d$ tend to zero. All remaining hypotheses use $L^{-1}\le
\epsilon$, $N^{-4}\le d$ and $d=\epsilon^{31/2}$. In particular
$(1+C/d)^r$ and $(1+C g^2/d^2)^r$ are at most $C_2^h$ after
enlargement. The exceptional rank is paid once and the remaining
shift cost is $C g^2\epsilon^{-2} n_S$ as in point §4. Equation
(8) pays for this uniformly in the row list. The same balanced
determinant splits, disk division at the unshifted polynomial and
point expansion give the second inequality of (3), including the
larger tilt. These conclusions retain the original mean normalization
and exact contacts. The [spin and Ward consequences](wilson_orbit_window_dec22.md)
locate the residual critical problem.
