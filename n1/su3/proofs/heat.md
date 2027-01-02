# Transport of a regularized log Pfaffian in SU(3)

OpenAI Codex, 2027-01-01. C14. This is a transfer of the finite
heat expansion, with its analytic estimates, at the
[frozen source](../CONTRACT.md). We give the inputs and the
scope of reuse below. In particular the full Hessian and both
force lengths in that expansion are required. We will vary the
coefficient of the spectral scalar up to two and allow a second,
shorter band list.

Use $\alpha=\beta/3$, $\ell=1+\log\alpha$, $E=\sum s(U_f)/2$,
$A=\Gamma D$, $F_y$ of [floor §3](floor.md), the four AP signs
and the pure law of [perimeter](perimeter.md). Set
\[
  \epsilon=10^{-8},\qquad \lambda_*=2/3+\epsilon,\qquad
  T=2^{\lfloor\lambda_*\log_2\alpha\rfloor}.
\]
For either $b=19/25$ or $7/16$ take
$h_*=2^{\lfloor b\log_2\alpha\rfloor}$, $s=1/h_*$,
$W_s=F_s-F_s(1)$ with the second argument the free links.
Then there is a scalar $c_s$, possibly extensive, such that
for $0\le p\le2$
\[
 \begin{split}
 \left|\log\mathbb E_{\rm g}e^{pW_s}-p c_s\right|
      &\le C V\ell^C\alpha^{-199/100},\\
 -\log\frac{\mathbb E_{\rm g}[\mathbf1_{\mathcal G_{2K}} e^{pW_s}]}
                 {\mathbb E_{\rm g}e^{pW_s}}
      &\le C V\ell^C\alpha^{-3-3\epsilon}.                         \tag{1}
 \end{split}
\]
The second estimate will use cancellation to higher precision
than the first. All finite estimates quoted below use the
source's coupling parameter replaced by $\alpha$, including
in powers and logarithms. The exponent denoted by alpha in
its depth calculation is $\lambda_*$. Use $d,r,h,k$ for
dyadic lengths, and $a_0$ for the smoothing length denoted by
$a$ there. All lengths in this proof are in fine sites.

## 1. The scalar input on a patch

Use the following two band operators,
\[
 L_1=\tfrac14[\log(A^2+1)-B_1-B_1^2/2],\qquad
 L_h=-\int_{1/h}^{2/h} B_y^3\,\frac{dy}{2y}\quad(h\ge2).
\]
The argument of the operator logarithm is positive on real
admitted links. Their summed trace is $F_s$ by floor §3.
The anchor at $x$ for a length $h$ is the diagonal trace at
$x$ of $L_h-L_h(1)$. In the auxiliary calculation use one
even period in $[\alpha^4,\alpha^6]$ divisible by $18D_{h_*}$
where $D_k$ is the least ternary power at least $k\ell^6$.
For lengths through $T$ one can impose divisibility also by
$18D_T$ by using the larger of these two divisors. Existence
follows since these closed intervals have length larger than
that divisor. Use all four AP spin signs on this torus too.

The first estimate used is [band (2)–(5)](../../research/overlap_adjoint_20261205/overlap_thermal_flow_bands_dec24.md).
On a complex frame with run-log sums at most $q\sqrt j$ through
$h$ and $q\sqrt h\,\ell$ sufficiently small, the anchored value
and the derivative in a fixed unit link direction of any sum
with site coefficients of modulus $\le1$ satisfy
\[
       |G_x|\le C\ell^C h^{-4},\qquad
            \max_e\sum_x |\partial_e G_x|\le C\ell^C h^{-3}.       \tag{2}
\]
Here and below a sum of absolute derivatives for a given axis
is obtained by taking the supremum over site coefficients,
fixed while differentiating. The corresponding finite sum over
axes adds only a fixed factor. For clarity, the proof of the
cited kernel estimate uses the following data.

* The free resolvents $(A(1)\pm i y)^{-1}$ on smooth frequency
  pieces of length $L$ up to $h$ have product symbol derivatives
  of order $l\le6$ bounded by $C_l L^{j+l}$ for $j=0,1,2$
  factors. This follows from the explicit symbol in floor §1,
  the smooth free Wilson denominator bounded below by one,
  and differentiation of the inverse at frequency $\asymp1/L$
  or $y\asymp1/h$ on the last ball. Signed periodization uses
  $(-1)^{n_1+n_2+n_3+n_4}$ for winding $n$. It preserves the
  upper kernel one-norm $C L^j$ by absolute summation and
  the row two-norm $C L^{j-2}$ by Parseval and the shifted grid
  count. A difference on a cutoff gains $C/L$.
* Between slightly enlarged cutoffs at $L,M$ the variation
  $A-A(1)$ costs $Cq/\sqrt{\min(L,M)}$ on counting one, two
  and infinity spaces. Telescope the axial averages in floor
  §1 through $\min(L,M)$ with the cutoff difference estimate.
  The linearized adjoint action and both reverse hops have
  fixed operator norms times the link norm. The free contour
  inverses have bounded kernel sums, the perturbed ones by
  Neumann at the fixed contour, so higher terms cost $Cq^2$.
  The complex adjoint acts by similarity with the inverse.
* Thus the length product in band (4), with two consecutive
  free factors on one frequency piece, has coefficient
  $\prod_i L_i/\prod_i\sqrt{\min(L_i,L_{i+1})}
  =\sqrt{L_0L_n}\prod_i\sqrt{\max(L_i,L_{i+1})}$ for $n$
  variations. On a largest piece of length $D$ take the
  $2\to\infty$ estimate. Its factor $D^{-2}$ pays the endpoint
  product and the extra inverse. Sum the resulting geometric
  series at ratio $Cq\sqrt h\,\ell$. This proves the two
  inverse $2\to\infty$ and $1\to2$ bounds $C\ell$ and the
  one inverse sum and operator bounds $Ch\ell$.
  The product of six with $y^6$ is consequently bounded by
  $C\ell^C h^{-4}$ in each diagonal block. A derivative puts
  seven factors in two groups around the site weights after
  cycling the varied sign. If one group has just one inverse
  use its row or column sum against the six-factor block bound.
  Otherwise use the two-inverse bounds at the ends. The
  differentiated sign has total block sum $C$ by the localized
  hop and contour. This gives $C\ell^C h^{-3}$ after multiplying
  by $y^6$. At length one use the fixed analytic contour for
  $L_1$. All block traces cost at most 32 times operator norm.

The same scalar on the physical torus satisfies the one-sided
bound $C h^{-4}$ per anchor on every admitted real field, by
$L_h\le0$ for $h\ge2$ and the free count in floor §1, summing
the sixth inverse power outside the lowest ball. This direction
is essential on rejected patches.

## 2. Lie algebra and heat estimates

Here are the precise analytic inputs to the recursion. We use
the proofs of [heat (1)–(7)](../../research/overlap_adjoint_20261205/overlap_folded_heat_dec24.md),
[contracted derivative (1)–(12)](../../research/overlap_adjoint_20261205/overlap_folded_trace_dec24.md)
and [force (1)–(5)](../../research/overlap_adjoint_20261205/overlap_folded_force_dec24.md)
with the following replacements. Write $\Phi_t$ for negative
gradient evolution of **our** $E$ with translated metric
$-\operatorname{tr} XY$ on $\mathfrak{su}(3)$ and its bilinear
complexification. The eight axes are $i\sqrt2\,t^a$. Use
$\Delta_{\rm Haar}=\sum_{e,a}\partial_{e,a}^2$ with
$\partial_{e,a}$ acting along $e^{u i\sqrt2\,t^a}U_e$.
In particular no $1/2$ enters this Laplacian.

For $1\le a_0\le R\le\alpha^{4/5}$ use logarithms $X$ in
the segment domain
\[
 |\sum_{e\in I}X_e|\le q\sqrt{|I|}\quad(|I|\le R),\qquad
 \|\partial^j X\|_\infty\le q a_0^{-1/2-j},\quad j=0,1,2,\qquad
 q=c_0/(\sqrt R\,\ell^P),\quad P\ge4 .                              \tag{3}
\]
Here $\partial^j$ denotes spatial differences. Use finitely
many nested constants $c_0$ as in the cited proofs. Every
smaller constant is fixed independently of $\alpha$.

The real energy extends by replacing $s(U)$ with
$\operatorname{tr}(2-U-U^{-1})$ on the complex group.
Its quadratic part is $\|dX\|^2/2$ with $d$ the lattice exterior
difference on links and the norm bilinearly continued. On
constant arrays, possibly different in each axis, the plaquette
commutator starts at order two in the logarithms. Thus the
energy per cell starts at order four. By translation the force
at each link is the corresponding derivative of the energy per
cell for constant arrays and starts at order three. This proves
the two conditions in [gauge heat (4)](../../research/overlap_adjoint_20261205/overlap_thermal_flow_heat_dec24.md)
for SU(3). With site velocity $d^* X$ the linear generator is
$-(d^*d+dd^*)=-\Delta$ and the remaining analytic fixed-range
terms are bounded by $C(|X||\partial X|+|X|^3)$ on fixed
neighbourhoods. For a second evolution $e^Y\bar U$ use site
velocity $d^* X+d_{\bar U}^*Y$, where
$(d_{\bar U}z)_e=\operatorname{Ad}_{\bar U_e} z_y-z_x$.
On constant arrays the extra divergence starts at degree two
and its site action has a further vanishing factor. Therefore
all degree-two coefficients in the relative equation have at
least one difference, by subtracting the constant arrays.
The bracket bound $|[X,Y]|\le2|X||Y|$ and the finite analytic
chart on traceless matrices prove heat (4),(5), including
variation of coefficients. The site changes act on invariant
observables by the original evolution, first on real fields
then as analytic germs. Compactness gives the real flow at all
times.

These checks give the hypotheses of the Duhamel and kernel
proofs in heat §§1,3,4. The free scalar kernel is identical in
each of eight components. The bootstrap uses forcing
$Cq^2 b_t^{-2}$ and first difference $Cq^2 b_t^{-3}$ with
$b_t=\max(a_0,\sqrt{1+t})$. The integral costs
$Cq^2\ell b_t^{-j}$ through two differences and closes by
$q\sqrt R\,\ell^2\ll1$. The linear propagator $K_{t,u}$ of
the relative equation and that of the reference satisfy heat
(6) with kernel bound
$C_j l^{-4-j}\exp(-c\,{\rm dist}/l)$ in output differences
of any required fixed order, $l=\sqrt{1+t-u}$. Its proof uses
only the scalar heat convolution, the two degree bounds just
verified and the product rule for finitely many components.
The estimate for $K_t Z$, $K_t=K_{t,0}$, with standard real
product Gaussian $Z$ in **eight** components, uses the
sum of the component row squares. The segment variance is
bounded by summing the exponential kernel inner products
along a line, $\le C j(1+t)^{-3/2}$ for length $j$.
The maximum over the polynomial torus and lengths costs
$C\ell^C$ in fixed moments. Complex background contractions
keep the real Gaussian and bilinear products.

For an interval of scale $k$ put
$B=B_{\rm c}+p\sum_{h\le k} B^{\rm band}_h$ where the latter
terms are the unmasked gradients of the summed anchors at
the chosen lengths. $B_{\rm c}$ is the gradient of the sum
of degree-twelve Taylor polynomials of $\log w(\exp X_f)$
in face logarithms. This is the full invariant polynomial.
It can contain squares of the cubic trace. Smoothness at
one, inversion and conjugation invariance make its error
in a link derivative $O(q^{12})$ when the incident face
chords cost $O(q)$. Its complex extension is by the polynomial
and analytic logarithm only. For the other forces (2)
gives the bound $C\ell^C h^{-3}$. A complex sup increment
$c/(h\ell^P)$ fits the enlarged domain at smoothing one,
so Cauchy gives $C\ell^C h^{-2}$ for the logarithm derivative
row sum. Hessian symmetry and bounded chart derivatives give
the column bound. Translation with restored spin signs and
inversion of all four axes by chirality preserve $A^2$ up
to unitary conjugacy. This verifies force §1 for this stencil,
including the even midpoint kernel. Its proof uses absolute
bounds on band coefficients, valid also for $p\le2$ and
any truncated band list.

For the second derivative of an invariant scalar use the
relative flow. Denote its quadratic coefficient by $\mathcal Q_u$
in the convention $\mathcal Q_u(Y,Y)/2$, and put
\[
 M_t=\int_0^t K_{t,u}\mathbb E_Z
                \mathcal Q_u(K_u Z,K_u Z)\,du,\qquad
 \widehat M_t=M_t+K_t B .
\]
The two terms in $(\Delta_{\rm Haar}+B\cdot\nabla)(G\circ\Phi_t)$
are exactly $\mathbb E_Z G''[K_t Z,K_t Z]+G'[\widehat M_t]$
in the translated terminal chart. Each diagonal second
derivative uses a one-parameter subgroup. Several cancellations
in the quoted contracted derivative proof need verification.

* The adjoint fixes only scalar matrices, whose traceless part
  is zero. At flat links this kills every invariant covector
  and each equivariant vector, in particular the expectation
  of the contracted quadratic source. It also kills the latter
  on pure gauge fields by the relative site transformation
  law. Its linearization therefore annihilates gradients.
  This argument does not require the absence of symmetric
  three-tensors.
* Under reversal the relative log becomes
  $-\operatorname{Ad}_{\bar U_e^{-1}}Y_e$ exactly. Incoming
  and outgoing divergence terms are exchanged, preserving the
  site velocities. At flat links the linear input and output
  both change sign. Thus for each pair of axes the midpoint
  kernel is even. Its first moments vanish, and its zeroth
  moments vanish up to exponentially small period errors by
  cutting off a linear gauge function at a quarter period.
  The weighted kernel sum in contracted §2 uses one varied
  free heat row and a second contracted free row, with at least
  one difference in their joint quadratic coefficient. The
  bounds above give $C_j\ell^C l^{-4-j}$ there. Subtraction
  of the affine Taylor differences is consequently valid.
  For the force the same gradient and reversal tests apply.
* The variation of a Gaussian contraction uses the covariance
  identity in the new orthonormal axes, with every structure
  coefficient bounded by two. In particular averaging an
  equivariant vector gives zero at identity even for the
  second varied nonlinear source. The proof of contracted
  §§3–4 and force §2 now has the same scalar integrals with
  fixed larger constants. With $r=\sqrt{1+t}$ it yields
\[
\begin{split}
 \|\partial^j\widehat M_t^{(1)}\|_\infty
 &\le C\ell^C q r^{-j}b_t^{-5/2},\\
 \|\partial^j(\widehat M_t-\widehat M_t^{(1)})\|_\infty
 &\le C\ell^C q^2 r^{-j}/a_0\quad(0\le j\le2),\\
 \|\delta\widehat M_t\|_1
 &\le C\ell^C(r^{-2}+q/\sqrt{a_0}+r q^2/a_0)\|\delta X\|_1,\\
 \|\widehat M_t-K_{t,v}(\widehat M_v-\widehat M_v^{(1)})\|_\infty
 &\le C\ell^C(qr^{-5/2}+q^2/(1+v))\quad(0\le v\le t).
\end{split}                                                         \tag{4}
\]
Here the superscript is linearization in the initial logs.
The counting one-norm in the third line retains the last
term even on the largest smoothing domain.

## 3. The finite expansion

We record how the [iteration](../../research/overlap_adjoint_20261205/overlap_folded_iteration_dec24.md),
[short and long pair](../../research/overlap_adjoint_20261205/overlap_folded_pair_dec24.md),
[locality](../../research/overlap_adjoint_20261205/overlap_folded_locality_dec24.md)
and [scale estimates](../../research/overlap_adjoint_20261205/overlap_folded_scales_dec24.md)
apply to the auxiliary scalar and derivatives above. For a
centered length-$d$ family use bounds with majorant $A_*$,
\[
 |G_x|\le A_* d^{-4}w_d(a_0),\qquad
 \max_e\sum_x|\partial_eG_x|\le A_*d^{-3}w_d(a_0),\qquad
 w_d(a_0)=1+\sqrt d/a_0 .
\]
Take as initial families the anchors in §1 at $d\le\min(T,h_*)$.
They obey these bounds even without $w_d$ by (2).
Divide $[0,T^2]$ into $[0,1]$ at $r=1$ and $[r^2/4,r^2]$
for dyadic $2\le r\le T$. For each interval $I$ use
$H_x=\int_I G_x\circ\Phi_t\,dt$, $k=\max(d,r)$ and
$J_x=(\Delta_{\rm Haar}+B\cdot\nabla)H_x$ with bands through
$\min(k,T,h_*)$. Form the following centered children.
\[
\begin{array}{c|l}
 \text{length}&\text{child at }x\\\hline
 k & \alpha^{-1}(J_x-J_x(1))\\
 h>k,\ h\le\min(T,h_*) &
  \alpha^{-1}p\displaystyle\sum_{e\ {\rm from}\ x}B_h^{\rm band}(e)
                               \cdot\sum_y\partial_e H_y
\end{array}                                                        \tag{5}
\]
In the last line each scalar product has eight entries.
The second family vanishes at flat links and the flat constants
of the first are translation invariant on the auxiliary torus.

The scalar iteration uses the analytic domain norm (3) of each
direction divided by $q$ in Cauchy slots, except that a first
variation with a known gradient can be bounded by its counting
one-norm. The chart $\log(e^Y e^X)$ preserves the smaller balls
by the product rule and convergent matrix series. Its nonlinear
run bound divided by square root of length costs at most
$C\sqrt R q^2/a_0$. The Gaussian bound and (4) are exactly the
two estimates (4) of iteration for the contracted slots.
Thus for $r\le d$ the integral costs relative to the unweighted
scalar size
\[
 C\ell^C (k/r+r^2/a_0)w_k(r),
\]
and for the gradient add $\sqrt{kr}$ inside the parentheses,
using the third line of (4) and the one-norm variation estimate
in iteration §2. For $r>d$ use $G_x\circ\Phi_{t/2}$ as a
fixed scalar at each time while differentiating the other
half. The change from length $d$ to $r$ uses locality (2)–(7).
In detail, fixed derivatives of (2) are exponentially local
at length $d\ell$ up to polynomial factors. Conjugation at
exponent $c/(d\ell)$ is allowed by the resolvent bounds in
§1. Higher heat derivatives attach a finite number of kernels
of §2 and bounded local vertices with polynomial time ranges.
The auxiliary period is polynomial. Differentiation of a sum
over anchors in (5) retains a connection to the differentiated
bond through each summand. Thus the same exponential estimate
persists to any fixed depth. Beyond distance $d\ell^4$ it
costs $O_L(\alpha^{-L})$ for arbitrary fixed $L$.

For two real framed inputs agreeing up to gauge on the common
box, segment products differ from one by $Cq\sqrt j$ by
bisecting the run as in perimeter §4, now reconstructing
products from sums. The connecting gauge varies by this bound
on axial segments. Extend it by clamping coordinates in the box
and returning to their lower values on a distant unit-step
interval. It preserves the segment bounds up to a fixed factor
since the image endpoints on any run are at most the original
distance apart. Use the log sum bound after bisection and
interpolate the logs in a common gauge. This proves the
comparison for local derivatives with axes transported.
For a complex smooth input of longer length $r>d\ell^8$,
the local gauge $\exp(\rho(z)\sum_\mu (z-x)_\mu X_\mu(x))$
from locality §3 removes its four constant logs to first
order. The cutoff has scale $d\ell^4$. The transformed logs
near $x$ are $O(\ell^{-P}d\ell^4/r^2)$ with first two
differences $O(\ell^{-P}r^{-2})$, $O(\ell^{-P}r^{-3})$
by the analytic multiplication chart. Cutting off again
costs a domain ratio $C\ell^4(d/r)^2$ at smoothing $d$.
The external error is arbitrarily small by locality. The
scalar has no constant or linear term, giving the **square**
of this ratio and hence the bound $C\ell^C A_* r^{-4}$.
For $r\le d\ell^8$ the original smooth bound suffices.
The summed derivative estimate uses locality (7), which
takes two differences for the analytic norm and four for
the elementary lattice supremum inequality. The kernel bound
in §2 holds through all six. This supplies the longer-length
hypotheses of scales §2.

Consequently the majorants for the two children are at most
$C\ell^C A_* k^{3/2}/\alpha$ and $C\ell^C A_* h/(k\alpha)$.
For the latter use the band gradient and its one-norm derivative
in §2 and commute the two derivatives of the velocity, with
commutator confined to one link of bracket norm at most two.
For a fixed-direction perturbation of sup size $C\ell^C h^{-3}$
the length-$k$ Cauchy cost is $C\ell^C k h^{-3}$. This is
scales (7) with no weight. We also use
\[
 \max_e\sum_x|\partial_e H_x|
   \le C\ell^C A_*/k,\qquad
 \max_e\sum_x|\partial_e H_x|
   \le C\ell^C A_* q_0/\sqrt k                                     \tag{6}
\]
on the smaller domain with $q_0=C_0\ell^{32}/\sqrt\alpha$
at smoothing one for the latter. Scale the logs on a complex
line and use the zero gradient at flat links for the gain.

For clarity, the gain in the repeated scalar estimate uses
pair (1)–(6) at a **fixed** final length $R$. These statements
use just the hypotheses checked above. For adjacent intervals
with parameters $r\le R^{1/50}$ on the left and
$u\ge R^{49/50}$ on the right, split the inner mean at
$v=R^{1/4}-1$, writing $b'=\sqrt{1+v}$. Its nonlinear part
at $v$ uses only shorter bands through $b'$. The omission
costs $C\ell^C q^2/(b')^2$ by the radial force expansion,
and the last line of (4) gives the tail in pair (2).
The two zero-background expectations of second variations
in pair (4) vanish by simultaneous adjoint rotation of the
real Gaussian, also when the second derivative of the
nonlinear vector uses the full cubic invariant. Its output
is a single adjoint index. Thus Cauchy on the scaling disk
of radius $c/(q b'\ell^P)$ gains $C\ell^C q b'$ for those
expectations. The propagated first variation has second
mean at most $C\ell^C(b')^{-3/2}$ in the domain norm by
the segment kernel bound in §2. With the three remaining
costs of pair §3 this gives
$C\ell^C(R^{5/2}r^2+R^{11/4}+u^2r^2R^{13/16})$
times the scalar majorant, bounded by $C\ell^C R^{29/10}$
times that majorant. Thus the same ordered pair gain holds.
In a triple a middle-range parameter saves $1/25$ in its
exponent, two short neighbours cost $C\ell^C R^{5/2}$,
and two long neighbours $C\ell^C R^{3/2+1+1/50}$, by the
scalar iteration bound keeping its intermediate smoothing
parameter. An alternating triple has a short left and long
right pair. Hence every triple costs at most
$C\ell^C R^{9/2-1/25}$ before the factors $\alpha^{-1}$.

Use [depth (2)–(6)](../../research/overlap_adjoint_20261205/overlap_folded_depth_dec24.md)
with $n=12000$. We specify the numerical margins because
the last heat endpoint has little slack. Uniformly over
the entire expansion,
\[
 \begin{split}
 A_*&\le C\ell^C\alpha^{9/50000},\\
 k^4|\alpha^{-1}J_x(1)|+A_{\rm smooth,child}
       &\le C\ell^C\alpha^{-1/50},\\
 A_{*,n}&\le C\ell^C\alpha^{-7/2}.
 \end{split}                                                        \tag{7}
\]
The middle line refers to the scalar size at smoothing equal
to its own length, with zero removed constant for the second
type. Here are the inputs to the numerical argument. The
worst single exponent $3\lambda_*/2-1$ multiplied by $n$
is $9/50000$. At smoothing $k$ the first type with
$r\ge k^{1/50}$ costs $C\ell^C k^{3/2-1/25}$ before division.
For smaller $r$ the seed or second type has no weight.
For a preceding first type with $u\le k^{49/50}$ its bound
at smoothing $r$ costs $C\ell^C k^{2-1/25}/r$ and the
outer factor at most $C\ell^C k$. For larger $u$ use the
ordered pair bound above, also in the half-time split by
holding the terminal scalar fixed. Thus the powers in the
middle line are bounded by $9/50000$ plus the larger of
$\lambda_*(3/2-1/25)-1$ and $\lambda_*(3-1/25)-2$.
For the final bound twelve second-type steps suffice. With
fewer, a string of $j\ge1000$ first-type steps exists.
Use their final length $D$ for the triple estimate. Restoring
one derivative and all anchor sums at the end costs $D^8$
once by Cauchy and locality. The final exponents are bounded
by $9/50000+12(\lambda_*-1)$ or
$9/50000+\lambda_*(8-333/25)$ respectively. Both are below
$-7/2$. There are only $C\ell^C$ histories since depth is
fixed. For any incoming family at terminal time $k^2$,
$k$ at least its length, the smooth bound and the radial
ratio squared give $C\ell^C q_0^2/k^3$ on the length-$k$
smaller domain. This applies also at $k=T$.

## 4. The change of variables on the actual torus

We spell out the localization of [patches (1)–(6)](../../research/overlap_adjoint_20261205/overlap_folded_patches_dec24.md)
and the signs of [divergence §§1–4](../../research/overlap_adjoint_20261205/overlap_folded_divergence_dec24.md).
At each length $k$ through $\max(T,h_*)$ tile by side $D_k$,
and use concentric triples $M_B$ and ninefold enlargements
$Q_B$ of each box $B$. In $Q_B$ test all internal axis
rectangles by the ratios
$z_I=|1-U_I|/(q_0\sqrt{L_I})$. Take $\chi_B$ equal to a
fixed smooth cutoff of the $2\lceil\ell^2\rceil$ norm of
this list, one through $5/4$ and zero from $7/4$. The norm
is within a factor $1+o(1)$ of the maximum, and the cutoff
has total first derivative at most $C\sqrt{D_k}/q_0$ by
telescoping the fundamental products. Write $J(c)$ for
the number of boxes with maximum at least $c$. For fixed
$0<c\le1$,
\[
       \log\mathbb E_{\rm g}\exp(c'\ell^{63}J(c))
                    \le C_L V\alpha^{-L}\quad\text{for all }L.     \tag{8}
\]
Indeed separate the boxes by residues modulo $81D_k$ in
each coordinate. These grids divide $N/2$ and contain
the requisite short-side neighbourhoods. The joint event
for any specified list in one class costs $e^{-c''\ell^{64}}$
per box by perimeter (3) after the polynomial number of
rectangle choices. Expand the product of exponential tests
of indicators and use Hölder over the $O(\ell)$ classes
including lengths. All masks are one and $J(1/2)=0$ on
$\mathcal G_K$ for sufficiently large $\alpha$, since
$9D_k<r$ of perimeter §4 there.

Fold each $Q_B$ to the auxiliary torus by the repeated site
list $0,\ldots,9D_k-1,9D_k-1,\ldots,0$ in every axis.
Stationary steps have link one. Plaquettes are original up
to reversal and conjugation, retraced or constant. On a
passing patch the local perimeter frame extends by folding.
After deleting stationary steps and inverse pairs a run
of length at most $k$ has log sum at most $Cq_0\sqrt j$
by perimeter §4, since $q_0\ell\sqrt{9D_k}=o(1)$.
This lies in every required smaller analytic domain (3)
at smoothing one. Write $U^B$ for this field and
$[G]_k=\sum_B\chi_B\sum_{x\in B}G_x(U^B)$.
Use $\mathcal F$ for the sum of the bracketed seeds.
Then on the whole physical support,
\[
 W_s\le\mathcal F+C\ell^{24}J(1)+C\ell^C Vq_0^2/T^3 ,              \tag{9}
\]
with the corresponding absolute difference bound when
$J(1)=0$. To verify the comparison on a retained box,
identify the common interior by a partial site isometry
after moving all four seams out of that interior on both
tori. The two Wilson stencils intertwine there. On their
fixed contours the resolvent identity across the boundary
gives $Ce^{-cD_k}$ when restricted on the left near $B$.
For the band inverses one gets $C k^C e^{-c D_k/k}$ by
conjugation at exponent $c/k$ on the real fields and the
same identity. These operator estimates apply even on
the exponentially large torus. At length one use the fixed
outer contour. Thus the error per anchor beats any fixed
power. Rejected fractions use the one-sided sign in §1.
Passing bands above $T$, when present, have anchor bound
$C\ell^C q_0^2/k^3$ by radial scaling of (2).
This gives (9).

For each incoming family and interval define the velocity
at bond $e$ by summing
$\chi_B\sum_{x\in B}\partial_e H_x(U^B)$ over the boxes
of length $k=\max(d,r)$ with start of $e$ in $M_B$.
Use the **central copy** in this derivative. Sum over all
families of generations below $n$ and all intervals to
give $\mathcal V_p$. Equations (6),(7) give
$\|\mathcal V_p\|_\infty\le C\ell^C\alpha^{9/50000}q_0
\le\ell^{-3}$. Every face incident on a moving bond has
chord at most $2q_0$. The smooth cutoff and stationary
neighbourhood of the collar boundary therefore give
a smooth flow preserving the entire support both ways.

For this prescription set
$c(p)=V\sum_{G,I}\alpha^{-1}J_x(1)$ with first-type
children in (5). On the positive support,
\[
 \left|\mathcal F-\mathcal V_p E+
 \alpha^{-1}(\operatorname{div}\mathcal V_p+
      \mathcal V_p\log\prod_f w(U_f)+p\mathcal V_p\mathcal F)
     -c(p)\right|
 \le C\ell^C\big(V\alpha^{-3-3\epsilon}+
                        \alpha^{-1/50}J(1)\big).                   \tag{10}
\]
We detail the cost accounting in the divergence proof.
Remote copies and omitted bonds beyond $M_B$ cost
$O_L(\alpha^{-L})$ per anchor by locality, also for a
second derivative. On overlaps use the real frame comparison
of §3 in the original axes, keeping frames fixed. Incident
energy derivatives are exactly the physical ones.
The identity $\nabla H_x\cdot\nabla E
=G_x\circ\Phi_{t_-}-G_x\circ\Phi_{t_+}$ telescopes intervals
with the same masks. At a scale change the joining time is
$k^2$. A missing matching endpoint then costs at most
$C\ell^C k q_0^2$ per rejected box by (7) and the number
of anchors. The end contribution costs $C\ell^C Vq_0^2/T^3$.

Each constant translated axis has zero Haar divergence.
A derivative on its velocity mask costs at most
$C\ell^C\alpha^{-1+9/50000}$ per transition by the cutoff
bound and (6). The remaining divergence gives the Haar
Laplacian in (5). Replacing the true collar derivative by
the degree-twelve one costs at most
$C\ell^C V\alpha^{-1+9/50000}q_0^{12}$.
A derivative of a seed mask in the last term of (10)
costs at most $C\ell^C\alpha^{-2+9/50000+3\lambda_*/2}$
per transition, since the seed sum there costs
$C\ell^C h q_0^2$. For a derivative with masks held fixed,
compare the length-$h$ band gradient with the full auxiliary
gradient on a passing length-$k$ box when $h\le k$.
Within $D_h/4$ of the bond all anchors use that same
interior up to the negligible locality errors unless a
length-$h$ mask in the threefold neighbourhood fails.
Such failures cost at most
$C\ell^C \alpha^{-1} A_* h^4 h^{-3}/k$ per box.
For $h>k$ group by the bond start in the larger patch and
compare the velocity in its interior, keeping the full
gradient there. The union of the two affected neighbourhoods
costs $C\ell^C\alpha^{-1} A_* h/k$ per failed box, using
the same bounds on both sides. These are exactly the two
types in (5). Extending the flat constants to all sites
loses $C\ell^C\alpha^{-1/50}$ per rejected box by (7).
All these powers are within (10). The negatives from the
energy derivative cancel the seeds and then the preceding
centered children, leaving the constants with positive sign
and the last generation bounded by $C\ell^C V\alpha^{-7/2}$.

## 5. Two precision levels

Integrate $\dot U=\alpha^{-1}\mathcal V_p(U)$ from parameter
zero to $p\le2$, writing $\Psi_p$ for this map. The left
side before absolute value in (10) is the derivative of
$p\mathcal F(\Psi_p U)+\log[G_\beta(\Psi_p U)\operatorname{Jac}
\Psi_p(U)]-\int_0^p c(v)\,dv$. Its displacement is at most
$2\alpha^{-1}\ell^{-3}$ per link. Thus $J(1;\Psi_p U)\le
J(1/2;U)$ by the product telescope for every tested rectangle.
Also $\Psi_p(\mathcal G_K)\subset\mathcal G_{2K}$, including
the coarse edges in the original gauge. Use (9),(10), the
area formula and (8) on the full upper integral. For the lower
integral restrict to the image of $\mathcal G_K$ and apply
perimeter (4). Since $q_0^2/T^3\le C\ell^C\alpha^{-3-3\epsilon}$
and $r^{-4}(1+\log\ell)\le C\ell^9\alpha^{-4}$, both logarithms
in the second line of (1) differ from $\int_0^p c(v)\,dv$
by at most $C V\ell^C\alpha^{-3-3\epsilon}$. This proves
that line.

To get the first line, retain in $c_s$ just the constants from
the initial seeds. They are independent of $p$ because every
force in (5) vanishes at identity. For any later constant of
length $k$, every earlier length in its history is $\le k$.
Each child step and the final normalized constant multiplied
by $k^4$ cost at most $C\ell^C k^{3/2}/\alpha$ relative to
the incoming size. For the final step take $a_0=k$ in the
iteration. There are now at least two factors. Pay any
additional factors at the worst length $T$ as in (7), so
the cost per anchor after restoring units is bounded by
\[
 C\ell^C k^{-4}(k^{3/2}/\alpha)^2\alpha^{9/50000}
            \le C\ell^C\alpha^{-199/100}.
\]
The history count is a fixed power of $\ell$. This proves
the first line of (1) without identifying an extensive scalar
with the vacuum normalization.
