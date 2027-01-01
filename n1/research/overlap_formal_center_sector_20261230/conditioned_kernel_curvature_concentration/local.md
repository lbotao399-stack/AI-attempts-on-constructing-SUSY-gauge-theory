# A local trace bound from signed averages of the links

Use SD = conditioned_exterior_signed_difference at
09ccd76a858ba8696a23f844847ec09f1d4e8987, in particular ball (L1)
and root (R1)–(R3). Retain the actual signed shifts with four AP
seams, the adjoint mass-one Wilson kernel $H$, its original
$D=(1+\Gamma\operatorname{sign}H)/2$ and
$\Pi_u=\mathbf1_{[0,u^2]}(D^\dagger D)$. Count complex slots,
including the entire kernel. All estimates in §§1–3 are deterministic
on the closed corrected collar. They do not require a gap for $D$.

## 1. What to measure on the original links

Let $1\le R\le N$ be integral, $0\le u\le1$. Choose site frames
on $B_{7R+1}(z)$ and extend them arbitrarily. Write $A(x)$ for
the tuple of four **signed matrix differences**
$$
 A_\lambda(x)=\mathbf1_{B_{7R}(z)}(x)
 \left[g_x^{-1}\operatorname{Ad}U_\lambda(x) g_{x+\lambda}-I\right]
$$
with $g_x\in SO(3)$. Here signed means that cancellation takes
place before the norm. Spin signs are common to both terms of
the operator comparison below. For $\ell=2^j\le R$ write
$$
 A_j(x)=\ell^{-4}\!\sum_{v\in\{0,\ldots,\ell-1\}^4} A(x+v),\qquad
 b(x)=\sum_{2^j\le R}2^j\!\sum_{v\in\{0,2^j\}^4}|A_j(x+v)|^2 ,
$$
using a fixed Euclidean matrix norm throughout. All arguments
are periodic. Define
$$
 \mathcal M_R(z)=\min_g \sum_x b(x)^4 .
$$
This is a continuous gauge-invariant observable by compactness.
It is also invariant under changes of central lifts. Only links
with tails in $B_{7R}(z)$ enter. Then
$$
 \boxed{\quad
 \operatorname{Tr}(\mathbf1_{B_R(z)}\Pi_u)
    \le C\big[1+(Ru)^4+\mathcal M_R(z)\big].
 \quad}                                                           \tag{L4}
$$
One can take the minimum with SD (L1). A simpler upper bound
for the cost in any chosen frame is
$$
 \mathcal M_R(z)^{1/4}\le
        16\sum_{2^j\le R}2^j\Big(\sum_x |A_j(x)|^8\Big)^{1/4}.       \tag{L5}
$$
This is Minkowski in $\ell^4$. In particular oscillations of
amplitude $R^{-1/2}$ can have bounded cost if their multilinear
effects of order two and higher have size $O(1/R)$ and their
signed averages decay sufficiently fast. Section 5 gives an
actual instance. No frame of this quality on typical fields
is assumed.

## 2. Signed resolvent estimate

Work in the chosen frame. Use the free signed shifts $T_i$
and $L_f=\sum_i(1-(T_i+T_i^*)/2)$. Write $H_f,D_f$ for the
free Wilson kernel and half-overlap with the **same** AP signs.
Set
$$
 \mu=\max(u,R^{-1}),\qquad B_f=(L_f+\mu^2)^{1/4}.
$$
We have $\|B_f\|\le C$, $\|B_f^{-1}\|\le\mu^{-1/2}$. The free
kinetic bound $L_f\le14D_f^*D_f$ follows from
A/plaquette_low_mode_count (2)–(3) with $W=0$. These operators
commute with $B_f$ since the signed free shifts commute. Hence
$$
 \|B_f v\|\le C\big(\|B_f^{-1}D_f v\|+\sqrt\mu\|v\|\big).          \tag{L6}
$$
For $T^p$ a product of free shifts and $v$ arbitrary,
$$
 \sum_{2^j\le R}\frac1{2^j}\sum_{p\in\{0,2^j\}^4}
       \|(1-T^p)v\|^2\le C\|B_f v\|^2 .                            \tag{L7}
$$
On a simultaneous eigencharacter with phases $k_i$ put
$\xi^2=\sum_i(1-\cos k_i)$. The numerator multiplier is bounded
by $C\min(1,2^{2j}\xi^2)$ by telescoping. Splitting at $2^j\xi=1$
sums to $C\xi$, bounded by $C\sqrt{\xi^2+\mu^2}$.

Put $V=H-H_f$ in this section only. Let $V_0$ retain just the
perturbed hops at links with tails in $B_{7R}(z)$, including
both directions. This is a sum of terms with coefficient
$A_\lambda$ or its adjoint, a free shift and fixed spin matrices.
Use resolvents $G=(\zeta-H)^{-1}$ and $G_f=(\zeta-H_f)^{-1}$
on fixed disjoint rectangular contours around the two spectral
intervals in $[-13,-1/\sqrt2]\cup[1/\sqrt2,13]$ with positive
distance from them and from the imaginary axis. These intervals
apply by A/gauge_weight §1, F/anchors and the November Wilson gap.
Both resolvents have uniformly exponentially decaying site blocks.
Indeed conjugate the kernel by a weight
$e^{a\,\mathrm{dist}(\cdot,y)}$. Each of the eight hops changes
by at most $e^a-1$ in norm. For fixed small $a$ the Neumann bound
on the conjugated resolvent proves the claim from column $y$.

The exact resolvent identity gives, on inputs $v$ supported in
$B_{6R}(z)$,
$$
 (G-G_f)v=G_f V_0 G_f v + G_f V_0 G V_0 G_f v
                            + O_{\ell^2}(e^{-cR}\|v\|).            \tag{L8}
$$
Indeed the omitted terms are $G(V-V_0)G_f v$ and
$G_f(V-V_0)G V_0 G_f v$. The factors preceding the first outside
hop when acting on $v$ have exponentially decaying blocks, by
convolution, and that hop is at distance at least $R-1$.
Row and column sums give the error. This expansion uses only
the two gapped endpoint kernels. It does not need a gapped
operator made by splicing their links.

Let $J$ be the largest dyadic index in (L5), and put
$$
 d(x)=b(x)+|A_J(x)|,\qquad
 W(x)^2=\sum_y e^{-c'\mathrm{dist}(x,y)}d(y)
$$
for fixed sufficiently small $c'>0$. For every fixed short free
shift $S$ (including identity), and $F=G_f$ or $G_f^*$, we have
$$
 \|\sqrt d\, S F f\|\le C\|Wf\|,\qquad
 \|B_f S F f\|\le C\|B_f f\|.
$$
The first follows by weighted Cauchy in each exponentially decaying
row, the second by commutation. Fixed spin matrices on these legs
cost only their norms, also in the following estimates.
By Young's convolution inequality and the support of $A_J$
of size $O(R^4)$,
$$
 \sum_x W(x)^8\le C\big(1+\sum_x b(x)^4\big).                       \tag{L9}
$$
Indeed $|A_J|^4\le C(2^{4J}|A_J|^8+2^{-4J})$ on that support.
The shifts in $b$ include zero. In particular $|A|^2\le b$.
The second term in (L8) between $w$ and $v$ thus costs
$C\|Ww\|\|Wv\|$ by applying this bound to the two outer legs.

For the first term only, telescope the **signed** coefficients,
$$
 A=A_J+\sum_{j<J}(A_j-A_{j+1}),\qquad
 A_j(x)-A_{j+1}(x)=\frac1{16}\sum_{p\in\{0,2^j\}^4}
                         [A_j(x)-A_j(x+p)] .
$$
The terminal term costs $C\|Ww\|\|Wv\|$. For each difference
write the free resolvent legs including any short shifts as
$f,h$ on the left and right. In a term
$\langle f,(A_j-A_j(\cdot+p))h\rangle$, translate both
legs of the second summand by $T^{-p}$. The seam signs cancel
in their product. The result is bounded by
$$
 \|(1-T^{-p})f\|\ \||A_j|h\|
   +\||A_j|T^{-p} f\|\ \|(1-T^{-p})h\| .
$$
The same argument works for an adjoint coefficient. Cauchy with
weights $2^{-j}$ on the differences uses (L7) on one side and
$b$ on the other, since
$\||A_j|T^{-p} f\|=\||A_j(\cdot+p)| f\|$.
Integrate (L8) on the contours with weights $+1,-1$ for the
sign, and include $\Gamma/2$ on the left. We obtain for all $w$
and $v$ as in (L8)
$$
 \begin{split}
 |\langle w,(D-D_f)v\rangle|\le C\big(
  &\|B_f w\|\|Wv\|+\|Ww\|\|B_f v\|+\|Ww\|\|Wv\|\\
  &+e^{-cR}\|w\|\|v\|\big).
 \end{split}                                                       \tag{L10}
$$
This is where the second variation and the signed first variation
enter separately. Discarding signs at the first variation would
charge a fourth power of the original links' deviations.

## 3. From the form to a local trace

For any nonnegative scalar multiplier $w$,
$$
 \#\{j:s_j(w B_f^{-1})\ge\lambda\}
       \le C\lambda^{-8}\sum_x w(x)^8 \qquad(\lambda>0).            \tag{L11}
$$
Here $s_j$ are decreasing singular values indexed from one.
Indeed the heat estimate of SD/ball applied to $L_f+\mu^2$
gives a site diagonal trace at time $t$ bounded by $C t^{-2}$
since $\mu\ge1/N$. Thus the spectral count of $B_f^2$ through
$y$ on each diagonal block is bounded by $C y^4$, by majorizing
the indicator by $e\,e^{-B_f^4/y^2}$. Integrating these counts
gives $\operatorname{tr} e^{-t B_f^2}(x,x)\le C t^{-4}$.
For clarity use the map
$f\mapsto e^{-t B_f^2/2}(w/\lambda)f$ into $L^2(dt)$.
Its singular values are those of $wB_f^{-1}/\lambda$.
Restricting the input multiplier at each $t$ to
$t(w/\lambda)^2\le1/4$ gives norm at most $1/2$ by contraction
and integration. The rest has Hilbert–Schmidt norm squared at
most $C\sum_x(w(x)/\lambda)^8$ by integrating the diagonal heat
bound from $\lambda^2/(4w(x)^2)$, with zero cost at $w(x)=0$.
The unit-or-larger singular space now gives (L11).

Fix a sufficiently small numerical $\eta>0$. Let $P$ project
onto the right singular directions of $WB_f^{-1}$ of size
$\ge\eta$. By (L9)–(L11),
$M=\operatorname{rank}P\le C(1+\sum_x b(x)^4)$.
Impose on $v$ supported in $B_{6R}(z)$ two linear conditions
$$
 P B_f v=0,\qquad P B_f^{-1}(D-D_f)v=0 .
$$
Their joint codimension is at most $2M$. The first ensures
$\|Wv\|\le\eta\|B_f v\|$. By the second one may compute
$\|B_f^{-1}(D-D_f)v\|$ by testing (L10) with
$w=B_f^{-1}f$, $Pf=0$, $\|f\|=1$, hence $\|Ww\|\le\eta$.
Absorb the resulting $C(2\eta+\eta^2)\|B_f v\|$ into (L6).
The exponentially small remainder costs at most
$C\mu^{-1/2}e^{-cR}\|v\|\le C'\sqrt\mu\|v\|$. Thus
$$
 \|B_f v\|\le C\big(\mu^{-1/2}\|D v\|+\sqrt\mu\|v\|\big).          \tag{L12}
$$
Restricting only the input could miss a large output in (L10).

Write $a_{i,j}=s_j(\mathbf1_{B_{(i+1)R}(z)}\Pi_u)$ padded
with zeros. For $0\le i<5$ and $j>M$ we claim
$$
 a_{i,5j}\le C(R\mu)^{1/2}j^{-1/8}a_{i+1,j}+C e^{-cR}.              \tag{L13}
$$
Take $\phi$ one on $B_{(i+1)R}$ and taper linearly to zero
at distance $(i+3/2)R$, and put $P'=\mathbf1_{B_{(i+2)R}}$.
For $v=\phi\Pi_u f$ impose the two conditions of (L12).
Exclude the first $j-1$ right directions of
$\mathbf1_{B_{6R}} B_f^{-1}$ from $B_f v$. By (L11) this gives
$\|v\|\le C R^{1/2}j^{-1/8}\|B_f v\|$. Also exclude the first
$j-1$ right directions of $P'\Pi_u$ from each of $f,D\Pi_u f$.
The total codimension is at most $2M+3(j-1)<5j$.

For unit $f$ in this trial space, normality gives
$\|P'D\Pi_u f\|\le u a_{i+1,j}$ and
$\|v\|\le\|P'\Pi_u f\|\le a_{i+1,j}$.
As in SD/ball, exponential decay of $D$ gives
$\|[D,\phi]\|\le C/R$ and
$\|[D,\phi](1-P')\|\le C e^{-cR}$ by the half-radius buffer.
Consequently $\|D v\|\le C\mu a_{i+1,j}+Ce^{-cR}$.
Use (L12), absorb polynomial factors in the exponential and
apply min–max. This proves (L13).

Five iterations give
$a_{0,3125j}\le C(R\mu)^{5/2} j^{-5/8}+C e^{-cR}$ for $j>M$.
Only $O(R^4)$ values can be nonzero. Sum squares as in SD/ball,
charging the first $3125J'$ at unit cost, where
$J'=1+M+\lceil(R\mu)^4\rceil$. The rest costs at most
$$
 C (R\mu)^5 (J')^{-1/4}+C R^4 e^{-2cR}\le C' J'
$$
by monotonicity in groups of 3125. The squared sum is the
trace in (L4). Minimize over frames to conclude.

## 4. The actual kernel origin

Set $R=\lfloor\beta\rfloor$, and use the full majority-kernel
root $\tau_Y$ of SD/root (R2) in the protected field $Y$. Its
opposite-chirality half-trace $u_Y$ satisfies, pointwise even
with extra kernels,
$$
 \Big\|\sum_{w\in B_R(z)}u_Y(w,\cdot)\Big\|_{\rm AC}
 \le\tfrac12\operatorname{Tr}(\mathbf1_{B_R(z)}\Pi_t).
$$
This uses monotonicity in $x$ and vanishing at zero. As $Rt=o(1)$
along the stated cutoff path, for every $H\ge1$ the part of the
same-field mean rooted at $\mathcal M_R(z)\le H$ is bounded by
$C(1+H)$ in AC norm. The cross mean restricted to the same roots
is $o(\beta^{-1/100000})$ by SD (R4) and positivity. Thus this
part of the signed reading is controlled with no typicality
assumption. On the remaining roots (L4) can still be minimized
with SD's local energy bound and any of its other upper tests.

For example, an explicit sufficient hypothesis for the **whole**
same-field local term is the following in some measurable frames
allowed to depend on $Y,z$. Use the actual matched law of SD (R1),
including the hard determinant and fixed removals. For some $p>1/2$
require
$$
 E_m\sum_z\tau_Y(z)\sum_x|A_j(x;Y,z)|^8
       \le C R^4(\beta^{-4} 2^{-8p j}+\beta^{-8})\quad (2^j\le R).             \tag{L14}
$$
Indeed use Minkowski also in the joint law of $Y,z$ in (L5).
The fourth root of the mean cost is bounded by
$C R\beta^{-1}\sum_j 2^{(1-2p)j}+C R\beta^{-2}\sum_j 2^j=O(1)$.
The additive term allows an uncanceled mean of order $\beta^{-1}$. The same proof works on
restricted roots with the corresponding indicator on the left.
At $p=1/2$ this argument gives a fourth power of a logarithm.
A spatial moment bound with uniform $z$ cannot simply replace
the kernel-weighted bound.

## 5. An integrated example on every protected index class

The following verifies a strict separation of the two local costs
on actual fields. One harmless extension of (L4) will be useful.
When $5R\le N$, set
$$
 \mathcal M_R^+(z)=
 \min\Big(\mathcal M_R(z),\min_{z'\in B_{4R}(z)}\mathcal M_{5R}(z')\Big).
$$
By inclusion and positivity (L4) and the bounded-root result of
§4 hold with $\mathcal M_R^+$ and a changed constant.

Use the fixed-smooth inputs of PI/diffuse §1 (F3), and exactly
the CM restrictions excluding eligible repairs of $o(\beta)$
links as in CE/obstruction (X3). For each of the 64 labels and
each protected sign there exist measurable events $\mathcal T$
on that side, with constants independent of the cutoff, such that
$$
 \begin{split}
 e^{-CV}\le\Pr_m(Y\in\mathcal T)&\le e^{-cV},\\
 \text{for every }Y\in\mathcal T\text{ and every }z,\qquad
 \mathcal M_R^+(z)&\le C,\qquad
       \mathcal E_R(z)\ge c\,\beta^3 ,
 \end{split}                                                       \tag{L15}
$$
where $V=N^4$, $m=m_*$, $R=\lfloor\beta\rfloor$ and $\mathcal E_R$
is SD/ball's sum of squared plaquette maxima. In particular (L4)
is bounded at the genuine protected origin throughout this set.
This example concerns the cost of the local count estimate.
There is no lower bound on the local trace or on the continuum
response in (L15). Its contribution to the integrated local mean
is exponentially small.

**Reference.** Take the protected smooth anchor $Q$ of PI (F3).
Locally its represented links in smooth frames differ from identity
by $O(N^{-1})$ and its corrected face chords are $O(N^{-2})$.
Work on a fixed finite atlas of the smooth adjoint bundle over
the physical torus in unit-side coordinates, using smaller charts
still covering the torus, with a uniform positive Lebesgue number.
These local estimates also follow directly by bounded connection
coefficients on the chart closures and exact short transports.
Central lifts do not affect them. Choose finitely many smooth Lie
algebra sections $s_l$ with $\sum_l |s_l|^2\ge c>0$ everywhere,
using local unit generators multiplied by smooth partition functions
supported inside charts.

Choose a fixed period $P$, a power of three larger than the number
of sections, hence dividing $N$ eventually. Use independent
mean-zero real functions $f_l$ on the cyclic period, for example
differences of distinct coordinate indicators from a common one.
Here independence means linear independence. Their forward
differences are also linearly independent. At every positive
direction-two link with tail $x$, multiply $Q_2(x)$ on the left by
$$
 \exp\!\left[\beta^{-1/2}\sum_l f_l(x_1)s_l(x/N)\right].
$$
Use the corresponding fundamental Lie algebra in that site's
frame. The formula is covariant under site frame changes. All
other links stay at the anchor. Call the result $Q'$.
In any one smooth chart the represented deviations of $Q'$ are
$$
 \beta^{-1/2}\mathbf1_{\lambda=2}
          \sum_l f_l(x_1)\operatorname{ad}s_l(x/N)+O(\beta^{-1}),
$$
uniformly, since $N^{-1}=o(\beta^{-1})$.

On any $P$ consecutive direction-one sites, the squared represented
chords of the $12$ faces sum to at least $c/\beta$.
Indeed freeze the smooth sections at the first site. To first order
the plaquette deviations are $\beta^{-1/2}$ times the corresponding
linear combination of the forward differences of $f_l$, with
error $O(\beta^{-1}+P/(N\sqrt\beta))$. The least eigenvalue of
the Gram matrix of those differences is positive. The Lie algebra
adjoint map is injective, so the lower bound follows in Frobenius
and hence operator norm. All these short rows fit smooth charts
eventually, including at coordinate cuts. The bound persists
under arbitrary fundamental link perturbations of chord
$\le c_0/\sqrt\beta$ for fixed sufficiently small $c_0>0$ by
telescoping the four factors. Inside any $B_{8R}(z)$ there are
at least $c R^4/P$ disjoint such rows by inscribing a coordinate
box. Their starting vertices for individual plaquettes count
in SD's plaquette maxima. This gives the lower bound in (L15).

Throughout these perturbations every corrected chord is
$O(\beta^{-1/2})$. The index stays that of $Q$ by the Wilson
gap along the short paths, and PI (G2) forbids all the stated
low-energy repairs since the regional energy on $o(\beta)$
links is $o(1)$. The gauge density is strictly positive eventually.

**A large fraction on the scale of the logarithm.** Disintegrate
product Haar by fixing the links of a spanning tree to their
values at $Q'$ as in SD/coarse (K5). In this gauge restrict
each of the $3V+1$ other links independently to a Haar ball of
radius $c_0/\sqrt\beta$ around its value at $Q'$. First use
normalized independent sampling in those balls, before inserting
the weights. The represented expectations differ from the central
values in the balls by $O(\beta^{-1})$ by inversion symmetry of
the multiplicative noise and a bounded second derivative.
Tree links are deterministic.

For any fixed center and radius $R'=5R$ use the chosen smooth
frame of $Q$ on the enlarged ball. It can be fixed independently
of the sampled perturbations. At side $\ell=2^j\le R'$ the mean
of the truncated tuple average $A_j$ has size at most
$$
 C(\beta^{-1/2}/\ell+\beta^{-1}).
$$
Indeed on each direction-one row the intersection with the
truncation ball is an interval in unwrapped coordinates for
large $N$. Periodic mean-zero partial sums are uniformly bounded.
Summation by parts against the smooth sections costs
$O(1+\ell/N)$ there, before division by $\ell$.
For the centered average the eighth moment is at most
$C\beta^{-4}\ell^{-16}$. In the scalar eighth-power expansion
every surviving index occurs at least twice, giving at most
$C(\ell^4)^4$ tuples before division by $\ell^{32}$. Use finitely
many components. These bounds include the deterministic tree links.
The support at each scale has size $O((R')^4)$. Applying (L5) and
Minkowski in probability, the fourth root of the expected cost
in this specific frame is bounded by
$$
 C R'\sum_{\ell=2^j\le R'}\ell
           [\beta^{-1}\ell^{-2}+\beta^{-2}+\beta^{-1}\ell^{-4}]
 \le C' .
$$

Use centers of a grid by partitioning each axis into intervals
of $R$ sites and one possibly shorter interval, taking initial
corners. Every site lies within $4R$ of a center. Each event of
cost above a fixed $H$ at radius $5R$ depends only on links in
a ball of radius $35R+1$. Its dependency degree amongst the grid
events is at most a fixed $D_0$, since the off-tree variables are
independent. Take $a_0=1/[2(D_0+1)]$ and $H$ large enough that
each event has probability at most $a_0(1-a_0)^{D_0}$ by Markov.
The probability all events are avoided is at least
$(1-a_0)^{O(V/R^4)}$. Indeed by induction the conditional probability
of each event given avoidance of any others is at most $a_0$.
First condition on avoidance of the non-neighbors, preserving its
probability, then divide by the conditional probability of avoiding
the at most $D_0$ neighbors, at least $(1-a_0)^{D_0}$ by the smaller
conditioning sets. With no neighbors only independence is needed.
This proves the assertion by the chain rule.

**Original probability.** Take $\mathcal T$ to be the gauge
saturation of the closed ball selections just described with
all grid costs at most $H$ in those frames. It is compact.
After tree fixing the remaining gauge freedom is one root rotation,
transported by the fixed tree to every vertex. All these rotations
are Lipschitz with constant one in the root chord by conjugation.
Thus a net of $O((\sqrt\beta/c_0)^3)$ root rotations and off-tree
balls enlarged by a fixed factor suffice for an upper bound on
its Haar volume. The lower bound needs only the original ball
selection. Both index and the two inequalities in (L15) are
invariant under the saturation.

Use the undivided clip $\prod_j\max(t,\sigma_j)$ on this fixed
event of the index, and cancel the gauge factor $e^{6\beta V}$
as in SD (K5). The resulting density is at most one and at least
$e^{-CV}$ on the selected fields. For the gauge part use the
chord bound and continuity of the convolution at identity.
For the clip the operator perturbation from $Q$ is $O(\beta^{-1/2})$
by the endpoint resolvent bound. PI (F3) puts at most
$C(1+V/\beta^2)$ complex slots within twice this perturbation
of zero. They cost $O((1+V/\beta^2)\log N)=O(V)$ in negative log
by the actual floor $t$. The others retain at least half their
anchor heights and their total log cost is $O(V)$ by integrating
the $CVu^4$ count of nonzero anchor slots against $du/u$.

The normalization on $\mathcal A$ is
$\exp[-(9/2)V\log\beta+O(V)]$ by SD/coarse (K5), independently
of $c_0$. The off-tree balls have product Haar volume between
$(c c_0^3\beta^{-3/2})^{3V+1}$ and
$(C c_0^3\beta^{-3/2})^{3V+1}$, allowing the fixed enlargement
in the upper bound. The grid avoidance and root net cost $e^{o(V)}$
as factors. Choosing $c_0$ sufficiently small in the upper bound
and then keeping it fixed proves the probability assertions of
(L15) **before** matching.

For completeness the first-node match changes the protected
field marginal by a uniformly small relative error, including on
events of this size. For any fixed valid bin vector on $Y$, the
number $K$ of matching labels among the $d=V/8$ candidates with
$X$ is binomial $(d,1/q)$ under the pure corrected law on $X$ by
CF/probes. For $\epsilon=C\sqrt{q s_*}=o(1)$, with
$s_*=(1+\log\beta)^{33}\beta^{-3/2}$, Chernoff gives
$$
 \Pr_{G}(|qK/d-1|>\epsilon)\le2e^{-\epsilon^2 d/(3q)} .
$$
Use Cauchy and CF (H1) with large enough $C$ to obtain a bound
$e^{-c V s_*}$ under $P_\mathcal I$, uniformly in the prescribed
vector. Averaging the uniform design given both fields multiplies
by $q^m\binom Km/\binom dm$. On the good event this is
$1+O(m\epsilon)$ by its falling factors, since $mq/d=o(\epsilon)$
and $m\epsilon=o(1)$ at $m=m_*$ by the CM exponents.
On the exceptional event use $q^m=\exp(o(Vs_*))$.
Normalize by the resulting mean over $Y$. This proves
$$
 \frac{d\Pr_m(Y\in\cdot)}{dP_{\mathcal A}}
       =1+O(m\sqrt{q s_*})                                        \tag{L16}
$$
almost everywhere and completes (L15). Interchanging the roles
gives the same statement for the minimal side. The estimate is for
the field **after averaging the design and the other field**.
It does not bound an individual conditional table or a signed
difference of two extensive scores in absolute units.

The example and trace estimate supply no proof of (L14) for
the full protected marginal. There remains the possibility of
concentration at roots where both the signed averages and the
local curvature are large. The long-distance part of SD (R5)
is a further issue.

## 6. Stopping before the largest scale

For any $0\le j_0\le\lfloor\log_2 R\rfloor$ let $b_{\le j_0}$
be the same square sum through $j_0$. One may replace the cost
in (L4) by
$$
 \mathcal B_R(z)=\min_{g,j_0}
     \sum_x\big[b_{\le j_0}(x)^4+|A_{j_0}(x)|^4\big].              \tag{L17}
$$
Indeed use $d=b_{\le j_0}+|A_{j_0}|$ in (L9) without
estimating the terminal term via $2^J\asymp R$.
Telescope only up to that scale. Every estimate in (L10)
through (L13) is uniform in this choice. This permits a
different stopping scale at each marked field and site.

For the sufficient matched moment estimate (L14) at
$R=\lfloor\beta\rfloor$, it already suffices to verify it
through the **first** dyadic scale
$2^{j_0}\ge\beta^{1/(2p)}$. This lies below $R$ eventually
for $p>1/2$. Indeed by Cauchy in the joint law and on the
$O(R^4)$ support, the terminal fourth-power sum costs at most
$$
 C R^2\left(E_m\sum_z \tau_Y(z)\sum_x
                   |A_{j_0}(x;Y,z)|^8\right)^{1/2}
 \le C R^4\beta^{-4}.
$$
The earlier part is bounded by the proof after (L14).
In particular at $p=1$ only scales up to order $\sqrt\beta$
are needed. This remains a condition on the actual
kernel-weighted law.
