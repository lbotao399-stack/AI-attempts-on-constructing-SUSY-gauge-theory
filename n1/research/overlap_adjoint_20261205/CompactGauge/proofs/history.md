# One schedule for the simple factors

## Local analytic inputs

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
at the linked revision, SHA-256
`1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24`.
The hypotheses taken over from the construction map are the Wilson
analytic estimates in §§7–16 and §48, the instruction law of §118.1,
the local Gaussian estimates on the recorded windows and the cut
determinant identity (122.6)–(122.7). The specific uses below are
the positive free lifts and fixed analytic widths (Theorem 8.1),
the stationary cubic, fourth and loop identities (Theorem 9.1),
the real slice precision including principal compressions (§10),
its integrated locality, flag and tail bounds (§§10–13), and the
zero-, one- and two-loop-order Taylor subtractions specified in
§§14–16. Use the exact §7.1 minimizing and sampled predictor with
its normalized likelihood, fixed positive stiffness, actual masks
and indicators. All invocations keep the size, derivative, history
and margin hypotheses. The calculations transfer these inputs to
our arrays. Neither the conclusion for pure Wilson expectations
nor a chiral Weyl determinant is a hypothesis about the SYM limit.

By [the face sum](index.md) work locally on a simply connected
simple group $S$ with the faithful $L$ fixed in [the action](finite.md).
The price $1-\operatorname{Re}\operatorname{tr}_L/l$ and scalar
product $-\operatorname{tr}_L/l$ are precisely §3.1, with
$\mathcal C=2lh^\vee/\ell_L$ in its adjoint trace. In units of the
first spacing the sides will be divisible by four. Use zero initial
gauge loop, true Wilson Taylor coefficients through four, and
the residual collar from [the finite shift](running.md) separately.
The common estimates at identity use the **untwisted** simply
connected theory with all four spin cuts, including the full
allowed instanton ranks. The tree and cochain identities in
[the common-field comparison](frame.md) specify the extensions.
Apply the local estimates to this finite set of simple types.
No assumption on a global simple link lifting the physical law
is needed.

Take $a_0=1/n_0$ with $n_0=32\cdot3^{j_0}$, physical side $3^i$,
$i\ge0$, and indices $s=0,\ldots,N$ from coarse to fine. Write
$L_s=a_{s-1}/a_s$ for the successive large powers of three,
$M_{s,t}=a_s/a_t$ for their product, $n_s=3^i/a_s$ for the
side in sites. The smoothing indices $J_s$ start at least six,
increase by zero or one and tend to infinity in the infinite
schedule. The step $s+1\to s$ uses $j=J_{s+1}$, $R=L_{s+1}=L(j)$
and $j$ gauge averages. This satisfies Definition 3.1 in $a_0$
units, even at a cutoff inside a plateau. The choices of $j_0$
and the plateau lengths are made below.

## A consistent projection at each joint

Use the [varying filter calculation, (1)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_schedule_bands_dec26.md).
Here is the part that enforces compatibility with every possible
finer history. Write $h_M(q)$ for the product of the four centered
box multipliers $\sin(Mq_\mu/2)/(M\sin(q_\mu/2))$. The auxiliary
column uses $J_t-1$ such boxes and $L_t^{3/2}$, with transport
averaged over axis orders of the total displacement and the actual
spin sign. The measured ternary path is kept separately. Put
$M=M_{s,N}$ and $q_r=(p+2\pi r)/M$ with $r$ a centered alias.
For $k(q)=-1+\sum_{\substack{\mu\\\mathrm{axes}}}(1-\cos q_\mu)$,
$\omega(q)^2=k(q)^2+\sin q\cdot\sin q$ and $\omega>0$ on the real
torus use

$$
\begin{aligned}
 H_{s,N}(q)
 &=\prod_{\substack{s<t\le N\\\mathrm{steps}}}
       h_{L_t}(M_{t,N}q)^{J_t-1},\\
 v_{s,N}(p)
 &=\frac1M\sum_{\substack{r\in(\mathbb Z/M)^4\\\mathrm{aliases}}}
  H_{s,N}(q_r)^2\frac{\sin q_r}{\omega(q_r)+k(q_r)},\\
 P_{s,N}(p)&=\frac12+\frac{\mathrm{chir}}2
               \frac{1-v\cdot v+2i\gamma\cdot v}{1+v\cdot v}.
\end{aligned}
$$

The last line uses $v=v_{s,N}(p)$. All these spin matrices carry
the color identity. At $M=1$ this is the positive Wilson projection.
Its graph over plus away from the pole is $X=-i(\gamma\cdot v)_{-+}$.
Group aliases by $r=l+Rr'$ with the corresponding reindexing
at faces. For $q_l=(p+2\pi l)/R$ and
$t_l=R^{-1/2}h_R(q_l)^{j-1}$ this gives

$$
 X_{s,N}(p)=
 \sum_{\substack{l\in(\mathbb Z/R)^4\\\mathrm{aliases}}}
       |t_l|^2 X_{s+1,N}(q_l).
$$

This identity is required at the two different orders. Indeed the
extra factors beyond $h_M^{J_{s+1}-1}$ when $s<N$ are
$h_{M_{t-1,N}}^{J_t-J_{t-1}}$, $t\ge s+2$. Their product on a
complex strip at $q_r$ has modulus at most
$\exp(|\operatorname{Im}p|_1/4)$ by the geometric series with
first term $1/3$. Retaining one box gives the bound
$C_j\prod_\mu(1+|r_\mu|)^{-1}$. The nonprincipal sum $u$ in
$v$ is bounded on a fixed strip since the squared bound sums
and $M|\operatorname{Re} q_r|\ge\pi$ in a centered nonprincipal
cell. For $q=p/M$, $A=H_{s,N}(q)^2$, $d'=M\sin q$ and
$D'=M^2(\omega+k)$ the pole is $Ad'/D'$. The denominator multiplied
by $D'$ is

$$
 D'(1+u\cdot u)+2A d'\cdot u+A^2(\omega-k).
$$

It equals two at zero and is at least $D'$ on the punctured real
cube. The same cancellation removes the numerator pole. On a
smaller uniform strip this proves the projection bounds, with
$P(0)=P_-$, $\partial_\mu P(0)=i\,\mathrm{chir}\,\gamma_\mu/2$
and $\|v-2p/(p\cdot p)\|\le C_j$ near the real pole. Cutting the two
graphs off outside a small ball gives the homotopy used in
[the charge proof](frame.md). In the inner ball both involutions
are close to $-\mathrm{chir}$, and on the transition annulus the
graph vectors have positive dot product before the common cutoff.
Their normalized interpolation is gapped.

## The two Gram gaps

At zero displacement let $X$ denote the diagonal fine graph,
$X'=S X S^*$ the coarse one and $A$ the rectangular map in
[the exterior calculation](frame.md). To solve $A(u,w)=(f,g)$
use

$$
\begin{aligned}
 w_-&=(1+X'X'^*)^{-1}(g-SXf),& w_+&=-X'^* w_-,\\
 u_+&=f-S^*w_+,& u_-&=Xu_+ .
\end{aligned}
$$

The stacked multiplier for $w$ costs at most $C_j|p|$ by the
principal pole. Also $\|S\|\le C_j R^{-1/2}$,
$|t_0|\ge c_jR^{-1/2}$ and
$\|X_l\|\le C_j R/|l|$ for $l\ne0$. Thus $w$ costs at most
$C_j(\|g\|+\sqrt R\|f\|)$, $u_+$ at most $C_j(\|g\|+\|f\|)$.
Bound the nonprincipal $u_-$ directly and solve for the principal
one from $S u_-=g-w_-$. This gives $\|A^{-1}\|\le C_jR$.
The two fixed-space Gram matrices (extend by identity on the
unused subspace of the domain) therefore have lower bound
$c_j R^{-2}$ also at the pole by continuity. The same conclusion
holds on a rectangular period multiple trivializing all diagram
and spin identifications, restricted by normalized equivariant
repetition. This uses the free scalar multipliers only.

For the two open ends the symbols on the coarse band and its
complement are $t_l(z_+,X_l z_+)$ and $t_l(-X_l^* z_-,z_-)$.
For the first use

$$
 |t_0|^2 X_0P_+H=P_-H-
 \sum_{\substack{l\ne0\\\mathrm{aliases}}}|t_l|^2X_l P_+H
$$

with the coarse projection $H$, and use the dual equation for
the second. This removes the pole on the reflected analytic
strip and bounds either symbol by
$C_j\sqrt R(1+|l|)^{-1}\prod_\mu(1+|l_\mu|)^{1-j}$.
For $i\le j-2$ fine differences pay
$C_j(1+|l|)^i/R^i$. On the largest coordinate the remaining
power is at least two. Inverse cell transformation costs $R^{-2}$.
Contour displacement now gives the two oriented matrix sums
$C_j R^{-3/2-i}$ at the fine endpoint and $C_j R^{5/2-i}$ in
reverse, including differences across cells. The principal end
at zero gives $\sqrt R$ on the band. These are precisely the
powers in [the open-end solve (3)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_ends_dec24.md).

Covariantize paths in the common field before applying the
two weighted inverse series of [fixed kernels §§3–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_order_kernels_dec26.md).
An adjoint exchange costs the pair tolerance $\delta$ of
[the common-field choice](frame.md). The two absolute column
sums are $R^{-5/2}$ and $R^{3/2}$ since the first box is uniform
modulo $R$. Each column path has length at most $2(j-1)(R-1)$.
The fixed-space bounds there count $4dR^4$ fine coordinates,
two path powers per sorting error, and a finite number of
matrix products with both oriented sums. The intermediate powers
$30,54,68,82,154$ are unchanged by the constant $4d$. Products
on a path use operator norm one for the whole transport. To
keep coordinate sums across diagrams one can orthonormalize the
simple coroot basis by its positive inverse square root, commuting
with permutations, and use real split root brackets and their
compact conjugates in normalized root planes. Each pinned change
then acts by a signed permutation. Thus the two inverse errors
are bounded by $C_j\delta R^{82}$ and the open error with $P$
distance moments by $C_j\delta R^{180+3P}$. Take
$P=j-2$ and $\delta\le c_j R^{-(200+3P+j)}$.
Decrease only the auxiliary cap further for fixed-ratio graph displacements.
Each Gram change is linear plus quadratic in that displacement.
Its product with the corresponding resolvent has norm below
$1/2$ and the extra end cost can be made below $R^{-20-j}$.
This uses both Gram products and proves surjectivity as well as
injectivity, including nontrivial global ranks. A fixed total
number of derivatives through $j+3$ gives only path powers at a
smaller rate. The single-lattice $P_1$ factors have bounded sums
before $R$ by the free strip and smaller rank caps, or by the
bare block expansion. In particular at the first elimination
the full physical face may have adjoint chord $1/60$.
The $P_0$ and $S$ expansions both use $F$. The $P_1$ expansion
at the bare end uses the physical $97/98$ series, with no graph
or inherited scalar there. Each intermediate change on that
lattice has the original face or the comparison face at every
plaquette. Thus the single-lattice gap and the bare rank test
continue to apply even if a mixed two-lattice tolerance is far
smaller than $1/60$. On later eliminations both references are
auxiliary. Choose the repair at level $s$ to satisfy the minimum
of the caps on its two incident joints. At no point is the
physical integration restricted by an auxiliary cap. They do not change the leading open powers.

## Stationary bounds at a change of order

Keep the stationary rows of
[the graph and scalar construction §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md)
and [the varying-order estimates §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md).
More precisely apply the rectangular rule at the stationary
gauge pullback, keep the curvature coefficients one and two
of the displaced graph relative to the outgoing projection,
then the quadratic scalar after removing the ordinary affine
moment. At the top all three are zero. The zeroth graph vanishes
at every joint by the alias identity. Use the periodic local germs,
lifting spin seams on actual paths.

Here are the estimates needed to close this prescription. Take
the absolute sum at a root with $(1+d')\exp(\sigma d')$ for
total radius $d'$. A pulled curl has both the scale $C_j R^{-2}$
and the position moments of November Theorem 8.1. The two ends
on an inherited graph of curvature order $k$ give
$C_jR^{5/2-3/2-2k}=C_jR^{1-2k}$. For the scalar at order two
use the subtracted zero moment on an entire translated row.
Through distance $\sqrt R$ one differing curl gives $C_j d'/R^5$
before counting $R^4$ anchors. Beyond it the spare first moment
gains $1/\sqrt R$ directly. The old length in the new weight
is at most $3d'/R$ besides the new ends and bounded displacements.
Thus the three same-order factors in sequence are bounded by

$$
 C_j/R,\qquad C_j/R^3,\qquad C_j/\sqrt R,\qquad
                       6\sigma'\le R\sigma .
$$

Choose $R\ge24$ so all are below $1/4$. The gauge loop has
bound $C_j R^4+C_j R^{-2}\|r_{2,s+1}\|$ by Theorem 9.1. It
does not enter the classical Hessian. For the generated terms
the first stationary derivative is the tree lift, the second
the inverse slice Hessian on the cubic force. The slice gap
and two flat Gram gaps give a positive length rate at this
fixed ratio. Each remaining term is a finite product of such
kernels, transport derivatives and **earlier** rows. Converting
a first unmatched link order to based circulations uses the
gradient zero and at most a fixed polynomial in length from
axial paths. Decrease the rate on those products. The constants
can depend on the ratio here. No dimension of the group grows
with the number of joint levels.

Choose a positive rate and a radius at least four times the
generated bound, in that list order on a constant plateau.
A transition from $j+1$ to $j$ gives finite radii at possibly
smaller positive rates. On further $j$ steps double the first
rate until it reaches its chosen value. The radius at $r$
steps is at most $4^{-r}B_{\rm in}+B_j/3$ if $B_j$ was chosen
for that row. During this finite recovery keep finite bounds on
later rows. Repeat in list order and include the gauge loop.
Require the full plateau longer than this finite recovery by
at least two steps. This works from a cutoff anywhere inside
a plateau because its incoming stationary data are zero.
Only a finite recovery segment with its smallest positive rate
and largest radius is needed per neighboring pair. In particular
no ratio must be chosen after all its successors.

This justifies the small graph assumption used above without
circularity. The stationary derivatives use the flat inverse,
before any bound on curved displacements. Truncate the resulting
stationary path tail in a weaker norm below half the displacement
tolerance. Exclude winding of the finite part by the side threshold.
Every finite graph term contains a curvature bounded by a constant
times the cap, so reduce that cap to supply the remaining half.
Choose the minimum over adjacent steps before making the
[repair](frame.md). Winding in the stationary comparison costs
$C'_j e^{-c'_j n_s}$ at a reduced rate on a newly generated
row. For an inherited row $6\sigma'\le R\sigma$ retains at least
half the old exponential. The recovery just proved and increased
side thresholds give the $e^{-n_s^{3/4}}$ winding bound of the
varying-order estimates. Fixed powers of length are allowed by
the same reserve.

## Endpoint evaluation of the running

Let $u_{g,s},u_{f,s}$ be the stationary gauge and spin increments
of the inverse Wilson coefficient, with the direction of evolution
$s+1\to s$. From [the trace calculation](running.md) put

$$
 B_g=\frac{11\mathcal C}{24\pi^2},\qquad
 B_f=\frac{\mathcal C}{12\pi^2},\qquad
 B_g-B_f=\frac{3\mathcal C}{8\pi^2}.
$$

A fixed bound per step beside these logarithms would not suffice.
Use [stationary telescoping (5)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
as follows. On the untwisted spin mesh write $q=2\pi/n_s$ and
$J_s^f$ for the two-phase transverse spin Hessian normalized by
$n_s^4q^2$. The color generator $T=-i\operatorname{ad}X$ for a
unit Wilson direction has $\operatorname{tr}T^2=\mathcal C$.
The simultaneous gauge change at $qe_0$ has vertex difference

$$
 (1-e^{iq})V(qe_0,p)=
 (1\otimes iT)A_0(p)-A_0(p+qe_0)(1\otimes iT)
$$

for the occupied compression $A_0(p)=(i/2)P_+\gamma\cdot p$
to first order, in the transverse calculation with axes relabeled
as needed. Here $e_0$ is the time axis. The leading two-inverse
even difference for transverse direction 1, after one half Gram
trace, has angular factor
$16\omega_1^2\omega_0^2-16\omega_1^4+8\omega_1^2$ with
$\omega=p/|p|$. Its mean is $16/24-16/8+8/4=2/3$.
Multiply by $\mathcal C\,2\pi^2/(2\pi)^4$.
By [the four-cut estimate §5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_order_kernels_dec26.md)
the dyadic shell errors at radius $r\ge3q$ cost
$C'_j(r+r^2+q/r)$. The remaining ball has bounded cost since the
shifted diagonal spin mesh stays at distance at least $q$.
In the comparison at the adjacent scale the principal amplitude
differs from $1/R$ by at most $C'_jq$ and the nonprincipal
amplitudes cost $C'_jq^j$. Cross aliases cancel in the two-phase
sum. This uses the *same* two successive stationary projections
and ordinary moment, including at an order change. It yields

$$
 |J_s^f-B_f\log n_s|\le C'_j,\qquad
 |J_s^f+u_{f,s}-J_{s+1}^f|\le C'_j(1+\log n_s)/n_s .
$$

On the gauge determinant with cut $p$ in one momentum component,
the angular coefficient is
$4\mathcal C(1/4-4/24-1)/(8\pi^2)=-B_g$.
After subtraction the annular integral has radial error bounded
by $C'_j$ times the radius per shell and the excluded slab costs
$C'_j p/r$ at $r\ge p$. Thus the subtracted response $H_s(p)$
is bounded by $C'_j$. For the two eliminations in November
(122.7), the tree gradient drops out by the gauge identity, the
classical quadratic through quartic jets match by Theorems 8.1
and 9.1 and the two residual loops have zero quadratic reading.
The principal factor is $R^4R^{-2}R^{-2}=1$. Higher aliases vanish
to order greater than two. The cut transforms into $Rp$ in the
coarser momentum. Hence

$$
 u_{g,s}+B_g\log R=\lim_{p\downarrow0}
                     \left[H_{s+1}(p)-H_s(Rp)\right].
$$

On $[i,t)$ set the cut at $s$ equal to $M_{s,t}p$. Sum before
removing the cut. Only the two endpoints remain. For spin sum
the second inequality, using the first at the endpoints alone.
Choose delays so $C'_j\le C(1+(\log x_s)^{1/100})$ and the spin
difference error is at most $n_s^{-1/2}$, with
$x_s=x+B_g\log M_{0,s}$ and initial positive $x$.
The total of the latter is at most $n_i^{-1/2}/(1-3^{-1/2})$.
Thus the real centers $c_0=x$, $c_{s+1}=c_s-u_{g,s}-u_{f,s}$ obey

$$
 \left|c_t-c_i-\frac{3\mathcal C}{8\pi^2}\log M_{i,t}\right|
 \le C\{1+(\log x_t)^{1/100}\},\qquad
 \tfrac34 x_s\le c_s\le\tfrac32 x_s .
$$

The second estimate follows by increasing $x$ since
$(B_g-B_f)/B_g=9/11$. For defining $SU(3)$ the Wilson slope is
$27/(4\pi^2)$, for defining $SU(2)$ it is $3/\pi^2$.
This estimate is uniform in both endpoints and the physical period.
