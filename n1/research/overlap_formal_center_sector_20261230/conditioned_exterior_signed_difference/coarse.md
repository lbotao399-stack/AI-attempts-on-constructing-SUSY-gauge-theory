# Joint comparison by coupling outside growing masks

Use the notation and assumptions of CM (conditioned_matched_average,
51077b86d69e8984500aeeac676e66995771dbd7), in particular its
README and prediction (S6), at the first node $m=m_*$ and $k=2$.
PI denotes protected_index_weight, 2e90ae4cc365489f5bd511cdacfdc84745e7ccce,
and CE denotes conditional_excess_counts, 93a114007a00833e22d218fd022e851dee9551d4.
Retain every hard factor of the clipped one-Majorana law and both
index signs of $\mathcal I$ where distinct. Use the fixed protected
restriction of $\mathcal A$ throughout. The estimates using smooth
anchors below use CE/obstruction (X3)'s assumptions including
retention of the stated tubes. All estimates are within each flux
and at fixed physical side.

We give a joint bound involving local soft spectral weights and
a hard Green operator. We also prove an obstruction on the actual
integrated law. For small randomly translated masks almost none
of the two laws can be paired on a common exterior, even with
arbitrary correlated fillings. Large masks are allowed in the bound.
The spectral cost there remains open.

## Coupling with the original marginal weights

Set $F_T=Q U+v_2$ on side $T$ as in (S6), including its signed
tables and its clipping convention. Denote the requested difference
by $\mathfrak F=E_m F_\mathcal I-E_m F_\mathcal A$. First draw the
design $S$ and common string $H$ with their joint matched law, of
density
$$
  p_\mathcal I(H)p_\mathcal A(H)/P(m)
$$
against uniform designs and strings. Conditional on these data, let
$\lambda_T=P_T(\cdot\mid H_S=H)$ with the full original density.
Use **any coupling** of $\lambda_\mathcal I,\lambda_\mathcal A$,
writing the joint fields $X,Y$. These have exactly the matched
marginals including $S$. With $\mathbf E$ including all draws,
$$
 \|\mathfrak F-\mathbf E[U(X)-U(Y)]\|_{\rm AC}
       \le C m\log N\,(m\alpha)^{3/2}=o(1).                      \tag{K1}
$$
Indeed each of the exterior averages is preserved separately and
(S6) applies under the original matched law before any recoupling.
This does not give an (S6) conditional estimate in a new coupling.

For example, take increasing link masks $W_1\subset\dots\subset W_p$,
the last containing every link. They may depend on $S,H$ and an
independent auxiliary seed. Denote by $c_i$ the mass of the minimum
of the two exterior marginals off $W_i$ given the data and seed
(minimum of densities against their sum), with $c_0=0$. There
is a coupling that pairs a fraction $c_i-c_{i-1}$ at step $i$,
agreeing everywhere off $W_i$. Starting with the original conditional
measures, project the two remaining submeasures to this exterior.
Pair their common part with identical exterior and conditionally
independent fillings from the remaining submeasures. Remove the paired
marginals and continue. Each previously paired mass has identical
projection to the current exterior on both sides. Subtracting that
same measure from both arguments of a minimum subtracts it from the
minimum, proving the stated fractions. The last step exhausts both
sides. All disintegrations can use Borel kernels on finite products
of compact groups. In particular no density on an exterior sampled
from one event is assigned to the other without accounting for the
mass it can actually supply.

## Comparing the two spectra at a pairing step

Let $D_Z$ be the original normal four-AP half-overlap,
$A_Z=D_Z^\dagger D_Z$ on the full complex spin-color space, and
$P_Z(u)=\mathbf1_{[0,u^2]}(A_Z)$. Write $n_Z(u)=\operatorname{Tr} P_Z(u)$.
These counts include all complex multiplicities and all kernels.
For a nonempty mask $W$ of agreement **outside** the mask, put
$K=e^{-\kappa\,{\rm dist}(\cdot,W)}$ using endpoint distance and
PI/determinant (D3). Thus $\Delta=D_Y-D_X=K L K$ with
$\|L\|\le C_*$. Define
$$
 \ell_Z(u)=\operatorname{Tr} K^2 P_Z(u),\qquad
 J_Z=\|K\,\mathbf1_{(4t^2,\infty)}(A_Z) A_Z^+ K\| .
$$
Here $+$ denotes the pseudoinverse. In particular $J_Z$ tests only
singular heights above $2t$. For $s=t\sqrt{1-x}$ we have
$$
 \begin{split}
 \int_0^1 (n_X(s)-n_Y(s))_+\,dx
 &\le B(X,Y;W)\\
 &:=3 C_*\,\frac{\sqrt{\ell_X(t)\ell_Y(2t)}}{t}
                +4 C_*^2\, \ell_X(t) J_Y.                       \tag{K2}
 \end{split}
$$
The first summand uses a single inverse power of $t$ for
interactions with the other field's low space. The second pays
for failure of projection into that space. These two effects
are distinguished even when both spectra have arbitrarily close
or exactly coincident heights.

To prove it put $P=P_X(t)$, $Q=P_Y(2t)$ and compare forms on
$\operatorname{ran}P$. With $G$ self-adjoint on this subspace,
$$
 \begin{split}
 P Q(A_Y-s^2) Q P
 &\le P(A_X-s^2)P+G+t^2P(1-Q)P,\\
 G&=P(D_Y^\dagger QD_Y-D_X^\dagger QD_X)P .
 \end{split}
$$
This drops $-PD_X^\dagger(1-Q)D_XP$ and uses $s^2\le t^2$.
Expand $G$ using $D_X^\dagger Q\Delta+\Delta^\dagger Q D_Y$.
Normality and Hilbert–Schmidt Cauchy give
$$
 \|G\|_1\le3 C_* t\sqrt{\ell_X(t)\ell_Y(2t)}.
$$
Indeed $\|PD_X^\dagger\|,\|QD_Y\|$ are bounded by $t,2t$
respectively, $Q$ commutes with $D_Y$, and
$\|Q\Delta P\|_1\le C_*\|QK\|_2\|K P\|_2$.

For a unit $D_X$ eigenvector $v$ in $P$ with eigenvalue $z$,
$(D_Y-z)v=\Delta v$. Every $D_Y$ eigenvalue $w$ outside $Q$
satisfies $|w-z|\ge|w|/2$. Therefore
$$
 \|(1-Q)v\|^2\le4\|A_Y^{+1/2}(1-Q)\Delta v\|^2
                     \le4 C_*^2 J_Y\|K v\|^2 ,
$$
where the power is the square root of the pseudoinverse.
Sum over an orthonormal eigenbasis of $P$.

Finally, let $E=G_++t^2P(1-Q)P$. Every negative subspace of
$P(A_X-s^2)P+E$ maps injectively under $Q$ into a negative
subspace for $A_Y-s^2$. By min–max the directed count loss
at almost every $x$ is bounded by the count lost on adding $E$
to the compression of $A_X$ on $P$. Integrate the ordered
eigenvalue displacements over $s^2\in[0,t^2]$ and divide by
$t^2$. The cost is at most $\operatorname{Tr} E/t^2$ since
each eigenvalue moves upwards. This gives (K2).

### Removing a few influential directions in the estimate

For any $u$ let $\ell_Z^{[d]}(u)$ be the sum of the squared
singular values of $K P_Z(u)$ after the largest $d$ are omitted.
Also write $R^{[d]}(X,Y)$ for the analogous tail sum of
$(1-Q)P$. Another bound for the left side of (K2) is
$$
 4d + 3 C_* t^{-1}\sqrt{\ell_X^{[d]}(t)\ell_Y^{[d]}(2t)}
                      + R^{[d]}(X,Y).                             \tag{K3}
$$
No slot is deleted from the law or from $U$.

Indeed restrict the trial space inside $P$ to vectors $v$ for
which $v$ is perpendicular to the first $d$ right singular
directions each of $KP$ and $(1-Q)P$ in $P$, and both $QD_Xv$
and $QD_Yv$ are perpendicular to the first $d$ right singular
directions of $KQ$ in $Q$. Use as many as present. This costs
at most $4d$ in codimension, hence at most $4d$ in integrated
count by interlacing with the original compression. In the two
terms of the trace-norm estimate for $G$ one can now insert the
smaller $Q$ projection next to $\Delta$ and restrict the input
of $\Delta$ to the smaller $P$ space. The trace of the compressed
$P(1-Q)P$ is at most $R^{[d]}$. Apply the same form proof on
the trial space. For $d=0$ the untrimmed leakage bound above
recovers (K2). It would generally be unjustified to replace
$\ell_X(t)$ by its trimmed value in that leakage proof because
an arbitrary smaller trial space need not be $D_X$-invariant.

For a version depending only on the individual spectra and
spatial weights one may also use (K3) with $R^{[d]}$ **replaced**
by $4C_*^2J_Y\ell_X^{[d]}(t)$. The proof needs a separate
absorption. Put $B=(1-Q)P$, $R=D_Y^+(1-Q)$ and let $P'$ drop
only the top $d$ right directions of $KP$ from $P$. Then
$B=R\Delta P+RB D_XP$ by normality. Since
$\|R K\|^2=J_Y$ and $\|R\|\le1/(2t)$,
$$
 \begin{split}
 \|BP'\|_2^2
 &\le 2C_*^2 J_Y\ell_X^{[d]}(t)+\tfrac12\|B\|_2^2\\
 &\le 2C_*^2 J_Y\ell_X^{[d]}(t)
                         +\tfrac12(\|BP'\|_2^2+d)
 \end{split}
$$
using $\|D_XP'\|\le t$ and $\|B\|\le1$. Thus the leakage on
$P'$ costs at most $4C_*^2 J_Y\ell_X^{[d]}(t)+d$. Impose
the two $Q$ constraints above but omit the restriction on
right directions of $(1-Q)P$. This costs at most $3d$ total
codimension, leaving the same $4d$ after the leakage charge.

## An integrated bound and a size obstruction

Let $B_*(X,Y;W)$ be the minimum of (K2)'s bound, (K3)'s
bounds including its variant, and $n_X(t)$ (use infima over
the countable choices). All are nonnegative and measurable.
One may also take the minimum with $C |W|\log N+N^{-20}$
by CM/exchange (S1)'s rank proof, applied directly to counts.
For a cubical box of side $R$ containing the mask endpoints,
one further choice is
$$
 C(R^4+R^3\log N)+N^{-20}.
$$
Indeed in CM/coarse (E2)'s polynomial subtraction for $D_Y-D_X$,
enlarge the initial site space to the whole box with dimension
$O(R^4)$. Under one Wilson stencil this space maps into itself
plus the outer boundary layer of dimension $O(R^3)$. Thus its
images under all powers up to $j$ are contained in the box
space plus the first $j$ iterates (starting with power zero)
of the boundary layer, by induction. Multiplication by the fixed
chirality matrix preserves this dimension bound. Take $j=O(\log N)$
to norm error $N^{-40}$, use rank interlacing and the ramp
Lipschitz error $O(VN^{-40}/t)$ as in (S1).

Under the nested coupling let $W$ be the mask at the realized
pairing step. Then
$$
 \boxed{\quad
 \|\mathfrak F-x\|_{\rm AC}
 \le \tfrac14\mathbf E\big[B_*(X,Y;W)+B_*(Y,X;W)\big]+o(1).
 \quad}                                                          \tag{K4}
$$
The correction is the function $x\mapsto x$, since
CM/coarse (E1) has forced correction $-k_T x/2$ and $r-h=2$.
The remaining derivative difference is $(n_X(s)-n_Y(s))/4$
almost everywhere. This proves (K4) from (K1). It is the
**joint signed** exterior comparison. The two baselines and
the two innovations are not separately bounded by (K4).

For instance a sufficient local test for bounded right side
uses the sampled masks of this procedure. Put
$L_Z=\ell_Z(2t)/t$ and $H_Z=tJ_Z$. Bounded second moments
of $L_Z,H_Z$ on both sides suffice, by (K2) and Cauchy.
These are integrals of individual fields against their actual
paired-step submeasures. In this test the hard Green operator
is allowed to grow like $1/t$ in root mean square. Alternatively
one can measure the trimmed spectral tails and leakage in (K3).
On any discarded collection of steps pay the integrated fallback
cost, for instance $\sum_i C|W_i|\log N\,(c_i-c_{i-1})$ there
averaged over the initial data, plus $N^{-20}$. Neither that
cost nor the local test is asserted uniformly bounded. In
particular a bound on the soft trace by a constant alone does
not cancel $t^{-1}$ in (K2).

There is a limitation independent of the spectral tests. Write
$E(Z)=\sum_p(1-\operatorname{Tr}((-1)^{B_p} Z_p)/2)$.
On the actual first-node matched law there are constants such
that on either side
$$
 \Pr_m\{ E(Z)> C V/\beta\}\le e^{-cV},\qquad
 E_m E(Z)\le C'V/\beta.                                           \tag{K5}
$$
Here and below use the tube assumptions specified above.
To see this, cancel the common factor $e^{6\beta V}$ and use
the undivided clip $\prod_j\max(t,\sigma_j)$, equivalent after
normalization on each event. The convolution factors of the
gauge density are at most one. For the upper tail reserve
$e^{-\beta E(Z)/2}$ and integrate with the other half, using
only the $(1,\nu)$ faces for $\nu=2,3,4$ starting at
$x_1=0,\ldots,N-2$. Fix every link in direction 1 and the
transverse links at $x_1=0$. Integrate transverse links in
decreasing $x_1$, each then entering one retained face with a
Haar-preserving change of variable, regardless of $B$. Each
integral costs at most $C\beta^{-3/2}$ by the three-dimensional
Haar ball bound on $SU(2)$ and the quadratic chord deficit.
The log of the resulting bound apart from the reserved tail is
$$
 -\tfrac92(V-N^3)\log\beta+O(V)
              =-\tfrac92 V\log\beta+O(V).
$$

For the denominator use the smooth-anchor balls of CE/obstruction
(X3), this time fixing the links of a spanning tree by endpoint
gauge rotations before restricting the remaining $3V+1$ links
to balls of radius $c/\sqrt\beta$ around the corresponding anchor.
This is a Haar disintegration by successive endpoint rotations.
The transformed links have the same corrected deficits and
adjoint spectrum. The index is unchanged on the tube and
PI/geometry (G2) excludes the specified protected removals
because every eligible $o(\beta)$-edge region has energy $o(1)$
there. We use this argument for the stated restrictions, or
assume retention of these gauge-saturated tubes explicitly.
The log Haar volume is $-\tfrac92 V\log\beta+O(V)$.
The corrected face weights cost $O(V)$ in negative log after
the common cancellation. The floor costs at most
$O((1+V/\beta^2)\log N)=O(V)$ on potentially small heights,
by the smooth count and $O(\beta^{-1/2})$ norm perturbation.
The remaining slots retain at least half their reference
heights at $O(V)$ total log cost as in (X3). This proves the
matching denominator rate. The matched marginal costs at most
$q^m/P(m)=\exp(o(V))$ by CM/probes (P1). Reserving a sufficiently
large constant in the threshold proves (K5), including its
expectation by $E\le12V$.

Take any fixed shape $W_i$ of $w$ links translated uniformly
and independently of the matched data (other masks may also use
this translation). Then the maximum pairable mass satisfies
$$
 \mathbf E c_i\le \min(1,C w/\beta),\qquad
 c_i=0\quad\text{if } w<576\pi^2.                                \tag{K6}
$$
Indeed let $R$ be the union of four-cubes containing a mask
edge, $|R|\le8w$. Write $E_R$ as in PI/geometry (G2), counting
one quarter of the 24 incident deficits per cube. On any pair
agreeing off $W_i$, different absolute indices force
$E_R(X)+E_R(Y)\ge48\pi^2/25$. Each cube costs at most
$6/(2\cdot120^2)=1/4800$ per field, proving the zero assertion
even without a random translate. For the integrated bound,
the whole paired mass through step $i$ agrees off $W_i$.
Bound its regional energy by that of the full two marginals,
which given $S,H$ do not change with the translation. The mean
over translates of $E_R$ is $|R| E/V$. Apply (K5).
There is no conclusion for masks placed adaptively on the
observed curvature from this averaging argument.

### Checking that the common part can really be positive

In every binary class use CE/obstruction (X1)–(X3)'s fixed
Dirichlet box and exteriors $\mathcal H_N$, with its specified
removals. Let $\gamma_T$ be the original (before matching)
exterior marginals restricted to this tube. By the proof of
(X3), not merely its two probability bounds,
$$
 b=\int \min(d\gamma_\mathcal I,d\gamma_\mathcal A)
     =\exp[-9V\log N+O(V\log\beta)] .
$$
Indeed on the same projected tube of Haar volume at least
$\exp[-9V\log N-O(V)]$ each exterior density is at least
$e^{-CV}$ using its own witness balls after the common
cancellation, with denominators at most one. The upper bound
is immediate from (X3). The floor $t$ lies in (X3)'s range.

For designs whose rank inputs avoid the box, the full string is
a function of this exterior. Such designs have uniform fraction
$1-O(m/V)$ because the conditional ranks use only incident
face data and the box is fixed. Split the above common mass
as $b=\sum_H b_H$ by string. Put
$a_T(H)=P_T(H_S=H)$ before matching. The common exterior
mass on the tube at this mask, averaged using the matched
weights of $S,H$, is at least
$$
 \frac{q^m}{P(m)}\sum_H b_H \min(a_\mathcal I(H),a_\mathcal A(H))
 \ \ge\ \frac{b^2}{P(m)}
$$
per such design against uniform design measure. This follows
by multiplying each normalized exterior density by the matched
string probability, then using $a_T(H)\ge b_H$ and Cauchy.
An upper bound after averaging all designs is
$q^m\gamma_\mathcal I(1)/P(m)$, with $\gamma_\mathcal I(1)$
the mass of the tube. By the bounded-count argument following
(X3), $n_X(t),n_Y(t)=O(1)$ there, so (K4) has a bounded cost
per such pair. This verifies nonempty overlap under the real
weights, but that particular contribution is negligible.
At the other extreme the full mask pairs everything, with no
automatic small spectral cost. The missing input is simultaneous
coverage and spectral control on the intervening scales, or
another cancellation entirely. No failure of the signed bound
or of the physical row estimate follows from (K6).

## A sharper cost on growing masks by controlling the high-energy faces

The factor $1/\beta$ in (K6) can be improved for masks through
$c\beta/\log\beta$. Here use the original pressure inputs of CM,
including the pure comparison in F/pressure (3), with F =
n1/research/overlap_d11_nonexact_center_flux_20261226 and A =
n1/research/overlap_adjoint_20261205 at the pinned main input.
Write $s_*=(1+\log\beta)^{33}\beta^{-3/2}$,
$e_p=1-\operatorname{Tr}((-1)^{B_p}Z_p)/2$ and, for a sufficiently
large fixed $D$, put
$$
 \delta_\beta=D\log\beta/\beta,\qquad
 E^>(Z)=\sum_p e_p\mathbf1_{\{e_p>\delta_\beta\}} .
$$
We obtain on each first-node matched marginal
$$
 E_m E^>(Z)\le C V s_*/\beta,\qquad
 \Pr_m\{E^>(Z)>C V s_*/\beta\}\le e^{-c V s_*}.                    \tag{K7}
$$
The extensive error in the pressure comparison is paid here.
It would be inadequate as a multiplicative bound for a single
local probability.

**Untwisted pure estimate.** Tile the periodic torus by side-two blocks
of $2^4$ unit four-cubes, with $M=N/2$
blocks per axis. Put $E_{B'}$ equal to the sum of the unit cube
energies in one block, here indexed by $B'$ to distinguish
it from the binary background. For every subset $\mathcal B$
of blocks and $0<\theta<1$ fixed,
$$
 \mathbb E_{g,0}\exp(\theta\beta\sum_{B'\in\mathcal B}E_{B'})
 \le (\mathbb E_{g,0}\exp(\theta\beta E))^{|\mathcal B|/M^4}
 \le e^{C_\theta|\mathcal B|}.
$$
This is the multiple-mark version of
A/pure_charge_susceptibility_reflection (2). For clarity, in one
axis view each slab as marked on its own entire transverse subset
of blocks. The slab kernel on the two transverse boundary arrays
is positive trace class by splitting at the middle plane. Its
marks match under reflection because each marked block extends
through the slab, with the same unit-cube energy fractions on
both halves. The two copies of a half kernel are adjoints,
using inversion-invariance of the face weights and square roots
of the boundary tangential weights. The half kernels are
Hilbert–Schmidt by boundedness at finite cutoff. Schatten Hölder
bounds the cyclic trace of the $M$ slab kernels by the geometric
mean of the traces with one slab pattern repeated $M$ times.
Divide by the unmarked partition. Repeat in the other three axes
on each of those patterns. Each original block now contributes
exponent $1/M^4$ on the all-marked partition ratio or on one
according to its mark. The last inequality follows from the pure
Haar upper and lower estimates of (K5) at inverse couplings
$(1-\theta)\beta$ and $\beta$ with trivial anchor. One can
equivalently use the tree and temporal-face estimate in
A/massless_source_action_range (2).

Each face contributes one quarter of its energy in each incident
unit cube. Therefore
$E^>\le\sum_{B'} E_{B'}\mathbf1_{\{E_{B'}>\delta_\beta/4\}}$.
For $0<\lambda<\theta<1$, expand the product over blocks using
$$
 e^{\lambda\beta u\mathbf1_{\{u>\delta_\beta/4\}}}
 \le 1+e^{-(\theta-\lambda)\beta\delta_\beta/4}
                      e^{\theta\beta u},\qquad u\ge0.
$$
The subset estimate bounds its expectation by
$(1+e^{C_\theta}\beta^{-(\theta-\lambda)D/4})^{M^4}$.
Choose $(\theta-\lambda)D/4\ge4$. This gives log moment at most
$CV\beta^{-4}$ for the untwisted pure $E^>$.

**Flux and matched transfer.** Apply the tile comparison of
F/pressure §2, (5) at $j=0$, to the pure partition integral tilted
by $e^{\lambda\beta E^>}$. After shifting each face factor by
the same divisor $e^\beta w(1)$ as there, the tilted factors
are still at most one since $\lambda<1$, and at least the
original shifted factors. They are central and inversion invariant.
Move $B$ to the double wrap by link lifts. Split each axis into
two tiles of side $N/2$. Dropping the crossing factors bounds the
shifted integral by the product of the sixteen uncharged open
tile integrals with the tilt. Conversely the untwisted tilted
integral is at least this product times $e^{-C(1+\beta)N^3}$.
Indeed choose a heaviest bin of all boundary tangential links
of one tile at fixed sufficiently fine mesh, losing at most
$e^{C N^3}$ as a factor. Take independent draws from that bin
and reflect the tiles in alternating orientations. Integrating
the crossing links near one gives crossing faces uniformly
inside the positive collar, at cost $e^{C(1+\beta)N^3}$ as a
factor as in (5). All internal weights with the tilt are carried
exactly. This argument requires no continuity at the tilt threshold.

For the **untilted** normalization use F/pressure (3),
$|\log(G_B/G_0)|\le C(V(1+\log\beta)^{16}/\beta^2+(1+\beta)N^3)$.
Consequently $\log\mathbb E_{g,B} e^{\lambda\beta E^>}\le CVs_*$.
Use Cauchy with CF/probes (H1) for $P_T$ at exponent $\lambda/2$,
and then $q^m/P(m)=\exp(o(Vs_*))$ on the matched marginals.
This proves (K7) by Jensen and exponential Markov. None of these
steps identifies twisted and untwisted measures.

**Paired contribution.** On an agreeing pair of (K6), the two
regional energies together contain at most $96w\delta_\beta$ from
faces below or at threshold, using $|R|\le8w$ and six total face
fractions per cube on each side. For $w\le c\beta/\log\beta$
with sufficiently small $c$, at least half the required joint
energy must therefore come from high faces. Repeat the translation
average in (K6) with the high-face fractions alone. This proves
$$
 \mathbf E c_i \le C w s_*/\beta .                                  \tag{K8}
$$
In particular the entire cumulative signed contribution through
step $i$ in the recoupled score difference of (K1) has norm at most
$$
 \left\|\mathbf E\big[\mathbf1_{\{\mathrm{step}\le i\}}
                           (U(X)-U(Y))\big]\right\|_{\rm AC}
 \le C w^2 s_* .
$$
Indeed every earlier pair agrees outside $W_i$ as well, so pay the
rank fallback at this one scale plus the unit correction in (K4),
times (K8), using $\log N=O(\beta)$. For cubical masks with
$w\asymp R^4$ and endpoints in a box of side $O(R)$ the bound
improves to $Cw^{7/4}s_*$ by the boundary dimension estimate.
It vanishes for $w=O(\beta^\gamma)$ with $\gamma<3/4$ in general
or $\gamma<6/7$ for such boxes. The estimates concern the
recoupled full-score difference after (K1). They do not insert
a pairing-step event into the original posterior predictor.
This controls an actual, potentially nonempty part with no
additional spectral hypothesis. By (K8) the paired fraction
there itself tends to zero. The large remaining fraction,
and in particular the full requested order-one comparison,
remains unresolved.
