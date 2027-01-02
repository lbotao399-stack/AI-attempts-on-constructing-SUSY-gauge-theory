# The sign fixed by the current pair

OpenAI Codex, 2027-01-01. Use
[the spatial balance §§4–5](../../research/overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md).
For the two-point smoothness needed here we use Fourier
localization with stress shells at the scale of the
separation. This avoids sharp-time assumptions.

## 1. Point kernels from the integrated identities

Take a four-space limit with bounded deficits. The
parameters may converge from different starting points
in a compact subinterval of the real band. The estimates
through [shells](shells.md) and [scale §§1–3](scale.md)
apply to such a sequence. Indeed all requirements on
finite-level projections, densities, lifts, common
continuation and the two-point tests were bounds on
the full band or subsequence choices. At fixed period
the individual cutoffs can still be taken on a common
depth subsequence before sending the period to infinity.
An equivalent diagonal for distinct input subsequences
is described in selection below.

At level $q$ of the first integration take a fixed number
of separated tests scaled by $a_q$, in bounded scaled
boxes, on the lower labels. We will use a bound
$C P_q^C$ for these expectations **in unit coordinates**,
with one factor $\|f\|_{C^{R_0}}$ for each scaled input,
where $R_0$ is independent of the number of labels.
Here $P_q$ is as in short §1. For precision, use
$R_0=10$ in the estimates (increase by one if an
explicit derivative is taken outside the enlarged
columns). This assertion uses only the estimates of
short §§2–3 on products of individual tests. At the
initial lift and in the linear map through top $9/2$
two derivatives of the profile suffice by jetmaps (1)
in the single-label units of fixed §1. Extra profile
derivatives in the label cost at most one. In a joined
set the labels have separated compact supports. Use
their evaluated arrays and **no** Taylor projection of
their joint test, so products are bounded by the product
of these individual norms. The fixed lower terms in the
repetition argument need only this bound per slot. The
singleton translation correction is bounded in the same
norm by short §3. This proves the assertion. In (1) of
short use $M_{s,q}=L^{q-s}$ and $c_w=1$ for the upper
bound on singleton growth, by fixed §2. The below-$q$
linear total norm gains $L^{-2.9}$ per step and gives
the same $14/5$ margin on repetition.

The fixed currents and stress in the first quotient are
$a_q^{4-w}$ times unit-coordinate labels with bounded
coefficients modulo equations, $w=7/2,4$. Here is a
justification which avoids accumulating $.01$ losses
per stress insertion. The first scaled null planes converge
to the free ones by the rank comparison of fixed §2
and equality of dimensions by identification. Transport
the mixed identities to the first separated fields using
identification (4). The scaled current direction tends
to the free $S$ line by the same $T$-divergence test
in short_rank §3. The physical normalization on the
mass field is unchanged, so the proof of low (3)
applies at each large first level. In particular the
absolute scale of the current divided by $a_q^{1/2}$
in free units is bounded above and below. By a detecting
matrix on the first even quotient as in inversion §3,
the separated shell $\bar QJ$ then has bounded scaled
coefficients. Its symmetric tensor after removing
improvements does too, by the two independent free
curls in tensor §2. The free units from wick (5) cost
at most $C P_q^C$ to express in the above unit-coordinate
bounds. All stress representatives are centered. Centering
in the scaled comparison has the same bound because
the singleton mean has it. Thus the product on fixed
fields costs at most $C P_q^C\prod a_q^{4-w}$
times the individual test norms. The same estimate
for any fixed separated boxes at arbitrary translates
with separation bounded below follows from the several
group estimate of jetlimits §§2–4 on the separated
fields of fixed §2, with one cell offset avoiding all
faces. No upper bound on the distances between those
boxes enters this latter estimate.

In a two-current test near separated points $x,y$ put
$a_q\le |x-y|< L a_q$ when the distance is small. Use
smooth cutoffs in two disjoint balls in these units,
equal to one on the smaller balls, with room for
any fixed number $k$ of nested smooth plateaux about
either cut-off support. Take the joint Fourier coefficients
using period a fixed multiple of the scaled box, and let
$M$ be the maximum frequency modulus. In the variable
and component realizing $M$ integrate by parts $k$
times. A derivative of the enclosed field can be
replaced by the shell of $\Theta$ with a gradient on
one plateau by shells §3. This is valid **as numbers**
for the current and its derivatives, since the
additional one-point value is odd. Repeated applications
use disjoint nested annuli. In scaled coordinates each
gradient costs $a_q^{-1}$ canceled by the derivative
conversion $a_q$. Derivatives landing on the fixed
cutoffs cost only constants. The two remaining oscillatory
profiles cost $(1+M)^{2R_0}$ in the preceding bound,
independently of $k$. Thus the coefficients of the
localized rescaled density, including the inverse
Jacobian $a_q^{-8}$, cost
\[
          C_k a_q^{-7}P_q^{C_k}(1+M)^{2R_0-k}.
\]
For distances bounded below repeat at a fixed radius
using the translated bounds. The number of frequencies
below $M$ is $O((1+M)^8)$. Taking $k$ arbitrarily
large and identifying the localized distribution by
the smooth test expansion proves smoothness of
$G_{\nu\mu;\alpha a}(x-y)=\omega(\bar J_{\nu a}(x)
J_{\mu\alpha}(y))$ at separation, and
\[
 |\partial^l G(z)|\le C_{\epsilon,l}
                 \min(1,|z|)^{-7-l-\epsilon}.                     \tag{1}
\]
The ball radii in scaled coordinates can be fixed
independently of $k$ by shrinking the spaces between
successive annuli. Nothing here differentiates a test
at a coincident point.

## 2. A spatial balance

Put $g_\nu=\sum_{\alpha a}(C\gamma_4)_{\alpha a}
G_{\nu4;\alpha a}$. Inversion on the vector indices
cancels and opposite chiralities give $g(-z)=-g(z)$.
It has zero divergence away from zero and outward
flux $-2m=2e$ since the normalized inward flux is
$m t^4$ and the spin contraction gives two.
For real smooth compact $\phi$ in the spatial unit ball
with $\int\phi^2=1$ put $\chi=\phi*\phi(-\,\cdot)$ and
\[
 A_R(t)=\int\chi(\mathbf z/R)g_4(t,\mathbf z)\,d^3z
                       \qquad(t>0,\ R\ge1).
\]
This is nonnegative. In fact smear the two positive
spin components of $J_4$ at time $t/2$ with
$R^{-3/2}\phi(\cdot/R)$ and sum their reflected norms.
The vector reflection minus sign cancels by inversion.
Use smooth time approximants and (1) at the positive
separation. Cauchy–Schwarz on unequal time translates
gives $A_R((t+s)/2)^2\le A_R(t)A_R(s)$. For fixed $R$
the function is bounded for $t\ge1$ by (1).
Consequently it is nonincreasing, by iterating this
inequality on successive equal increments, including
the case of a zero.

Write $\chi_R(\mathbf z)=\chi(\mathbf z/R)$,
$h(s)=\sum_{j<4}\int g_j(s,\mathbf z)\partial_j\chi_R(\mathbf z)
\,d^3z$, and use $h_f$ for the restriction to
$|\mathbf z|>1$. Then $h$ is even, and $h(s)=A_R'(s)\le0$
for $s>0$ by conservation. Integrate the divergence of
$\chi_R g$ between the planes $\pm t$, removing the
cylinder $|s|\le1,|\mathbf z|\le1$. For $t>1$ this gives
\[
  2A_R(t)-2e=2\int_0^1 h_f(s)\,ds+
                        2\int_1^t h(s)\,ds+O(R^{-2}).
\]
The cylinder error uses $\chi_R=1+O(R^{-2})$ there.
Since $|\nabla\chi_R|\le C\min(1/R,|\mathbf z|/R^2)$,
(1) on the unit ball and the sign of $h$ give
$h_f(s)\le C_\epsilon R^{-2}s^{-3-\epsilon}$
for $0<s\le1$. On its actual domain $h_f$ is smooth
and even through zero, with second derivative $\le C R^2$
in modulus by the translated bound in (1). Use its
upper bound at $s_1=R^{-4/5}$ plus $2 C R^2 s_1^2$
on the initial interval, and integrate the first bound
above $s_1$. This proves
\[
    0\le A_R(t)\le e+C_\epsilon R^{-2/5+\epsilon}\qquad(t\ge1),
                      \qquad e\ge0 .                              \tag{2}
\]
Only the four-space sign has been proved. No sign is
assumed for a finite period.
