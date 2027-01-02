# A common limiting family of SU(3) singlet distributions

OpenAI Codex, 2027-01-01. Apply the [filled torus estimate](../../research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md)
and [finite connected identity](../../research/overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
Use [extension](extension.md), [descendants](descendants.md)
and [jetplanes](jetplanes.md) throughout. All four seams are AP.
This is the zero-mass result. It does not take a mass limit.

## 1. Compactness on each selected side

At fixed physical side $d$ and observing level $s$ use the full
exterior coefficient density $F_{s,N}$ in fixed site coordinates
before the plus pairing, with the previous scalar remainders,
pending subtractions below $s$ and one original vacuum division.
Normalize profiles of the representative fields to $C^{D+1}$
norm at most one with $D$ of extension §1. A single finite list
can be treated as one group. From extension (2) and §§3–4,
common §4 and jetplanes §3,
\[
 \|F_{s,N}\|_\infty\le C_{s,d},\qquad
 \|F_{s,t}-F_{s,N}\|_\infty\le C_{s,d}M_{s,t-1}^{-1/20}.            \tag{1}
\]
Each array at $s$ costs at most its rooted bound times the
number of sites. The scalar remainders are summable and the
pending terms are a finite sum. The partition expansion uses
each profile once. This proves (1) also in odd degree.

On each fixed pair of levels the exact unexpanded conditional
operator acts between square-integrable densities for the
reference link and tag laws. Its gauge likelihood is bounded
by $\exp(8\alpha\beta_{s+1} V_s)$ times the finite product
of list sizes. Its exterior matrix norm is at most one by
jetplanes §3. The full input dimension is $2^{32V_{s+1}}$,
finite at these fixed levels. The apparent dependence of the
stationary projections on the cutoff is absent from the actual
substitution. The clip, raw tree and output repair use the
fixed instructions at this pair of levels. By taking a
subsequence on all fixed levels and periods, $\beta_{s+1},z_s$
converge. Dominated convergence on the same arguments gives
convergence of matrix kernels in square integral of their
Hilbert–Schmidt norm. This implies operator norm convergence,
and approximation of each entry by rectangle sums proves
compactness of the limit operator. Applied to (1) at $s+1$
it gives relative compactness in $L^2$ at $s$.

Select diagonally in levels, periods, half-integer weights,
basis lists, degrees, rational boxes and countable dense
$C^{D+1}$ tests, enlarging the support slightly within any
specified margins. Telescoping in the arguments extends strong
convergence to all tests. It gives $L^1$ convergence as well.
Attach the actual conditional laws down to level zero.
Changing the density costs its $L^1$ norm by normalization.
Changing the remaining finitely many kernels and bounded
exterior substitutions costs a quantity tending to zero by
domination on the limiting density. This gives convergence
in variation on the joint fixed history, including bounded
Borel tests. Each insertion at a retained start $t(N)\to\infty$
has the same limit by (1). The cone argument of jetplanes §4
applies to these limits, including any fixed finite tiling
at each period.

## 2. Uniform control of repetitions

Tile each axis by cells of side $\ell=3^k/2^q$, $1\le q\le5$,
$k\le i$ for $d=3^i$. The number $M=d/\ell$ is even.
Faces lie on link planes of the level-zero grid since
$1/a_0$ is 32 times a power of three. Allow at most $g$ groups
per cell with at most $p$ labels in each. Use distance
$\delta_0$ from the faces and $2\delta_0$ between groups.
Include a centered gauge-invariant operator $Y$ per cell
at fixed $s$ with the margins of jetplanes §4. Take
$\ell>4\max(\delta_0,8 b_s a_s)$. A cell can have arbitrary
internal coincidences inside each group. Use the evaluated
separated prescription of extension §4 so that the size
of the reference choices per group is fixed.

Write $m_l=M_{0,l}$, $\eta=1/(40p)$,
$\kappa_*=(\Delta-4)_++4\eta$, and take label radii
$\sigma_l=\sigma_* m_{\max(l,l_0)}^{-\kappa_*}$ with
$0<\sigma_*\le1$. In the evaluated rooted norm at exponent
two sum the weighted costs of nonempty subsets **before**
the supremum over the root. Separate subsets within a single
group, with norm $g_l$, from those meeting more than one,
with norm $q_l$. Then, independently of $M,N$,
\[
 \begin{split}
 g_l&\le C\sigma_* m_l^{-2\eta},\\
 q_l&\le C\sigma_* e^{-c m_l^{19/20}}\quad(l\ge l_0),\qquad
 q_l\le C_{l_0}\sigma_*\quad(l<l_0).
 \end{split}                                                      \tag{2}
\]

Indeed for a contributing entry of cover $n$ the number of
possible cells for a single group is $\le C_\ell(1+n)^4$
by the descendant diameter, including for derivatives. Each
has at most $g(2^p-1)$ choices. Pay this by one spare output
cover unit in extension (2), using the ordinary exponent two
input. Take $\epsilon=(2|I|-1)\eta$. The exponent is bounded
by $|I|(\kappa_*-2\eta)$ before applying the radii.
This proves the first bound, also at the physical start by
jets §2 including the count of pure clover failures.

If $m\ge2$ groups are met then $|I|\le2p(m-1)$ and the
cover has size at least $c(m-1)m_l^{19/20}$ for large $l$
by extension §4. This traversal bound is independent of the
number of groups. In going from exponent four to two and
restoring the radii the cost is bounded above by
\[
  \sup_{m\ge2} L^{2\kappa_*p(m-1)}
          e^{-2c(m-1)m_l^{19/20}},\quad L=L_{l+1}.
\]
It multiplies $C_j L q_{l+1}+p_l(g_{l+1}+q_{l+1})^2$ when
$p_l(g_{l+1}+q_{l+1})\le1/2$. This is the sum of the absolute
tree estimates of extension §2, counting choices at the hit
after the actual flag and repetition checks. The linear factor
comes from $L^4$ children and jets (1) at the lowest weight.
There is no extra choice of groups after this sum. Choose $l_0$
so that
\[
 2\kappa_*p\log m_{l+1}+\log(4(1+C_j L))
                 \le c m_l^{19/20},\qquad
 e^{-c m_l^{19/20}}\le m_l^{-2\eta}
\]
above it, possible by orderstep §1. With the inductive bounds
$p_l(g_{l+1}+q_{l+1})\le C'\sigma_*$ since $p_l\le C_\eta m_l^\eta$.
Choose $\sigma_*$ sufficiently small. The displayed supremum
then gives the second bound from $q_N=0$. At earlier levels
keep the radius constant and drop this gain, decreasing
$\sigma_*$ finitely often for the same geometric conditions.

Now restore directly to $\sigma_{l_0}$ on each cross-group
scalar step at $l\ge l_0$. The cost is at most
$m_{l+1}^{2\kappa_*p(m-1)}$, already allowed above. No such
scalar has a subtraction. Their total costs
$C\sum_{l<l_0} V_l+C\sum_{l\ge l_0}V_l e^{-c m_l^{19/20}}
\le C'd^4$ since $V_l=d^4 a_0^{-4}m_l^4$. Inside one group
use the unevaluated scalar remainder estimate of extension §3,
bounded per group. For the finitely many pending terms below
$s$ pay the local cell count and Taylor powers with the cover
reserve, at total cost $C_s V_s$. A change of radius for a
single group at $s$ costs only a fixed factor. Thus the full
filled coefficient costs at most
$\sigma_{l_0}^{-pgM^4}\exp(C d^4+C_s V_s)$ in supremum by the
regular exponential, packing and vacuum bounds. All thresholds
on $N$ are taken at fixed $d$.

The product of the operator norms of $Y_c$ integrates under
the reference probabilities to the product of their individual
$L^1$ norms, by disjoint Haar arguments and independence from
the union of separated tag regions in repair §1. The physical
gauge integral is already in the bounded density. Since
$V_s/M^4=(\ell/a_s)^4$, passing to the cutoff limit gives
\[
         |\omega_d(\prod_c A_c)|\le C^{M^4}\prod_c\|Y_c\|_{L^1}.    \tag{3}
\]
Here $A_c$ is the whole word in the cell, with unit profile
and vector bounds. All constants allow its reflected versions.

## 3. A bound for a single cell

Apply Cauchy–Schwarz on the positive half-forms of §1 to
the two halves of the tiling normal to a given axis. This
bounds the square of the modulus by the product for the two
assignments obtained by reflecting each half to fill the
other. Graded reversal and AP changes affect only signs in
this bound. Opposite parities pair to zero. Transport around
a closed path of cells differs at most by signs since
perpendicular reflections commute up to spin sign and
translations by a period act by the spin character. A single
reflection reverses the parity of the cell index, so cannot
fix it modulo the even $M$.

Identify the finite slab words by these reflections. Scale
each so that its constant assignment has modulus at most one,
allowing arbitrary scaling when zero. A maximum above one
would have a maximizing assignment with a longest constant
run shorter than the full circle. Reflect from an end of the
run the half containing it if shorter than a half, and a
half inside it otherwise. The new assignment is still
maximizing and has a longer run, impossible. Undo scaling
to obtain the product of constant-assignment bounds with
power $1/M$. Repeat along the four axes, grouping the
previous slabs. The resulting power is $1/M^4$ for each
original cell. With all other cells empty and (3),
\[
 |\omega_d(A)|\le C_{s,p,g,\Delta,\ell,\delta_0}
             \|Y\|_{L^1}\prod_i\|v_i\|\|f_i\|_{C^{D+1}} .          \tag{4}
\]
There is a product of the same bounds for finitely many
specified occupied cells independent of their locations.
The operator norm on a reflected cell is equivalent at fixed
resolution by the canonical exchange in paired §1. This
argument first uses bounded observations then extends by
density to $L^1$. The estimate concerns the cutoff limits.

## 4. Infinite volume and joint tests

Exhaust compact boxes with such cells. On fixed neighborhoods
the reference laws eventually agree exactly by the normalized
open segments of repair §1 and disjoint reference choices.
$L^1$ tests on these finite link and tag arguments with
finite-dimensional slot coefficients are separable. Select
diagonally over dense sets of these tests, profiles and vectors,
levels, rational margins, cells and the fitted numbers on
every fixed level. Extend by (4). Several observed levels
can be read at their finest one by the actual conditional
kernel. On the finite enlarged set its likelihood is bounded
and the substitution norm controlled as in §1. It acts
continuously on $L^1$ and converges on each test by domination
in the fitted numbers with fixed decisions. Use one draw per
shared argument. On overlaps the finite functionals agree.
Thus on the selected subsequences the common limit is
$\omega_\infty=\lim_{d\to\infty}\lim_{N\to\infty}\omega_{d,N}$.
All ranks of the original polynomial are included, with their
saturated insertions. There has been no sector division or
interchange of the two limits.

For $p$ physical fields use descendants §2 and put
\[
 m=D+1+\lceil\Delta\rceil,\qquad r=(m+4)p+2 .
\]
On a larger box expand a smooth compact joint test by its
Fourier series and insert single-position cutoffs equal to
one on the support. At frequency $n\in\mathbb Z^{4p}$ the
product estimate costs $C(1+|n|)^{mp}$, and integration by
parts on a largest component bounds the coefficient by
$C(1+|n|)^{-r}\|\Phi\|_{C^r}$. The residual power $-4p-2$
is summable. This proves extension with the $C^r$ seminorm
on each box at both limits and at fixed period by (1).
For a prescribed open half or separated regions take cutoffs
there, using a finite partition on compact subsets. This
also passes contact restrictions and the closed Gram cone.
A parallel grid plane below all supports makes the Gram on
$1,F$ Hermitian. For any other parallel grid plane the
composition translates by a grid vector. Thus the adjoint
identity holds even across supports, with odd means zero.

For pure physical fields take $p$ translates of cubes of
side $b$. Choose $\ell>p(b+2\delta_0+2a_0)$ above all other
requirements. Each enlarged interval excludes at most
$(b+2\delta_0)/a_0+2$ possible grid offsets modulo $\ell$,
leaving one on each axis. Combine all labels of one cell
as a group. The multiple-cell version of (4) and Fourier
extension work uniformly in the translates. A smooth partition
of unity by integer translates then bounds the four-space
functional by a constant times
\[
        \max_{|\alpha|\le r}\sup_x (1+|x|)^{4p+2}
                                       |\partial^\alpha\Phi(x)| .
\]
Indeed the reciprocal weights on integer box centers sum.
These are tempered distributions at each fixed degree.

## 5. Translation of the contact prescription

At fixed regulators let $Z(f)$ be the normalized finite source
polynomial on the physical list in the exponent convention.
Write $C(f)$ for the deterministic scalar subtractions of
extension §3 with sign $Z=e^{-C} Z^{\rm ns}$. The unmasked
stencils in $Z^{\rm ns}$ have translation-independent coefficients
by extension §1. A microscopic translation permutes those
stencils and all periodic links, moving the seam by the
signed site change. The determinant on the 32 site coordinates
is one. Every profile derivative has the spin sign of its
argument and a diagonal list the sign of its product. This
works also at vanishing empty coefficient on a configuration.
Thus $Z^{\rm ns}$ is invariant under $a_N\mathbb Z^4$.
The scalar placements respect $a_0\mathbb Z^4$ as all levels
and central children translate together.

For physical fields replace $C$ in the exponent by $P_N C$,
the average over microscopic translations modulo the level-zero
lattice, with all $M_{0,N}^4$ representatives. With
$K=\log Z$ in the nilpotent source algebra one has exactly
\[
 D_N=C-P_N C=P_N K-K,\qquad
 \overline Z=e^{D_N}Z=\exp(P_N K),\qquad
                 \overline Z_Y=e^{D_N}Z_Y .                         \tag{5}
\]
Indeed $Z(0)=1$ and only even terms survive, so the logarithm
is a finite additive series on products. For each translation
$K(T_v f)-K(f)=C(f)-C(T_v f)$. The last formula uses the
same numerical correction for any auxiliary observation
and requires no logarithm of its expectation. For multiple
arguments each changed scalar term still uses only a common
site with the previous derivative orders. Its connected
coefficient vanishes unless the closed supports intersect.
Singleton means may change. The same correction on both
births preserves (1) at fixed period by the finite subword
expansion.

To bound the correction use the middle expression $P_N K-K$.
Each product in it uses every argument only once. Enlarge the
support by $[0,a_0]^4$ and use (1), then (4), on its finitely
many sublists. The orbit of fixed profiles on this cell is
compact in $C^m$. By telescoping and finite nets the convergence
is uniform there at each limit separately. Hence the averages
converge first to the integral of $K_d(T_v f)$ over this cell
divided by $a_0^4$, then to the corresponding integral with
$K_\infty$. The same seminorms hold after correction, including
the translated-box bounds and joint extensions. For a joint
test with vanishing required diagonal jets each corresponding
contact correction annihilates it by the finite sum and
continuity. Approximating a real shift by microscopic ones
and using (5) gives exact translation invariance of the
corrected physical distributions.

For an even number $b_I$ of odd arguments, jetplanes §4
gives $\overline{C_I(f)}=i^{b_I} C_{RI}(Rf)$, and reversal
contributes $(-1)^{b_I(b_I-1)/2}=i^{b_I}$. Reflection permutes
the translation classes. Thus $e^{D_N}$ and its limit respect
physical reversal. If $E_S$ is the limiting scalar coefficient
of that exponential, define on half-words
\[
 \mathcal A F_I=\sum_{S\subseteq I}
     \varepsilon(S,I\setminus S) E_S F_{I\setminus S}
\]
with the graded sign bringing the subset first. Nonzero removed
subsets have even parity. Keep every auxiliary argument.
Since no exponent correction meets both disjoint halves,
\[
        \overline\omega((\Theta F)G)
                  =\omega((\Theta\mathcal A F)\mathcal A G).
\]
The bar on the functional indicates (5). This proves positivity
and the adjoint law with all contacts at grid planes. Translate
a strict half-word of physical fields to the corresponding
half of a parallel grid plane to obtain both laws at arbitrary
real offsets for each coordinate normal in four-space.
Fixed-grid auxiliary arguments retain their grid restrictions.
All results are subsequential, without a uniqueness assertion.
Continuous rotations require an additional argument.
