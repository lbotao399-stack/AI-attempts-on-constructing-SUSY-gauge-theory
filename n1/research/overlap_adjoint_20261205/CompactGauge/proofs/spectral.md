# Singular lists before integration

## Physical rows and all contacts

Use [the local window](planes.md), with $i=2j$ for the joint limit
and $\alpha^{-1/8}\le m\le1$. The lower endpoint goes to zero in
lattice units. The same mass is used in the action and in every
insertion. We give a second, physically vanishing window below for
the strictly local columns. For both spin chiralities take a unit
$C^1$ profile $f_i$ on a fixed compact lift, allowing separate smooth
restrictions to a fixed grid in the block tests. With $h_i$ any
[column or transport](paths.md), put

$$
 v_i(x)=a^2 h_i(x)\otimes f_i(ax),\qquad
 E_i=a^{-1/2}v_i^T D_m\lambda,\qquad O_i=a^{1/2}v_i^T\lambda .
$$

The lattice spin transition is the four-cut one. Fixed field units can
be carried in $f_i$. On a cell of side $b$ sites the constant ordinary
profile gives $(ab)^{5/2}T_b\lambda$, by the weight $b^{-2}$ in $Q_b$.
The equation gives $(ab)^{3/2}\sqrt b Q_b D_m\lambda$. These are the
actual fine means before the independent noise. Gauge averaging is on
all open slots together.

Order the left equation tags $\xi$ before the ordinary tags $\eta$.
In the full generating polynomial multiply by

$$
 \exp\left[-\frac1{2a}
 \sum_{\substack{i,j\\\mathrm{equation\ labels}}}
       \xi_i\xi_j v_i^T D_m C^{-1}v_j\right].
$$

With $M_{ij}=v_i^T C^{-1}v_j$ between equation and ordinary rows,
the undivided answer is

$$
 Z(\xi,\eta)=\exp(\xi^T M\eta)\,Z_{\rm ord}(\eta).
$$

Indeed $D_mD_m^{-1}C^{-1}D_m^T=D_m C^{-1}$, including unequal
positions, and the mixed term loses both Dirac factors. At zero
use continuity of [the finite minors](finite.md). The inverse
correction restores raw equations. This subtraction and the
ordinary same-site conversion in [block.md](block.md) are distinct.
Here ordinary rows remain unmodified.

## Basis independence and variation

Let $P_s$ be the whole projection at singular value $s$ of $D$.
Since $D^*D=(D+D^*)/2$ and both $D,D^*$ obey charge transpose,
$P_s^TC=CP_s$. Congruence of $CD_m$ therefore splits by these
orthogonal spaces. The singular value within one is
$s(m)=\sqrt{m^2+(1-m^2)s^2}$. Each dimension is even by
invertibility there at positive mass. Choose an adapted unitary
basis $\bar Q$ with

$$
 CD_m=Q\left(\bigoplus_j s_j(m)
       \begin{pmatrix}0&1\\-1&0\end{pmatrix}\right)Q^T .
$$

On a nonzero block its normalized skew form $A$ is unitary.
Pair a unit vector $u$ with $A^*\bar u$. Their pairing is one,
and the orthogonal complement is skew-orthogonal to both by
unitarity. Iterate. At zero any orthonormal pairs suffice.

For $2k$ ordinary labels in order put their $v_i^T$ in $V$. For
each choice $I$ of $k$ pairs take the atom on the unordered list
$(s_j:j\in I)$, retaining repetitions, of weight

$$
 (-a)^k \det Q
  \left(\prod_{j\notin I}s_j(m)\right)\det(V\bar Q_I).
$$

Indeed substitute $\lambda=\bar Q\zeta$ in the Berezin integral.
Every unused pair supplies its skew entry. Moving the left tags
to the front produces $(-1)^k$. Sum equal lists before taking
their total variation. A zero pair must be selected, and the full
null wedge cancels its basis phase with $\det Q$. On nonzero
blocks the equal-list sums are exterior powers of the inverse
form multiplied by the complementary vacuum wedge. Equivalently
scale the skew forms by a separate indeterminate on each $P_s$.
The coefficient with the indicated number of unused pairs in
each block is intrinsic. This argument includes $m=1$ and arbitrary
degeneracies. On each multiplicity stratum projections and ordered
orthonormalization give measurable choices. Push forward by
$s\mapsto s(m)$ for massive labels. Mixed pairs carry the empty list.

Give a monomial the product of its label radii and sum the absolute
list masses. Denote this norm by $\|\cdot\|_R$ for a specified
assignment with total radius at most $R$ in each list. Union of
lists makes the norm submultiplicative. Every sharp partition,
including one chosen measurably at the field, is contractive.
For $m>0$ put

$$
 B_v=\sup_i\|v_i\|_2,\qquad
 B^2=\sup_i\sum_{\substack{s\\\mathrm{distinct\ singular\ values}}}
            a\|P_s\bar v_i\|_2^2/s(m).
$$

In the determinant scale the two columns of a pair by
$\sqrt{a/s_j(m)}$. Every row then has norm at most $B$.
The product of the two column norms is bounded by half their
squared sum. Summed over pairs those half sums are at most $k B^2$.
The elementary symmetric polynomial of degree $k$ costs at most
$(kB^2)^k/k!\le e^k B^{2k}$. For a mixed minor the exterior
inner product bound is $B_v^{2k}$. Sum label subsets with costs
$R^{2k}/(2k)!$ and $R^{2k}/(k!)^2$, respectively, to get

$$
 \|Z_{\rm ord}-p_m\|_R\le
 p_m(\cosh(\sqrt e\,R B)-1),\qquad
 \|\exp(\xi^T M\eta)\|_R\le e^{2R B_v}.
$$

These estimates cover four-row saturation and all larger degrees.
On the common event in planes.md, $B_v\le C$ and
$B^2\le a B_v^2/m\le C a\alpha^{1/8}$ in the full family.

## A larger window on local columns

Without rays, trees or polygon factors the same conclusion holds
down to $m=a\alpha^{-1/256}$, so $2m/a$ can vanish. To prove it
take $t=\alpha^{-1/10}$ and let $W(x)$ be thirty times the maximum
adjoint face chord within four steps. In the expansion in
[finite.md](finite.md) of $X^*X$, each of six direction pairs
has five units of commutator errors after dropping the positive
squares. In each path difference bound the product of endpoint
lengths by half their squared sum, assigning the local maximum
to each end. Translation of each path is a permutation, so
$X^*X,XX^*\ge1-W$ as forms, the second by chirality. Since
$0\le W\le1/2$, square-root order gives
$S=|X|,S'=|X^*|\ge1-W$. Expand $X=(2D-1)S$ to obtain

$$
 4DSD^*=S+S'+X+X^*,\qquad
 \sum_{\substack{\mu\\\mathrm{axes}}}A_\mu
 =2DSD^*+1-(S+S')/2\le14D^*D+W.
$$

For a unit vector $\psi$ with $|D|\le t$ in spectral support, multiply
by the distance to $\{W>t^2\}$ divided by $\lceil1/t\rceil$, capped
at one, obtaining $w$. Use one if the set is empty. The commutator
with $D$ has norm $Ct$ or less by the exponential row and column
bounds with one distance weight. Thus $\|Dw\|\le Ct$ and
$\sum_{\substack{\mu\\\mathrm{axes}}}\|(1-T_\mu)w\|^2\le Ct^2$.
Within the test support the tile energy bounds the number of affected
sites by $Cn^4/(\alpha t^8)$, using $t^{-4}$ from the face threshold
and $Ct^{-4}$ from the surrounding ball. The physical margin contains
these balls. After clipping at $C_1\sqrt\ell$ the lost row pairing
costs $C\sqrt\ell/(\sqrt\alpha\,t^4)+C\tau$ including the length
excess. Omitted and bad rows cost $C\tau$.

Replace $w$ in good boxes by its average in their tree frames.
Telescoping differences along each axis and applying Schwarz gives
the counting-norm error $CL(t+\alpha^{-1/2}L^{5/2})$ by the tree
bound. The pairing with constants costs $C(\tau+aL)$ by the first
moment estimate after freezing profiles. Taking the supremum over
$\psi$ thus gives

$$
 \|\mathbf1_{[0,t]}(|D|)\bar v_i\|\le C\tau,\qquad
 B^2\le C((a/m)\tau^2+a/t)\le C\alpha^{-1/256}.
$$

No assumption was made on the spectrum outside the tile.

## All degrees and joint tests

On every field $B_v\le C\sqrt\alpha$ and
$B\le C\alpha^{257/512}$ in either window. Hence the exceptional
contribution in vacuum units is bounded by

$$
 C_R\exp(C_R\alpha^{257/512})\alpha^3/(n\tau^8)=o(1).
$$

On the complementary event the ordinary nonempty lists vanish in
the preceding absolute norm. Replace $M$ by $M^*$, the integral of
the spin pairing $f_i^TC^{-1}f_j$ against the entries of
[the path law](paths.md) evaluated in the actual finite graph.
Telescoping the exponential costs
$C_R\sum_{\substack{i,j\\\mathrm{labels}}}r_i r_j|M_{ij}-M^*_{ij}|$
for label radii $r_i$. The bounded-row estimate applies also to
$M^*$ by its integral Gram representation, using a separate copy
for each independent semisimple ray and the common component frame
for the center. Therefore

$$
 \frac1{Z_m}\int G_\beta
    \|Z-p_m\exp(\xi^TM^*\eta)\|_R\,dU\longrightarrow0 .
$$

In particular for one ordinary pair the entire absolute spectral
variation tends to zero before gauge averaging, simultaneously
on a low set and its complement. The mixed pair in field order
is $-M^*_{ij}$ and the corrected equation pair is zero. On the graph
use the total variation convergence of paths.md. For $k$ equations
then $l$ ordinary rows the field reading is zero unless $k=l$,
when it is the graph average with integrand

$$
 (-1)^{k(k-1)/2}\det[-M^*_{i,k+j}]_{1\le i,j\le k}.
$$

Grouping alternating pairs gives the first sign and moving $2k$
left tags past fields gives $(-1)^k$. Dual spin rows for $C^{-1}$
with the same real bump and same transport give a nonzero mixed
pair. Disjoint translates give arbitrary finite nonzero determinants.
The two local types give the strictly positive type matrix per
plane. Two separated groups of odd degree, including transported
blocks, require a cross mixed pair and hence have zero limit.
These statements concern positive windows. At zero the undivided
list identity still holds, without these uniform conclusions.

At twice the radius the same estimates bound the tail above
degree $l$ by $C_{2R}2^{-l}$. For countable summable lists exhaust
the labels. At fixed cutoff the deterministic bound is finite.
Asymptotically the subset estimates on the good event bound terms
hitting an omitted label by a constant times its total omitted
radius, by singling out one such label. The exceptional error is
uniform. This constructs a single functional on overlapping lists.
Restriction sets deleted tags to zero. Permutations, multilinearity
and conjugation follow from ordered minors, the real adjoint matrices
and real $C^{-1}$. Graph subdivisions preserve the same measure.

For degree $b>0$ extend a compact joint test $\Phi$ by a cutoff to
a periodic coordinate box. In frequency shell $J$ there are at most
$C_b(1+J)^{4b-1}$ terms, the product profile cost is at most
$C_b(1+J)^b$ and integration by parts in a largest coordinate
bounds the coefficient by
$C_b(1+J)^{-6b-2}\|\Phi\|_{C^{6b+2}}$. This yields a uniform
distribution bound by $C_b\|\Phi\|_{C^{6b+2}}$ times the multiplier
supremum. It gives convergence on joint diagonals as well. The
fixed grid boundaries have zero volume in each remaining integration
variable. Degree zero is the normalized graph law.


## Rotations and positive-time representatives

For the local and ray family the spin lift preserves $C^{-1}$ by the
charge transpose of the two-blade generators. The six plane slots
carry the second exterior power of the spatial and time rotation
together. The polar prescription commutes with this orthogonal right
action, even at a rank drop. The computed covariance is scalar on
planes, including electric versus magnetic entries. The graph law
depends on incidence, orientation and equality of anchors, invariant
under joint translations and rotations of the entire geometry.
Together with the invariant volume form this gives Spin(4) and
translation covariance of every limiting distribution. Moving smooth
profiles is continuous by the joint seminorm. This makes no assertion
of variation continuity on moving just one edge relative to a fixed
coincident graph.

Use [the signed reflection](block.md) with its plane midway between
time slices. Give all supports, including every segment and anchor,
a fixed physical clearance $\rho>0$ from both time cuts. Shifting
the origin by half a lattice spacing costs $O(a)$ in quadrature.
Reverse order antilinearly with $S=C\gamma_4 r$. Electric clovers
change sign by reversal of their oriented leaves and magnetic ones
do not. Polar columns have the same signs. Reflect the lattice paths
themselves. By charge transpose
$\overline{D_m(U^\theta)}S=S D_m(U)$ and $S C^{-1}S^T=-C^{-1}$.
The last sign is canceled by reversing an ordered surviving pair.
The correction obeys the same rule. Nonzero local pairs have zero
or two electric signs. These formulas also check the adjoint order
for all products, with their internal contacts.

Truncate the sign only in the insertion and each half's correction
at $k=\lfloor\rho/(8a)\rfloor$. The range $2k+1$, unit clover
radius and $O(\eta)$ path displacement give strict representatives.
Their cross correction vanishes by range. The original separate and
joint subtractions differ by a cross exponent bounded per pair by
$C\alpha a^{-1}e^{-ck}$. Writing $D_{m,k}=D_m^{[k]}$, the residual
equation and mixed differences before row factors are

$$
 a^{-1}D_{m,k}D_m^{-1}(D_{m,k}-D_m)C^{-1},
 \qquad (D_{m,k}-D_m)D_m^{-1}C^{-1}.
$$

The charge identity of the odd Hermitian truncation was used here.
Interpolate the pair exponents with the exact action retained.
The deterministic integrated error at radius $R$ is at most

$$
 C_R\frac{\alpha}{a m}e^{-ck}\exp(C_R\alpha(1+a/m))
 \le C_{R,\rho} e^{-c'\rho/a}
$$

for sufficiently small $a$ in either window. Thus joint and separate
corrections give the same reflected limit.

No mixed entry spans disjoint half supports. The two graphs have
disjoint vertices and intervals, so even the component law factors.
If $s(F)$ denotes the limiting one-half reading, including internal
contacts, then

$$
 \lim\omega_m((\Theta F_i)F_j)=\overline{s(F_i)}s(F_j),\qquad
 \lim\omega_m((\Theta F)F)=|s(F)|^2 .
$$

This holds for arbitrary finite linear combinations. The null space
is exactly $\ker s$, including all odd words. The quotient with the
unit present is one dimensional. This test supplies only the vacuum.

## Three orders for the linear local restriction

For every $i\ge j+c_0$ all linear clover estimates above have the same
error at fixed $j,m$ and support. This proves agreement of simultaneous
exhaustion with taking spacing first at any sufficiently large fixed
side $3^{i-j}$ and then exhausting. At fixed $j,m>0$ periodically
lift the links with seams outside growing supports. Extract on a countable
dense family of continuous cylinders by compactness of the countable
product. The unmarked inverse admits a uniform finite-path approximation
since

$$
 D_m^{-1}=\sum_{\substack{l\ge0\\\mathrm{geometric\ series}}}
                   (1-D_m^*D_m)^l D_m^* .
$$

First truncate this series using $1-m^2$, then approximate the
finitely many factors by [the sign polynomial](finite.md).
The clover on the support extends continuously from its disjoint
closed sheets by a cutoff. Apply the same approximation to all
contact and reflected terms. Thus one subsequence suffices for all
fixed degrees and supports. The joint seminorms extend a dense
test family and the enclosing-volume independent cutoff estimate
forces the same subsequent spacing limit on every such subsequence.

