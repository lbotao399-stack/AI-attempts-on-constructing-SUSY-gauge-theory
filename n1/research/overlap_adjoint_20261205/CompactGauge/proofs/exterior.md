# A compact chart for both actual blocks

## Input fixed before the first step

Use the Haar law of [finite](finite.md) at $0\le m\le1$.
This argument and [the quadratic split](reserve.md) replace
the small-collar hypothesis of [the stationary estimate](fiber.md)
for the two physical integrations. In particular they apply at
the original $SU(3)$ radius $1/240$. The stationary estimate on
a smaller collar is an alternative. No physical cap is ever
changed between steps. All cap choices here precede the periods,
couplings, block labels and derivative orders.

Use $b=3,9$ and write $N$ for the number of output cells,
$V=b^4N$. On the increasing tree from the corner fix all internal
tree edges by independent site gauge transformations which equal
one at the roots. The orbit integrations are probability Haar,
including on singular holonomy strata. The root link products
are the actual $B$ of [the centered block](block.md). The Haar
tree does not change the mean paths. Of the $4b^4$ links per
cell, $b^4-1$ have been fixed by the tree and four final root-line
links are prescribed. There remain $3(b^4-1)$ free links. Write
$U^0$ for identity internally and the corresponding $B$ on
crossings, in this tree frame.

If $d=0$ every supported face equals one. The output vanishes
unless $B$ is flat, and then every free link is prescribed by
$U^0$. For a gauge word take its average over the independent
orbit variables at these links. The density with respect to
output probability Haar is exactly this average times

$$
 |G|^{-3(b^4-1)N}\prod_{\substack{P\\\mathrm{output\ faces}}}
                      \mathbf1_{\{B_P=1\}} .
$$

This holds at every width by the same tree or by multiplying
the factors. The empty integral is
$|G|^{-3V-1}|\operatorname{Hom}(\mathbb Z^4,G)|$ by the
$|G|^{V-1}$ based gauge choices for each ordered commuting
quadruple. The field matrix is empty with Pfaffian one.
The supported conditional choice is GOOD, the complement
has zero weight, every nonconstant fermion degree vanishes,
and no gauge derivative, coupling or mass is required.
All subsequent fluctuation estimates assume $d>0$.

## The whole image

A coarse face is the product of $b^2$ conjugated fine faces.
An internal edge closed back along the tree costs at most
$3(b-1)$ interchanges. For a crossing edge start at its tree
root and end at the next root along the reverse translated tree.
Commute the longitudinal steps past the transverse offsets and
cancel backtracking. At most $3b(b-1)$ interchanges are needed.
More precisely one first commutes the initial $b-1$ longitudinal
steps past the offsets preceding their axis in the tree order.
One then moves the last step back past all transverse offsets
and cancels the translated transverse path. All faces used for a
crossing link are internal or single crossings. They are based
in the cell or the forward neighbor. All identities are group
word identities with conjugations, also for a nonsplit extension.

For a general group choose the fixed radii in finite so small
that the products of up to 216 conjugated supported faces,
with their inverse words, stay in an exponential neighborhood
of one. Choose smooth chart cutoffs equal to one on these
closed bounds, vanishing on slightly larger bounds. Require
also that products of four such displacements and one coarse
face in the enlarged bounds stay on the unique local covering
sheet, disjoint from every other kernel translate of the
physical collar. This is a finite list of conditions, obtained
by first fixing a common invariant injectivity ball, then
choosing smaller chart balls, then the radii. The preliminary
conditions in finite apply as well. There is no $10^{-6}$
condition for this argument. In particular it is sufficient
that the bare adjoint chord be at most $1/60$ for the fermion
part below.

For [the octet](octet.md) no covering choice is needed. The
output chord is at most $81/120$ and the free chord relative
to $U^0$ at most $216/120=9/5$. For principal eigenangles
$\alpha_i$, monotonicity of $\arcsin(t)/t$ gives

$$
 \left(\sum_{\substack{i=1,2,3\\\mathrm{eigenangles}}}\alpha_i^2\right)^{1/2}
 \le 2\arcsin(9/10)<9/4 .
$$

The sum of the three angles has modulus below $2\pi$ and
is an integer multiple thereof, hence zero. Use the free
cutoff one through Hilbert–Schmidt log radius $9/4$ and zero
from $5/2$, and the output cutoff one through chord $81/120$
and zero from $7/10$. The first chart is injective since
$5/2<\pi$. These numbers concern the coordinate chart only.
The original convolution is unchanged. In either construction
one can insert the output cutoffs permanently, including all
derivatives, by the square filling. Every component plaquette
must be trivial. Carry this exact discrete restriction also
on all intermediate output links.

Put $U_e=\exp(v_e)U_e^0$ on the free links. Their measure is
the product of the cutoffs and the Haar densities
$\mathcal J(v_e)=\mathcal J(0)\det\int_0^1\exp(-t\operatorname{ad}v_e)\,dt$
in [the tree calculation](fiber.md). The derivatives are
smooth in the full chart with the cutoff. At fixed output
there are no other supported free coordinates. In particular
the collar on a lifted face belongs to its original local
sheet. A component holonomy can permute equal blocks, and
the metric and the coupling on the orbit are preserved.

There are nonempty rough output regions. For instance vary
one link of a root line from one to $\exp(tT_i)$ in a unit
kinetic direction with the other links one. All touched
faces are in the open physical collar for every sufficiently
small fixed $t>0$. The incident coarse faces have that
same nonzero angle in the tree frame before projection.
The strict inequalities persist on an open set of positive
Haar measure. At each fixed box one may avoid a zero of
the massless body on this line by shortening $t$ within
an open interval, by analytic continuation from identity.
The physical support does not shrink with coupling.

## Global history of rough data

At any one ternary step choose a measurable category GOOD,
BAD or EXTERIOR on each free link, and if needed on each
output face. For the first two block estimates use the
actual large-coordinate and output-face tests below.
A smooth partition into two alternatives costs the same
as the indicators since it is nonnegative and sums to
one. On later steps retain the full data outside all
chosen charts with the EXTERIOR label. At radius $z_j\ge1$
per category, $n_j$ choices per output cell cost at most
$z_j^{n_j}$ pointwise, also in the absolute sum over tag
coefficients before any integration. One may use $n_j=326$
for all free Haar coordinates and faces of a ternary step.
These are marks of the actual gauge history. The bounds
also apply to joint Borel partitions of earlier link
variables retained in the disintegration.

For a relative density envelope $e^{k_j V_j}$ at field radius
two in [the projective norm](block.md), one has

$$
 k_{j+1}=81k_j+n_j\log z_j,\qquad
 k_l=81^lk_0+
 \sum_{\substack{0\le j<l\\\mathrm{block\ steps}}}
             81^{l-1-j}n_j\log z_j .
$$

Use the full input scalar, so no removed normalization needs
reattachment. The contraction applies also to the sum over
past marks by the triangle inequality inside each probability
integral. The estimate is global and extensive. It permits no
deduction of a small physical ratio. The next two calculations
give local suppression where used, including on a nonempty
exterior. The ultraviolet iteration uses the different
occupied-space disintegration, with its own exceptional estimates.

## A local lift with its exact cancellation

Use $Q_b$ and $P_b=Q_b^TQ_b$ of [the two widths](fiber.md).
The precision of the last noise is $c_b^{-1}$ where
$c_b=(1-1/b)/2$. Thus the fine lift is $D_m+t_bP_b$ with
$t_b=1/(b c_b)$. For $b=3$ take no extra term. For $b=9$
add a real diagonal $H$ to this lift and retain **exactly**
$\exp(-\lambda^T C H\lambda/2)$ in the integrand.

Here is a finite choice of $H$ and its gap. Call a fine face
large if its adjoint operator chord exceeds $10^{-6}$.
Use a smooth function of the squared Hilbert–Schmidt
adjoint chord equal to one from $10^{-12}$ and zero
through $10^{-12}/4$, between zero and one. On every
nine-cell put $H$ equal to one minus the product of one
minus these functions for faces within graph distance
four of that cell. This is the same scalar on all its
sites. In particular $H=1$ on each cell with an internal
large face. All radii are finite, and repeated incidences
on small tori may be counted in the lifted ball.

Use the sharper local comparison based on both polar
squares. Let $Z$ be the diagonal equal to thirty times
the largest adjoint face chord within four steps of a
site. Put $S=|H_W|$, $S'=|X^*|$, and let $W$ be the
Wilson increment in [the gap estimate](lift.md).
One has $0\le Z\le1/2$ and

$$
 X^*X\ge1-Z,\qquad XX^*\ge1-Z .
$$

Discard the positive square in each ordered $A_\mu A_\nu$
as in [the sign bound](finite.md). Expand the twelve
remaining errors, twelve mixed terms and six Clifford
commutators into translated single-face defects. The
absolute coefficient sum is at most one in each of
the 30 terms, since $(1-T_\mu)^*/2$ costs one.
Each defect is evaluated between translated copies
of the column. Bound the product by half the sum of
squared endpoint lengths times the local maximum.
The second inequality follows by chirality. The
positive square root preserves order, by integrating
$A(A+t)^{-1}=1-t(A+t)^{-1}$ against $dt/(\pi\sqrt t)$
on the positive half-axis. Therefore $S,S'\ge1-Z$.
Writing $X=(2D-1)S$ gives exactly

$$
 4DSD^*=S+S'+X+X^*,\qquad
 W=2DSD^*+1-(S+S')/2\le14D^*D+Z .
$$

This removes the need to approximate a square root by a
large spatial stencil in the local compensation.
Suppose $\|v\|=1$, $(v,Hv)\le1/300$ and
$\|Q_9v\|^2\le4/300$. Then
$(v,Zv)\le30\cdot10^{-6}+1/600$.
On cells without any internal large face use the
cosine estimate of [the direct width-nine comparison](fiber.md).
The squared nonconstant part on those cells is at least
$1-5/300$. Dropping other edges gives

$$
 (v,Wv)\ge\tfrac12(0.98/3-1/100)^2
     >14/300+30\cdot10^{-6}+1/600 .
$$

Hence $\|Dv\|^2>1/300$. In the two excluded cases
one of $H,t_9P_9$ already contributes at least $1/300$.
Together with the first lift this proves for both widths

$$
 \operatorname{Re}L_b\ge1/300,\qquad
 L_b=D_m+t_bP_b+H,\qquad \|L_b\|\le3 .
$$

Here $H=0$ for $b=3$. This proof requires no estimate on
the kernel of the uncompensated width-nine lift. The lifted
Pfaffian is positive by continuation from one with the same
real and transpose symmetries. For the scalar, the quadratic
and the mean use [the exact formulas](fiber.md) with this
$L_b$. Wick-expand the negative compensator with the same
means and contractions. Its slots are original fine slots.
The opposite signs cancel **before** any physical division,
including when the original kernel is saturated.

## Matrices on arbitrary tuples

The actual support suffices for the identity above, but
the separated integrals need an extension to unrestricted
tuples. Use the following finite construction. For a matrix
of spin-color blocks use absolute row sums, column sums and
the sum over terms through a fixed root as in
[local support accounting](fiber.md). Include the full
read set and join it to both endpoints. Derivatives through
a prescribed order have the ordinary factorial weights.
All statements are uniform for at least one positive support
exponent $s$ and real derivative radius. For ordered left
derivatives use the exponential generating weights, so
Leibniz gives the product bound. Only finite jets are used.

If a block polynomial $P$ has operator bound $u$ on the
physical support, cut each entry block smoothly between
Hilbert–Schmidt radii $\sqrt{8d}\,u$ and $2\sqrt{4d}\,u$.
It remains unchanged in a neighborhood there. Apply this
to powers of $1-H_W^2/49$ with $u=(97/98)^j$. Choose
a fixed length $n$ with
$2\sqrt{4d}(4n+3)^4(97/98)^n<1/32$.
Use blocks of length $n$ and the shorter residues in
the binomial expansion. At small positive radii the
long block row and column sums are below $1/8$ by
continuity at zero. Each read set lies in a fixed ball.
The rooted sum is finite by marking one block, using
the endpoint sums for the rest. There is an exponential
tail also in total degree of the powers. The fixed
fields $Q_b,H$ have finite smooth dependence.

For $Y=1-L_b/t$ take $t>18\cdot300$. Its norm
is at most $\sqrt{1-1/(300t)}<1$ on support.
Truncate the sign series in $Y$ at degree $T$, writing
$Y=Y_0+E$, with $\|Y_0\|\le q<1$ uniformly on support
for all large $T$ by the geometric tail. Guard finite
powers of $Y_0$ as above with $u=q^j$ and range
$j(2T+128)$. The sum $R_0$ of the powers, concatenated
in a new fixed block length and residues, has row and
column costs at radius zero bounded by

$$
 4\sqrt{4d}\sum_{\substack{j\ge0\\\mathrm{powers}}}
       (2j(2T+128)+3)^4 q^j .
$$

Indeed make the long block cost below $1/32$ first and
sum the geometric series over full blocks. This bound
is polynomial in $T$, so choose $T$ with its product
with the sign tail bound below $1/32$. Now choose the
new length and decrease positive radii for a product
below $1/8$. On the physical law the exact expansions are

$$
 L_b^{-1}=t^{-1}\sum_{\substack{j\ge0\\\mathrm{powers}}}
              (R_0E)^j R_0,\qquad
 \log\operatorname{Pf}(CL_b)=
 2dV\log t-\tfrac12\operatorname{Re}
 \sum_{\substack{j\ge1\\\mathrm{log\ series}}}
     \frac{\operatorname{Tr}(Y_0^j+(R_0E)^j)}{j}.
$$

The sign of $E$ follows by factoring
$1-Y=(1-Y_0)(1-R_0E)$. The Pfaffian sign is already
fixed, so the real log needs only the absolute determinant.
Mark one block for a root, and use $4d$ per closed spin
trace. The strict inequalities supply exponential support
and a finite sum of derivative suprema at any prescribed
finite order on the full compact domain. Taking real
symmetries term by term by averaging does not change the
answer on support. In particular the scalar and the
three quadratic matrices can now be evaluated at $U^0$
even where that array is outside the original collar.
All those reference factors are subtracted and restored.
