# Marked singular pairs and the first physical distribution tests

OpenAI Codex, 2027-01-01. D01.1, D02.1, D04.1, D06.1, D07.1,
D10.1. Reference
[cofactors](../../research/overlap_adjoint_20261205/overlap_clover_bands_dec23.md),
[local kinetic estimate](../../research/overlap_adjoint_20261205/plaquette_low_mode_count.md)
and [physical tests](../../research/overlap_adjoint_20261205/overlap_clover_limits_dec23.md).
Use [tiles](tiles.md) and [lines](lines.md) on the original vacuum.

## 1. A common family

Take $i=2j$ in tiles (1) for the simultaneous limit. For the entire
family use $\beta^{-1/8}\le m\le1$, in particular $m=\beta^{-1/8}$.
This sequence reaches zero lattice mass, with **diverging** bare
physical mass $2m/a$. For local columns without paths or graph
multipliers we prove the larger window $a\beta^{-1/128}\le m\le1$,
which reaches zero physical mass too. These are intermediate tests.

Use columns $h_i$ of either clover type, or any of the rays of lines
§3, and bounded Borel multipliers of one fixed finite polygonal graph.
Choose spin profiles of both chiralities on a common compact lift
with $C^1$ norm at most one. In counting coordinates write
\[
 v_i(x)=a^2 h_i(x) f_i(ax),\quad
 E_i=a^{-1/2}v_i^T D_m\lambda,\qquad O_i=a^{1/2}v_i^T\lambda .
\]
Here colour and spin form a tensor product. Use the original AP
signs. Include row constants in the profiles when using a different
unit for the continuum field. No additional powers of the cutoff
are applied. For D02.1 also include elementary transported blocks,
without imposing any balance between equation and ordinary slots.
Choose any finite nested physical widths $1/(32\cdot3^k)$ with
common origin. In each cell use the fine gluino transported to
the lower corner by the exact descending ternary path of block §2.
A site in a cell of $u^4$ sites has displacement digits in base three.
Read its path from most to least significant place and within each
place in axis order. A digit $d$ at place $b$ means $d3^b$ fine
hops. Use the adjoint colour pullback with the same spin transition.
Profiles may be bounded $C^1$ per cell with jumps across cell faces.
For constant profiles the ordinary coefficient is $(au)^{5/2}$
times the transported physical mean $u^{-1/2}Q_u\lambda$ because
each $Q_u$ row has weight $u^{-2}$. The equation uses $a^{3/2}$
per site, or $(au)^{3/2}$ times $u^{1/2}Q_u D_m\lambda$.
These elementary rows do not include independent blocking noise.

Use the following mixed matrix at fixed gauge field,
\[
 M_{ij}=v_i^T C^{-1}v_j .
\]
For local and ray tags its limiting value $M^*$ is the integral
with $G^*$ in lines (2) and spin pairing $f_i^T C^{-1} f_j$.
For two descending paths at possibly different widths their common
suffix cancels exactly. The remaining transporter goes from the
second corner to the first through the prescribed coarser digits,
with reversal where needed. It is constant inside each common
subcell. Include these finitely many straight pieces in the polygon,
subdividing exactly as in lines §2, and use the corresponding
adjoint transporter and lift sign under the integral for $M^*(W)$,
where $W$ denotes the common fundamental graph variables. Only
ordinary quadrature is then needed at cost $O(a)$ on each fixed
grid. Paths with the same corner give the identity.

Cross entries between a tree and a local or ray column have zero
limit in $L^1$. Here are details extending lines §3. For a.e. $X$
the infinite digit path in physical units is a compact countable
union of axis segments and its limiting endpoint. Each fixed
prefix agrees with the lattice paths eventually, up to rounding,
and the remaining tail lies within $C3^{-b}$ of the endpoint
after $b$ digits. In a mixed square at $X,X'$, a ray at $X$ has
an open interval away from both tree paths and the other ray
for a.e. $(X,X')$, since it is nonaxial and any coincidence with
another ray on an interval is a null condition. For a tree against
a local column, the endpoint $X$ is a.e. absent from the compact
tree to $X'$ by Fubini. A sufficiently late nonempty digit
segment at $X$ thus has an interior interval away from the other
tree and both clovers. It is traversed once by monotonicity.
Either interval gives an actual private run of length above
$\beta^7$ for small $a$. Use the clipping and dominated second
moment argument of lines §3. This proves, for the full family,
\[
 \mathbb E_m |M_{ij}-M^*_{ij}(W)|=o(1).                            \tag{1}
\]
The bounds are uniform for the stated profile ball and a fixed
finite choice of anchors and grids. Each graph multiplier can
be retained by its supremum. Countably many prescribed tests
can also be exhausted as in §4.

## 2. The exact undivided list measure

Use left equation tags $\xi$ followed by ordinary tags $\eta$.
Multiply the original generating polynomial by the **whole**
subtraction
\[
 \exp\left[-\frac1{2a}\sum_{ij}\xi_i\xi_j v_i^T D_m C^{-1}v_j\right].
\]
For the equation-equation source pair, $D_m^T C=C D_m$ gives
$D_m D_m^{-1}C^{-1} D_m^T=D_m C^{-1}$ at positive mass.
The mixed pair has matrix $M$. Thus the corrected undivided
polynomial at the links is
\[
 Z(\xi,\eta)=e^{\xi^T M\eta} Z_{\rm ord}(\eta),                      \tag{2}
\]
also at zero mass by continuity of the finite Berezin polynomial.
This removes all equation self-contacts, including distinct sites,
with their field-dependent coefficients. A raw equation insertion
elsewhere requires the inverse correction.

For each distinct singular value $s$ of $D$ let $P_s$ project onto
its full space. Since $|D|^2=(D+D^*)/2$, its charge transpose is
itself, so $P_s^TC=CP_s$. Here the adjoint charge relation follows
by conjugation using the real orthogonal $C$. Consequently $CD_m$
splits under congruence over these orthogonal spaces, with singular
value $s(m)=\sqrt{m^2+(1-m^2)s^2}$ within each. Each dimension
is even by taking $m>0$. With $\overline Q$ the adapted orthonormal
basis one may write
\[
 CD_m=Q\left(\bigoplus_j s_j(m)
      \begin{pmatrix}0&1\\-1&0\end{pmatrix}\right)Q^T .
\]
Indeed for positive singular value on a block the normalized skew
form is unitary. Pair a unit vector $u$ with the adjoint skew
matrix applied to $\bar u$ to get pairing one, then continue in
the orthogonal complement. For zero take arbitrary pairs.

For $2k$ ordered ordinary tags with rows of $V$ equal to $v_i^T$,
record for each choice of $k$ pairs $I$ an atom on the unordered
list $(s_j:j\in I)$ of value
\[
 (-a)^k\det Q\prod_{j\notin I}s_j(m)\ \det(V\overline Q_I).          \tag{3}
\]
Sum coincident lists with multiplicity. This is the exterior
expansion in the paired basis, using the minus sign of the inverse
unit skew pair. It also follows by taking all unselected pair terms
in the original Berezin integral. At a zero, every null pair must
be selected or the complementary product vanishes. The complete
null wedge cancels the basis determinant there. On positive blocks
the summed equal-value terms are exterior powers of the inverse
form times the same original overall Pfaffian factor, or its
nonzero complementary wedge if there are zeros. This proves
basis independence also at $m=1$ when the massless label splitting
is still used. Orthogonal projections and ordered Gram–Schmidt on
each multiplicity stratum give measurable choices. Odd cardinalities
give zero. Marks by the actual massive values use the pushforward
$s\mapsto s(m)$, including the degenerate endpoint. Mixed factors
carry the empty list. This fixes the entire cofactor measure before
taking absolute values, including the missing-vacuum strata.

Give each exterior monomial its product of radii $r_i\ge0$ with
$\sum r_i\le R$, and use the sum of weighted absolute list masses.
The product unions the lists, so this norm is submultiplicative.
Coarsening to any sharp partition, even depending measurably on
the field before integration, is contractive. Write $B_v$ for a
common upper bound on the counting norms of all rows and
\[
 B^2=\sup_i\sum_s a\|P_s\bar v_i\|^2/s(m),\quad m>0.
\]
For every fixed field the following bounds sum all subsets,
\[
 \|Z_{\rm ord}-p_m\|\le p_m[\cosh(\sqrt e\,R B)-1],
 \qquad \|e^{\xi^T M\eta}\|\le e^{2R B_v}.                         \tag{4}
\]
For the first, multiply each pair of columns by $\sqrt{a/s_j(m)}$.
Each row now has norm at most $B$. In the determinant bound each
pair costs at most half its summed squared column norms, of total
at most $k B^2$. Thus the sum over $k$-subsets is bounded by
$(k B^2)^k/k!\le e^k B^{2k}$. The sum of tag weights costs at most
$R^{2k}/(2k)!$. For the second use the mixed determinants bounded
by $B_v^{2k}$ by the exterior inner product inequality, and
$R^{2k}/(k!)^2$ for the two subsets. This proof estimates complete
minors in the original vacuum units. It needs no absolute high
inverse moment.

## 3. Local projections down to vanishing physical mass

On the common event of tiles §1, $B_v\le C$ for the stipulated
profiles, rays and trees. In the full window of §1 this already
gives $B^2\le Ca\beta^{1/8}$. For **local** rows take
$t=\beta^{-1/10}$, $\Pi_t=\mathbf1_{[0,t]}(|D|)$. We show
$\|\Pi_t\bar v_i\|\le C d$ on that event, including the kernel.

Put $W(x)$ equal to thirty times the maximum represented face
chord within distance four of $x$. In the expansion of [finite
§2](finite.md), each of six pairs has total coefficient at most
five in commutator errors after removing the positive square.
Each path difference has both endpoints within four steps of its
face. Bound the product of endpoint vector lengths by half the
sum of squares, then sum over translations of each path.
This gives $X^*X,XX^*\ge1-W$ as forms, the second by chirality.
For $S=|X|$, $S'=|X^*|$, the square-root order gives
$S,S'\ge1-W$ since $0\le W\le1/2$. For example integrate
$A(A+u)^{-1}$ with weight $du/(\pi\sqrt u)$ and use inverse
order. With $X=(2D-1)S$, expand $4DSD^*=S+S'+X+X^*$.
It follows that
\[
 \sum_\mu A_\mu=2DSD^*+1-(S+S')/2\le14D^*D+W .
\]

For a unit vector $\psi$ in the projected space cut it by a
multiplier increasing from zero at $\{W>t^2\}$ to one at graph
distance $r=\lceil1/t\rceil$, linearly with distance. If the
set is empty take one. Write $w$ for the result. The commutator
with $D$ costs $C/r$ by the two row and column sums of distance
times the exponential kernel. Hence $\|Dw\|\le Ct$ and
$\sum_\mu\|(1-T_\mu)w\|^2\le Ct^2$. The number of affected sites
on the chosen support is at most $C n^4/(\beta t^8)$ by the
tile energy and the $r$-ball count, since the support has a fixed
physical margin. Clip linear columns as in lines §3. Removing the
affected positions then costs $C\sqrt\ell/(\sqrt\beta t^4)$
in row norm plus $Cd$ from the clipping. Bad and omitted sites
cost $Cd$ by tiles (2).

In every good box replace $w$ by its ordinary box average in
the tree frame. The total counting norm error is at most
$C L(t+g L^{5/2})$ by (5) of tiles. Indeed ordinary differences
differ from covariant ones by the link error, and telescoping
nearest neighbours gives the interval Poincaré bound by squared
length, tensorized over four commuting averages. The projection
of each retained row onto these constants costs $C(d+aL)$ by
the column averages of tiles after freezing the profile.
The sum of these errors is $O(d)$ with the indicated powers.
Taking the supremum over $\psi$ proves the projection claim.
Consequently for the larger local mass window
\[
 B^2\le C[(a/m)d^2+a/t]\le C\beta^{-1/128}.                        \tag{5}
\]
Here $s(m)\ge\max(m,s)$ throughout. No density or spectrum outside
the tile was assumed typical.

## 4. Total variation and common limits

Everywhere in either window $B_v\le C\sqrt\beta$ and
$B\le C\beta^{(1+1/128)/2}$. The price from (4) on the exceptional
event of tiles (2) is therefore at most
\[
 C_R \exp(C_R\beta^{129/256})\,\beta^3/(nd^4)=o(1)
\]
after division by the **original** $Z_m$, since $\log n$ grows
linearly in $\beta$. On its complement use (4) and (5), or the
full-window estimate, to remove every nonempty list with vanishing
cost. To replace $M$ by $M^*$ telescope the exponential on the
bounded row event, at cost
$C_R\sum_{ij} r_i r_j |M_{ij}-M^*_{ij}(W)|$. Apply (1).
Thus
\[
 \frac1{Z_m}\int G_\beta\,
 \|Z-p_m\exp(\xi^T M^*(W)\eta)\|\,dU\longrightarrow0.               \tag{6}
\]
In particular for one ordinary pair the absolute variation over
the **entire** singular axis tends to zero before any cancellation
in the gauge integral. Both portions of every sharp window have
this bound, simultaneously for either chirality. A corrected
equation pair is zero, and one mixed pair in field order gives
$-M^*_{ij}$. This includes contacts. For distinct supports only
the corresponding off-diagonal distribution remains, here zero.

Push (6) to the graph and use lines §2 on the bounded limiting
polynomial. The resulting limit in joint variation uses product
Haar on distinct oriented intervals, with the empty spectral
list. For $k$ equations followed by $l$ ordinary rows its field
coefficient vanishes unless $k=l$, and then equals
\[
 (-1)^{k(k-1)/2}\det[-M^*_{i,k+j}(W)]_{1\le i,j\le k}\ dW .           \tag{7}
\]
The source sign for grouping alternating pairs is
$(-1)^{k(k-1)/2}$. Moving $2k$ left tags past their fields adds
$(-1)^k$. Products with surplus four and higher are covered by
(3)–(6) without excluding any saturation history. For every
finite cutoff at $m=0$ the undivided (2)–(3) continue to hold.
The estimate (6) is only asserted on the positive windows.
For a nonzero mixed determinant choose dual spin rows for $C^{-1}$
with one common smooth bump and identical elementary transports.
One obtains a nonzero pair. Disjoint translated copies give a
nonzero determinant of arbitrary fixed size. The local types
have the stronger positive-definite matrix (10) of tiles.
For two separated groups of odd total field degree with fixed
positive-width transported supports, each nonzero term of (7)
would require a mixed connection between groups. The mixed entry
is supported at coincident sites so their limit vanishes.

Taking twice the radius bounds the tail above degree $l$ by
$C_{2R}2^{-l}$ asymptotically. This proves absolute convergence
also for countable lists of summable radii by monotone summation
of the estimates. For varying finite sublists of a fixed countable
list use exhaustion: terms hitting omitted labels are bounded on
the good event by a constant times the omitted total radius by
the subset estimates (4), and the exceptional cost is uniform.
At fixed cutoff all row bounds are finite. The same cylinder law
thus applies on all overlaps. Exterior permutations carry their
original signs, deleting a tag sets its radius and variable to
zero, and linear combinations use multilinearity. Complex
conjugation of the limiting pairing uses real adjoint transports,
real $C^{-1}$ and conjugated profiles and multipliers. The adjoint
order is checked in §5. Reversal and subdivision use the same
shared variables before and after the limit.

At fixed positive degree $b$ allow smooth joint tests $\Phi$ on a
fixed compact product. Extend with compact cutoffs into a periodic
coordinate cube and Fourier expand. Shell $J$ costs
$C_b(1+J)^{4b-1}$ frequencies, at most $C_b(1+J)^b$ in the
product of $C^1$ seminorms, and $(1+J)^{-6b-2}$ times
$C_b\|\Phi\|_{C^{6b+2}}$ by integration by parts in a maximal
component. The remaining sum converges. This gives uniform
distribution bounds and convergence, including joint tests
on pair diagonals, with a further multiplier supremum if present.
Grid boundaries have zero continuum volume in the remaining
independent coordinates. The order-zero reading is the vacuum.

## 5. Rotations, strictly supported reflection and the volume orders

For the tensor and ray tests of D06.1 use the first family of
§1 without the supplementary axis-dependent block rows. In the
four-space law (7), $G$ acts on types and the plane metric on
two-forms by tiles (10). The right orthogonal action on the six
columns commutes with polar extraction, including the zero convention
at rank loss. There is no Hodge term. The spin lift preserves
$C^{-1}$ by the charge transpose of the two-blade generators.
Act simultaneously on spinors, two-forms, positions, anchors,
polygon and profiles. This preserves exactly the diagonal integrals,
the equal-anchor relation and the joint Haar graph rule. Lebesgue
measure is invariant. Thus all the limiting distributions are
translation and Spin(4) covariant, including rotations of electric
into magnetic planes. The lattice ray prescription can be rebuilt
after every motion as its limit holds at each resulting geometry.
Continuity on smooth tests follows by the distribution seminorms
on a common compact. The graph transformation uses joint motion
of the labels, without claiming total-variation continuity of a
single path moved in an otherwise fixed graph.

Place the reflection plane between adjacent time slices and choose
the physical origin there. Use words, including their polygon,
anchors and ray segments, a positive distance $\tau$ from it
on one side and from the opposite seam. The translation by half
a lattice spacing in this convention changes profile quadrature
by $O(a)$. Use the exact antilinear order reversal
$S=C\gamma_4 r$ of [temporal §2](temporal.md). A positively
oriented electric clover changes sign and a magnetic one does
not, by reflecting the four leaves and reversing the electric
ones. The polar array transforms with the same right signs.
Rays and links are reflected in their actual order. In particular
$\overline{D_m(U^\theta)} S=S D_m(U)$ by temporal §2 and
the charge transpose. Thus the reflected equation rows are
the corresponding reflected spin rows. Also
$S C^{-1}S^T=-C^{-1}$, exactly the sign canceled by order
reversal of a surviving pair. The equation correction has
this same rule by its explicit charge product. A nonzero local
contact carries either zero or two electric signs.

In the insertions and their **internal** corrections in each half
replace $D_m$ by its first $k=\lfloor\tau/(8a)\rfloor$ sign-series
terms $D_{m,k}$. Keep the action unchanged. Each path has length
at most $2k-1$, clovers have radius one and rays stay within
$O(\eta)$ of their segments, with $\eta$ as in lines §2.
These representatives have strict support. The charge and
reflection identities hold for the polynomial by its odd
Hermitian sign approximation. Its cross correction vanishes
by range. The corresponding exact separate and joint corrections
differ by a cross term bounded by $C\beta a^{-1}(97/98)^k$
per pair, by the same range and the row bounds. For the truncated
joint reading the residual equation and changed mixed kernels
before the row factors are
\[
 a^{-1}D_{m,k}D_m^{-1}(D_{m,k}-D_m)C^{-1},
 \qquad (D_{m,k}-D_m)D_m^{-1}C^{-1}.
\]
Thus the changes after integration are bounded at radius $R$ by
\[
 C_R\frac{\beta}{a m}(97/98)^k
       \exp[C_R\beta(1+a/m)]\le C_{R,\tau}e^{-c\tau/a}.
\]
For this estimate interpolate the pair exponents at fixed gauge,
use the bound $C\beta$ on products of row norms, and integrate
against the positive original vacuum. The residual is exponentially
small even with the smaller local masses. In particular the difference
between separate and joint subtractions does not require a contraction
of two equations across the plane to be discarded by fiat.

No limiting mixed pair connects the two disjoint time supports.
The one-half graph variables are on disjoint intervals and hence
independent Haar. Apply (7) in each half including its signs.
Reflected internal rows obey the same estimates by the finite
change of variables. For the mixed rows across the halves the
supports themselves are disjoint. Hence for every finite list of
such words, writing $s$ for their integrated limit,
\[
 \lim\omega_m((\Theta F_i)F_j)=\overline{s(F_i)}s(F_j)
\]
also with strict representatives. For any complex linear combination
the limiting quadratic form is the squared modulus of its vacuum
reading. Its null space is exactly $\ker s$, including every odd
word. With the identity present the quotient has dimension one.
This gives no excitation or positivity for the unrestricted
physical source algebra.

Finally take the unmarked local linear columns with both spinor
types. All the estimates including (5) and the distribution
seminorms hold at the same parameters for every $i\ge j+c_0$,
with $c_0$ chosen from the fixed support. They imply agreement
of the joint limit with the spacing limit at each fixed sufficiently
large physical side $3^{i-j}$ followed by increasing that side.
For the opposite order, at fixed $j,m>0$ use compactness of the
countable product of link groups and take a weakly convergent
subsequence of periodically lifted gauge probabilities with the
seams placed outside growing supports. Equivalently extract first
on a countable dense set of continuous cylinder functions and
extend by the sup norm. This procedure includes every linear
clover reading: the unmarked $D_m^{-1}$ is uniformly approximable
by finite paths at fixed $m$ using
$\sum_{l\ge0}(I-D_m^*D_m)^l D_m^*$ and finite §2, truncating
the first series before approximating its finitely many factors.
The same is true of the original subtraction. Thus every fixed
degree on every compact support has a common subsequence, and
any common choice preserves the uniform bounds. Alternatively,
on a countable dense family of test profiles take the same
diagonal extraction, extending by the stated seminorms. Since
the cutoff error is independent of the enclosing volume, every
such subsequence yields (7) as $j$ increases. This proves the
third order without any upper growth restriction on the volume.
