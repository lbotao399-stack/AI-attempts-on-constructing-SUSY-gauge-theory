> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# Transport of the local charges to the magnetic probe and the value of the square

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We use [Magnetic floor (2)](magnetic-floor.md)
and the selected four-AP theory A with zero residual mass.
Use both ordered limits of [Pure chiral mass](pure-chiral.md).
We write $\omega$ for the physical A state and $p$ for a
limiting functional on P constructed below. The P
functional has periodic spin. It need not be positive
on reflected words or invariant under continuous
rotations. All centered local fields use **A means**,
including in P.

## 1. Linear comparison and separated tests

Use the actual increasing schedule and the A numerical
coefficients in the P fields. We extend the local
comparison of Magnetic floor §4 to the marked weights
of [Flux collapse](flux-collapse.md), following
[Functional §§2–3](../mass_gap_20261227/gap_periodic_functional_dec27.md).
Write $M_s=M_{0,s}$, $R_s=(n_s/b_s)^{3/4}$ and $T$
for the depth. There are three useful consequences
of the schedule delays. For any of the fixed lists,
after the finite initial levels,
\[
 R_{s+1}\ge3R_s,\qquad R_s\ge c M_s^{2/3},\qquad
 \prod_{l=0}^s (1+p_l+M_{l+1})^C
       \le \exp(C'(1+\log M_{s+1})^2).                             \tag{1}
\]
Here $p_l$ is the enlarged absolute step bound
of Magnetic floor (5), allowing fixed powers
of the ratio and neighboring parameters. Indeed
$x_l=x_0+(11/(3\pi^2))\log M_l$,
$b_l=\lceil\log^2 x_l\rceil$ and $p_l,L_{l+1}
\le C_\eta M_l^\eta$ for every fixed $\eta>0$
by [Fixed period §3](fixed-period.md).
There are only $O(1+\log M_{s+1})$ factors.
In particular (1) is absorbed by any fixed
fraction of $e^{cR_s}$. A finite prefix costs
fixed constants depending on $d$.

Here is the estimate with one insertion. Include
a spare cover unit and the physical profile units
in the bound $K_s$ for its A input at $s$, allowing
$K_{s+1}/K_s\le p_s$. Use one compact chart of P
with margin, and its chosen lift in A. Allow the
chart to contain all of a smaller cluster. Outside
a chart with margin a read of this cluster has
a cover at least a constant times $\nu_s=n_s/b_s$,
up to the fixed support factors of that step.
For a fixed physical region, the number of possible
anchors at cover $k$ in A or P is at most
$C_j(1+M_s+k b_s)^4$. The spare exponent pays
for large $k$, and the powers of $M_s$ from a
total sum are absorbed in a decreased long
exponent. This keeps the comparison independent
of the large period. In particular there is
no summation over copies of the region in A.

For the difference $d_s$ of corresponding arrays
including discarded long terms and the difference
$\delta_s$ of their numerical emissions at this
step, one has, on the tail,
\[
  d_s+|\delta_s|\le
       p_s\big(d_{s+1}+e^{-cR_s} K_{s+1}\big).
                                                                    \tag{2}
\]
Use per-root bounds here, before summing the emissions.
To verify (2) on a cancelled linear combination,
write the difference as the P step on the **whole**
input difference plus the change of step on the
**whole** A input. The former uses the linear
bound without short zeros. In the latter telescope
one unmarked occurrence with Magnetic floor (5)
as its norm, or take the long cost before releasing
its cover. The extra distinguished occurrence uses
the two-input bound of [Physical step §6](physical-step.md).
Even the restoration of a negative test is in the
same complete record under this comparison.
These estimates also apply to a merged single
mark and a signed subtraction. If the input bound
uses the final reserve, start with the extra output
exponent one step earlier from the one-input bound
of Fixed period (1), allowing a factor $p_s$.
Numerical emissions are compared before being
taken outside the integral. At the bare end
common lifted stencils have zero difference,
or the exponentially small path tail for a
kernel stencil.
Divide (2) by $K_s$ and use (1). Induction gives
$d_s+|\delta_s|\le C K_s e^{-c'R_s}$ after one
decrease of the rate, also absorbing the finite
initial steps. The same proof works starting at
a lower level with an initial difference
$O(K_s e^{-cR_s})$ there.

Consider first centered single fields in a fixed cut
and bounded test sets. Use $K_s=C M_s^b$ with $b$
large enough from Fixed period §2. The raw numerical
emissions of A are removed also on P. The remaining
emission differences are summable by (1)–(2). Passing
from this A subtraction to the actual A mean costs a
bounded number in the ordered limits by [Volume currents
§3](volume-currents.md). This implements the same raw
centering, including the translation correction if
used. The terminal arrays and their integrals in P
are bounded by Magnetic floor (2) and the absolute
upper estimate there. More generally the same
assertion scales by $\epsilon_T$ for an insertion with
$K_s=\epsilon_T C M_s^b$, provided its A mean after
the first subtraction has this bound. For this small
insertion at a fixed A period that last estimate
follows from the terminal absolute bound with a
constant depending on the A period.

For fixed separated words a first meeting between
labels at level $s$ has a spare output factor
$\exp(-c M_s^{9/10})$ for large $s$. Indeed the chart
distance of the tests is bounded below in P, and
the complete support must reach them to within
the two descendant cells. The loss of local factors
and $b_s$ is subpower by (1). There is no initial
contact between these labels. Use the marked
multilinear estimate of Physical step §6 for the
join, **before** extracting its scalar. After that
vertex even the bound on all remaining operations
in (1) suffices, with $C$ enlarged by the fixed
number of labels. To see this for disjoint joins
follow their trees separately up to their first
common vertex. At most the number of labels minus
one vertices can be nonlinear and the other lines
cost at most $p_l$ at each step including preimages.
The numbers of choices of levels are polynomial
in $1+s$ below a join at $s$. Thus the summation
over the highest joins is absolute and preserves
the small factor of any distinguished insertion.
For a single group of spectators alone use this
argument before multiplying by an external number.
All these bounds use the P vacuum once, including
when the exterior is empty.

Take limits of P readings on countable dense
test lists, first for every fixed A period and
then along the selected A periods. The bounds use
a fixed finite derivative order per profile and
are uniform in each limit. Use partitions into
small charts separately for each insertion, with
the chosen A mean on its own chart. The nonscalar
stencils and the raw centered subtraction translate
on the fine mesh in the respective spin lifts.
The seam change of variables is by the indicated
conjugations with unit Jacobian. Thus simultaneous
local translations hold in the limit by smooth
test continuity. This argument does not translate
a coarse emission by a fraction of a coarse cell.
It gives a separated distribution $p$ with
$p(1)=1$ and no further division.

## 2. All A null fields, with the same scalar

On each cut the construction in [Thin frame §§4–5](thin-frame.md)
gives the entire centered kernel as a limit of the
spaces $\mathcal N_{i,T}$ of actual row coefficients.
In detail the row spaces have constant dimension
equal to the free nullity, and each accumulation
plane lies in the A kernel by the estimates on
separated words. The upper bound in Thin frame §5
makes these dimensions equal. Thus a vector in
the A kernel can be approximated by uniformly
bounded vectors in the row spaces in the ordered
limits, taking convergent projections first at
each A period. The centered identity at the bare
end for any such vector has the form
\[
      \overline O_{i,T}=R_{i,T}
                  -(G_{i,T}-\omega_{i,T}(G_{i,T})).                 \tag{3}
\]
Here $R$ is the corresponding combination of the
equation rows (3)–(4) and summations by parts of
Thin frame, and $G$ the row remainder after
subtracting the effective columns. The empty
equation reading is zero. Coefficients in the
identity are those of A. For P use the P equations
and the difference with these same bare columns
in defining $G$. The A number in (3) stays fixed.

For $G$ the bound (5) of Thin frame is at most
$C M_T^{-1+3\epsilon}M_s^{b-3}$ through upper
weight $b$. Scalar emissions are separate.
Consequently (2) and the small-insertion assertion
of §1 apply with $\epsilon_T=M_T^{-1+3\epsilon}$.
The cancellation uses the whole linear difference
at every step. In particular the sum of **P minus
A** scalar emissions and the A mean left after
removal of the A emissions both tend to zero.
At the top the exponentially bounded paths in
$D$ and its derivative are compared on common
lifts before compression, so the winding cost
beats the fixed powers from the row coefficients.
For the gauge force the differentiated collar
is taken with its weight at the first integration
as in [Full divergence §1](full-divergence.md).
It has the identical local input on the lifts,
and the full differentiated seed bound on failure.
No division by the cutoff function is involved.

For $R$ integrate by parts on P itself. In the
gluino identity the removal passing through the
row polynomial gives its own deletion term.
The gauge variation differentiates the polynomial,
all its transports and the weight, with the trace
and both deletions of Thin frame (4). Periodic
translation is an exact change of variables for
the summations by parts. Only a term hitting a
separated test remains. The local hits vanish
and all others have a path of length at least
$c/a_T$. The overlap polynomial estimate of
[Reflection rate §1](reflection-rate.md) with
a differentiated path if needed gives a pointwise
exponential bound in this distance, times fixed
powers of $1/a_T$ for position sums, stencils
and row coefficients. Here is a direct bound
for integrating the remaining letters in this use,
even for a bounded link coefficient depending on
all the links.

Use the identity of [Paired square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
on the centered coordinate slots after expanding
the raw stencils. It applies unchanged because
the P transitions preserve the quaternionic
structure. Expand in definite chiralities and
apply Cauchy–Schwarz to each product of square
roots of paired coefficients in that identity.
Their signs are the complete-line signs. To bound
each integral sum the positive pairs over colors
at their specified sites. These are local invariant
two-letter insertions, with repetitions allowed
and their exact centered contacts. For fixed count
$m$ expand with one nilpotent label per pair.
Charge up to $m$ active lines at each step by
$p_l^{C_m}$ including preimages. There are at
most $m-1$ nonlinear vertices, and at most $m$
numerical extractions each with at most $n_T^4$
site choices. The unrestricted terminal estimate
of Magnetic floor and its vacuum bound give a
normalized cost at most $\exp(C_m(1+\log M_T)^2)$
by (1). In particular this argument needs no
polynomial bound on the accumulated product of
all the $p_l$. This cost is absorbed by the
exponential in $1/a_T$. The removal of internal
contacts used here is exact on the full exterior
polynomial at singular as well as regular ranks.

Thus both terms on the right of (3) vanish on P
beside any fixed separated physical word, first
at fixed A period. The bounded vector limits in
§1 prove that $p$ factors on each argument through
the centered A quotient, with the unit added
separately. In particular the divergence of every
chosen supercurrent vanishes in P away from the
other supports. Indeed this derivative is already
an A null field by Full divergence and the A
mean of a derivative is zero. This passes the
actual current directions without solving any
linear system on a P Gram matrix.

## 3. The same coefficient for a moving pair

Let $j$ be a large interior level in Flux collapse,
$r=a_j$, $X=\exp((1+\log\log x_j)^7)$. Write
$h^{r,z}(y)=r^{-4}h((y-z)/r)$. Take two fixed
centered fields $V_1,V_2$ of weights bounded by
$b_1,b_2$, and fixed smooth compact shapes $h_1,h_2$
with disjoint supports. Put $\sigma=b_1+b_2$ and
$Y_z=V_1(h_1^{r,z})V_2(h_2^{r,z})$. For each allowed
cut $u$ of the product parity, and each smooth
compact shape $\psi$ of integral one, there is
**one** centered vector $D_j$ through $u$ such that
for $\nu=\omega,p$ and exterior separated $W$,
\[
 \left|\nu(Y_z W)-\omega(Y_z)\nu(W)
            -\nu(D_j(\psi^{r,z}) W)\right|
               \le C_W r^{u+1-\sigma-1/10}.                        \tag{4}
\]
The exterior may be empty. Its profiles stay in
a fixed compact region, with positive mutual and
center distances, measured in the respective
geometry. Constants are uniform over fixed bounded
smooth sets. In particular (4) can be integrated
in the center against any fixed smooth test.

Here are the details of the simultaneous bound.
First use the normalized moving inputs of
[Flux collapse §2](flux-collapse.md), with
$h((y-z)/r)$ before unit-mass rescaling. Take
$z$ a grid center at zero. Above $j$ the A arrays
for the singletons and their joint coefficient
are bounded by $K_s=X^C M_{j,s}^C$ by Thin frame
§2. This includes the alternative output used
for the subtraction with coordinate cost $X^C$.
For a singleton apply (2). For the pair, a
difference comes from one changed singleton, a
changed unmarked occurrence, a long list, or
linear propagation of a previous difference.
The first three cost at most $p_s K_{s+1}
e^{-c'R_s}$ by the two-input bound after raising
the fixed exponent in $K_s$. For the fourth use
(2). Thus all P changes on these lists at $j$
are bounded by $C X^C e^{-c''R_j}$. The same
holds for the sum of numerical changes from
levels above $j$, since the powers for root
counts and $M_{j,s}$ are absorbed by decreasing
the rate. For the singletons this compares
the emissions after using the A subtraction
in both, leaving the same pending A numbers
below $j$.

Now use exactly the merger and choice of whole
output of Flux collapse §§2–3 on A. The regular
products and exceptional collections are formed
on P with the same marks, the same output and
the same numerical subtraction. For a clump
of cover $k$ the neighboring exceptional series
costs at most
\[
 \exp\!\left(C k(1+b_j)^4
              (e^{-c S_{x_j}^2}+e^{-c'R_j})\right)\le e^{k/8}.
\]
Telescope a difference on one clump or neighbor.
The resulting factor polynomial in $k,b_j$ is
absorbed by a spare cover unit and $X^C$. Thus
the merged difference still has cost
$C X^C e^{-c''R_j}$ including its number.
The merged label here is the **whole** signed
cluster variable, including any exceptional
choices. A coefficient that had already met
an exterior test has the fixed-distance gain
of §1 at or above $j$. The same connected-cover
argument applies to a new meeting in the merger.

Below $j$ apply (2) to the complete tuned A residual
with
\[
              K_s=X^C M_{s,j}^{-\theta},\qquad
              \theta=u+1-1/100,
\]
by Flux collapse (4). The ratio is just
$L_{s+1}^\theta$. Since the whole variable
appears linearly until a first exterior meeting,
the P bound is $C K_s$ also. The A number cancels
all A emissions of the residual. The excess on P
below $j$ has absolute sum bounded by
\[
 C X^C M_j^{-\theta}
     \sum_{s<j} M_{s+1}^{4+\theta} p_s^2 e^{-c' R_s}
         \le C' X^C M_j^{-\theta}.
\]
The terminal bound costs this same order.
At a first meeting at $s<j$ keep the factor
$M_{s+1,j}^{-\theta}$ on the incident line.
The additional $M_{s+1}^\theta$ relative to
$M_j^{-\theta}$ is paid with (1) by the separation
gain at $s$, summably. The fixed early levels have
bounded $M_{s+1}^\theta$. A proper internal sublist
alone cannot yield the whole coefficient after
merging unless another cluster label has already
met an exterior entry at or above $j$, by the
square-zero marker rule in Flux collapse §2.
In that case the gain at $j$ or above absorbs
the entire remaining bound (1), including all
powers of $M_j$. This covers joint scalars too.
The A estimate with the empty word and the same
number costs $C X^C M_j^{-\theta+1/200}$ by
Flux collapse §3. Centering each sublist at its
A value costs at most $X^C$ per omitted singleton
in moving coordinates by Thin frame §2. When
centering the output, change its numerical part
by the same A value in both functionals. Now
replace the remaining number in both by the
actual A pair using that empty-word estimate.
As in Flux collapse choose limits at fixed $j$
on a further subsequence without altering the two
functionals. On the quotient the needed convergence
is finite dimensional by §2. Translation of all
tests gives the same vector throughout the stated
center region, using translations after the
limits. Conversion of the two inputs to physical
units with normalized shapes costs at most
$C M_j^{\sigma+2/100}$ by Flux collapse (6).
Write the output in those reference units with
the integral-one $\psi^{r,z}$, absorbing its
$r^4$ in the vector. Since $X^C=M_j^{o(1)}$
the claimed exponent follows.

## 4. Reading a flux on the quotient

For a charge $Q$ use its actual A current $J$
including the normalization of [Common domain](common-domain.md).
For a centered field $V$ through weight $b$ choose a
unit-mass shape $\psi$ and a smooth compact $F=1$
near its support. Apply (4) to
\[
      H_z=J_\mu\big(\partial_\mu[F((\,\cdot-z)/r)]\big)
                                V(\psi^{r,z}).
\]
The first input is $r^3$ times one with normalized
shape $(\partial_\mu F)^{r,z}$. Thus $\sigma=b+7/2$
before this factor and $u=b+1/2$ gives error
$O(r^{9/10})$ afterwards. Use the **identical**
$\psi$ for the output. The A mean is zero by
its flux and Ward identities. In A the measurement
with an exterior is exactly the measurement of
$(QV)(\psi^{r,z})$ there. If the rescaled output
is $D_j'$ this gives
\[
             \|D_j'-QV\|\le C r^{9/10}.                            \tag{5}
\]
Indeed take finitely many pairs $(g_l,W_l)$
separating the centered quotient through $u$
by $\omega(U(g_l)W_l)$. Their matrix with
$g_l$ replaced by $g_l*\psi^r$ still has a
bounded left inverse since it converges to the
original matrix. Integrating (4) against $g_l$
gives (5) with no estimate on a derivative of
$D_j'$. This only inverts a matrix of A tests.

For P take any $g$ in a small chart and a smooth
cutoff $F_0=1$ on a neighborhood of its support,
zero near the exterior $W$. For small $r$ we
can replace the moving cutoff on the left by
$F_0$ at each $z$ in the support of $g$. Their
difference is supported away from both the
insertion and the exterior so §2 applies. Integrate
against $g(z)$ and use (4)–(5) and §1 on the
output with $g*\psi^r$. Taking $r\to0$ proves
\[
        p\big(J_\mu(\partial_\mu F_0)V(g)W\big)
                    =p\big((QV)(g)W\big).                          \tag{6}
\]
The same formula for a constant input follows
from the empty divergence. By partitions it
holds for arbitrary disjoint test supports in
P. For one test choose $F_0=1$ globally since
the spin is periodic. For several, take local
cutoffs at the insertions and the complementary
function $1-\sum F_l$. The latter has vanishing
flux by §2. Move the currents to the indicated
slots in order, obtaining the graded sum with
sign $(-1)^{\sum_{k<l}|V_k|}$. Thus the same
physical $Q$ obeys the separated Ward identity
on P for each of the four choices.

Set $S=\varphi$ from Pure chiral mass (5).
In particular both dotted charges kill $S$.
By the translation bracket every derivative
of $S$ is a linear combination of dotted
variations of its opposite-charge descendants.
Consequently on P both derivatives of the pair,
in its first and its second variables, vanish
off the diagonal. A distribution with all first
derivatives zero on a connected open set is a
constant distribution, by mollifying on balls
and comparing on overlaps. The complement of the
diagonal in the square of the four-torus is
connected. Let $s_P$ be this constant. The marks
in Magnetic floor (2) converge to these very
insertions by §1, Pure chiral mass §3 and the
common A subtraction. Hence
\[
  s_P=d^{-8}\lim_i\lim_N
             \frac{\mathcal Z_P(f,g)}{\mathcal Z_P}
              \ \ge\ d^{-8}c/C>0                                  \tag{7}
\]
for the unit-side integral-one profiles of that
proof, on the extracted subsequences. No coincidence
limit on the torus has been taken.

## 5. Neutral exactness without angular projection

We record the finite algebra used here. Choose
$q$ one of the two annihilating charges in (5)
of Pure chiral mass and name the spin weights in
the convention of [Filtered charge §3](filtered-charge.md),
reflecting the names of the spin groups and signs
of character together where needed. On the
**centered** physical quotient through weight six,
\[
           c_{\rm ph}=0,\quad qU=0
                 \quad\Longrightarrow\quad U=qV
                     \quad(w(V)\le11/2).                           \tag{8}
\]
No scalar-spin restriction occurs in (8).
Split by the left weight $n$. The compact action
here is on the A quotient. The components of
$qU$ have separate weights $n-1/2$, so each
component is closed. Every component of $U$
lies in $\beta=w+n\le6+n\le9$ since $|n|\le w/2$
on the jet generators and hence on each weight
quotient. The bound follows directly from
spin $1/2$ for a derivative or a gluino, at
most one for curvature, and their weights.
Use the finite contraction of Filtered charge
(4) on $\beta\le6+n$. The diagonal on the
remaining generators has $3N/2=\beta\le9$.
By [Two scales (7)–(8)](two-scales.md) and
the supplied [Physical, Corollary 8](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
the only possible nonconstant diagonal classes
with $N\le6$ are at $(2,2)$ and $(6,2)$.
Both have character two. The unit was removed
by centering. Thus at the top grade of any
neutral cycle its component is a diagonal
boundary. Subtract the full boundary of a
primitive at the same grade. Lowering terms
remain neutral and the process terminates on
this finite cut. Restoring contracted pairs
keeps $\beta\le6+n$, and the primitive has
left weight $n+1/2$, giving $w\le11/2$.
A centered equality modulo the unit lifts
literally since $\omega(qV)=0$. This proves (8)
using the supplied ranks without any new
perturbative evaluation.

Take $Y_z=S(h_1^{r,z})S(h_2^{r,z})$ with
the two shapes now of integral one. In (4)
choose $u=6$ and $\psi$ also of integral one.
Its constant term is $\xi$ by Pure chiral mass
(7). In A the coefficient $D_j$ can be projected
onto character zero with error $O(r^{9/10})$
in norm. Indeed apply the four character
transforms to (4) on A and invert finitely many
smoothed detector rows as in (5). The two factors
have total character zero. Also
$\|qD_j\|\le C r^{9/10}$ by applying the same A
expansion to the varied exteriors through weight
$13/2$. The A Ward sum on the pair has zero
input variations, and the variation of the
constant term vanishes. Smearing in the center
again uses a bounded left inverse. Both estimates
are in fixed coordinates. In particular no
inverse power of $r$ multiplies a Ward error.

On the neutral subspace through six choose a
fixed complement of the kernel of $q$. The
inverse to its image is bounded. Hence by (8)
there are $V_j$ with
\[
                 D_j=qV_j+O(r^{9/10}).
\]
There need be no bounded sequence of primitives.
For each $j$, $p((qV_j)(\psi^{r,z}))=0$ by (6)
with empty exterior. The error is tested by the
fixed P one-point row, independent of $r,z$
because of translation invariance and unit mass.
Consequently (4) with empty exterior on P gives
$|s_P-\xi|\le C r^{9/10}$. Let $j$ grow. We have
proved on the selected A sequence
\[
 \boxed{\displaystyle
      \xi=\lim_i\lim_N
        \frac{\mathcal Z_P(f,g)}{d^8\mathcal Z_P}
       =\omega(S(x)S(y))\ \ge\ d^{-8}c/C>0,\qquad x\ne y .}         \tag{9}
\]
Since every joint extraction gives the same
number, (9) also holds with successive upper
and lower limits on the retained A indices.
This last statement means equality after the
outer limit, without requiring uniqueness of
any auxiliary P functional at a fixed A period.
The A expression in signed microscopic units is
exactly (7) of Pure chiral mass. For the even
mass calibration in the fixed history multiply
the square by the **square** of the comparison
factor in Pure chiral mass (6).

In the product of [Common product §§1–2](common-product.md)
the unit coefficient of $\mu(S,S)$ is the same
$\xi$, since every separated pair has this
expectation and the subtraction preserves constants.
The remaining field is a neutral closed vector
through six. Thus $\mu(S,S)-\xi 1=qV$ with the
same bound of $11/2$ on a primitive. This is
a physical identity up to a specified exact term
on the chosen quotient. Equation (9) determines
the coefficient by converging lattice readings
and proves its sign. It does not evaluate a
conversion to a separately defined continuum
coupling scheme.
