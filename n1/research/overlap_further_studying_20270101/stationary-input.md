# The stationary gauge inputs on the same massless history

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This note supplies the ordinary gauge
inputs to [Stationary history](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
and to the two local cumulants in [Step §2](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
Only the auxiliary gauge blocking is at issue. In particular the
fluctuation Hessian below is never a fermion inverse, even on a
configuration with unsaturated zero modes.

Use the physical choices of Step, including one common $\kappa>0$
for bond noise, the Haar density and centered predictor. Use
[Completion](gauge-completion.md), [Frames](quaternion-frame.md),
[Windows](window-floor.md), [Remote response](remote-response.md)
with their [extension to that schedule](schedule-comparison.md).
Below we connect these estimates to the existing proofs in the
repository for the classical coefficients, gauge determinant and
adjacent scale comparison. For equation numbers and the prescribed
operations see [the pinned source §§7–9 and 122](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).
We use no assertion about chiral matter from that construction.

## 1. Uniform existence on the physical slice

At a fixed step type take the unmasked input with its prescribed
transported curvature terms up to degree four. Initially suppose
their absolute exponential path sums are within bounds $R_3,R_4$.
The induction supplying these bounds is below. Write $S(a,B)$ for
this action plus the actual noise price on
$U=\exp(a)\bar V(\exp B)$. The tree entries of $a$ are set to
zero. The slice equation $F(a,B)=\partial_a S(a,B)=0$
has an analytic solution near zero with radius **independent**
of the torus, tag configuration and finer cutoff at this fixed
type.

Here are the details of the uniform assertion. A path of total
native length $l$ on a sup ball of radius $\delta$ contributes at
most $C_L e^{C_L \delta l}$ times its absolute coefficient.
For the first three derivatives, sum over the ordered struck
edges, also allowing repeats, at cost $C_L(1+l)^3$. For a
fixed output of $F$, a struck occurrence fixes the common
translation up to at most a polynomial in $1+l$ and a fixed
residue count. The same estimate holds on a torus by summing
lifts first. Include the local chart factors and, for the
predictor, the bounded derivatives on the smaller chart of
Frames. Taking $\delta$ small compared with the path rates
gives a common bound $C_L$ on $F$ and its first two
derivatives in supremum norm. Here constants include the
chosen input radii. At zero $F=0$ and $F_a=G_0$ is exactly
the Gram of the direct and transported curl and the rooted
noise, since the extra terms start at degree three. On the
slice each nonzero flat row is retained. Its inverse has
absolute row sum $C_L$ by Windows §§1–3, whose proof applies
also with uncut kernels and no seeds. The map
$a\mapsto a-G_0^{-1}F(a,B)$ is strictly contractive on a
fixed smaller sup ball and maps it into itself on decreasing
the radius for $B$. Iteration gives the complex analytic
solution. Thus the change of tree below acts on a genuine
stationary germ at each allowed cutoff.

Introduce a coarse group variable at every root, multiplying
the predictor on the left and by the inverse at the other end.
This enlarged action is invariant under all fine gauge
transformations, with the frames compensating at the roots.
Each orbit near zero meets the given slice uniquely. Set its
frames to one using root rotations and solve successively on
the trees. In Haar tangents this is triangular in the order
root, tree edges outwards, other links, with orthogonal diagonal
blocks. The volume Jacobian is one. The stationary value is
tree independent, and the Hessian determinant in coordinate
variables must be accompanied by the Haar density. In fact
under a chart transition with derivative $D$, stationarity
makes the Hessian change by congruence with $D$, and the
density changes by $|\det D|$. The combination
$\tfrac12\log\det S_{aa}-\log j_{\rm Haar}$ is invariant.
For a left relative coordinate of length $u$ the density
relative to its value at zero is $(\sin u/u)^2$ from
the unit three-sphere, hence the contribution to the
negative logarithm begins with $u^2/3$ per independent link.

At zero, the same tree argument applies even to the **cut**
Gram. Two linear slices are related by a root-fixed gradient.
The gradients drop out of the curl, including its truncated
linear postcomposition, and the rooted derivative. The slice
Jacobian is one. Inactive identity directions contribute unit
determinant. Thus pairing the local reference logs at zero
does not bias the prior of tree choices.

## 2. Uniform inputs before choosing the block ratio

Take $\mu=L^{-1}$. The analytic frames of Frames §1 are
defined when the sup norm of fine links in logarithms is
$c_j\mu$ for sufficiently small $c_j$. Indeed each pair path
and test loop has length at most $C_j L$. In the mean-zero
chart the gradient used there, divided by two and extended
by identity on the constant directions, has derivative
within $C_j\delta$ of identity in **both** absolute row
and column norms when all pair displacements and frame
logs are within $\delta$. Each pair-dependent entry
sees a normalized average, with diagonal correction of
size $C_j\delta$ and off-diagonal change bounded by
$C_j\delta/m$ for $m$ sites. Mean subtraction on either
side costs at most two in both norms. This supplies the
uniform inverse required in
[the weighted frame calculation §§1–2](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Theorem9-1-actual-frame-joint-weighted-gap-vertex-dec30.md).
Its pair multiplicities apply to these very paths. In
particular the two internal variations of a bond in the
centered chart cost at most the product of the two norms
$\mu\|a\|_{2,\rm patch}+|\chi_y|+|\chi_z|$ for joint
variations $(a,\chi)$, times $C_j$. Fixing a root before
estimating the centered tangent could instead introduce
an uncontrolled evaluation at one fine site.

The quotient calculation of §§3–4 there uses the
transverse lower bound $K\ge c_j d^*d$ and the centered
bond filter $F_l$, both verified in Schedule comparison.
To exhibit the scale of the principal contribution, the
high aliases after projecting out fine gradients have
squared norm controlled by the curvature energy in
$L^4\sum_l(\Delta_l+\mu^2)|a_l|^2$. Their total image
in the penalty has squared norm bounded by this same
energy times $L^{-4}\sum_{l\ne0}\|F_l\|^2/\Delta_l\le C_j$.
Set the frame tangent to zero by the principal site
parameter using the nonzero box multiplier. The principal
line inverse has norm $C_j/L$ and the principal weight
$L^4(\Delta_0+\mu^2)$ is at most $C L^2$. Thus the
quotient estimate includes the zero fiber. The gauge
condition, complex inverse bound and weighted vertices
in §§3–5 of that calculation now use only the verified
frame bounds, the analytic path sums, and the stationary
amplitudes $O_j(\mu)$ with first differences $O_j(\mu^2)$
from Schedule comparison. In particular the completed
inverse is bounded in the weighted norm on a coarse
strip chosen before $L$. The actual tree inverse used
in §1 required only a fixed-$L$ bound.

## 3. Constrained momenta and generated radii

We detail the division for the unmatched potential
coefficients to specify the lift used throughout. On
independent Laurent groups contract exterior slots by
$i_j$ with components $z_{j,a}-1$. The last contraction
$i_*$ uses the inverse product of these groups. The
operator $h$ of Completion §3 gives a right inverse
on positive-degree cycles, and also on degree-zero
coefficients vanishing at the identity in that group.
On a polynomial of range $R$ it costs a polynomial in
$1+R$ in absolute sum and at most $C(1+R)$ in range.
It lowers the joint order of vanishing at the identity
by at most one. All properties follow from the
one-coordinate difference quotient defining $h$.

For $t$ independent slots of exterior degree one,
suppose $i_* u=i_1u=\cdots=i_t u=0$, with last
degree $r>0$ and $r+2t>4$. To lift in the last
slot preserving the earlier equations, first omit
$i_t$ and use the independent groups $1,\ldots,t-1,*$.
They are related by an invertible integral monomial
change. Write $i_*a=u$, $i_*c=i_t a$. The second
lift is possible since $i_t u=0$. At $z_t=1$ the
restriction of $c$ is closed for the new last contraction,
has last degree $r+2$ and is closed in the first
$t-1$ slots. Induction gives a preimage $e$ there,
the case $t=0$ being zero in degree above four.
Extend $e$ independently of $z_t$. Then $c-i_*e$
vanishes at $z_t=1$ and has degree zero in slot $t$,
so $c-i_*e=i_t f$ preserving the first $t-1$ equations.
Now $a-i_* f$ is the desired lift. Each operation
uses only a fixed strip loss and the polynomial bounds
just given, including the monomial changes.

For three or more slots this gives the full curvature
lift by lifting the dependent slot first and the
independent ones next. For a null curvature tensor
$B$ with $\prod i_j B=0$ including the last slot,
apply the same argument in last degree two to
$(\prod_{j\le t} i_j)B$. Lift the resulting preimage
in the independent slots and subtract its last
contraction from $B$. The product of independent
contractions now vanishes. The commuting independent
projections $h_j i_j$ have zero product on the
remainder, and telescoping one minus their product
writes it as a sum of single contractions by the
homotopy identity. These are the null terms used by
[the physical curvature conversion §§4–5](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Step6-gauge-curvature-elimination-actual-root-remainder-dec30.md).
Signed permutations, shifts of face origins and
reality can be imposed by averaging the whole lift.
These operations preserve the equations and cost
only bounded changes in rate and range at each fixed
arity.

For two slots let $a,b$ denote the opposite contractions.
Given $aT=bT=0$, set
\[
    X=h_a T,\quad Y=h_a bX,\quad
    {\cal L}(T)=h_b(X-a h_b Y) .
\]
If the second degree of $T$ is one, $Y$ has second degree
zero. It vanishes at the identity provided $T$ has order
at least two. Under that condition $b h_b Y=Y$ and
$ab{\cal L}(T)=T$ with order loss at most two.
This applies to the potential tensor in degree $(1,1)$
and also to $T=bB$ for a null two-curvature kernel of
degree $(2,2)$ when $B(1)=0$. In the latter case subtract
$a {\cal L}(bB)$ from $B$ and lift the remainder by
$h_b$. For an invariant scalar gauge kernel the condition
on $B(1)$ follows by polarizing $abB=0$ at degree two.
The two alternating pairs also alternate between their
first entries, so the value is a four-form, killed by
a coordinate reflection. This use of reflection does
not apply to an arbitrary chiral marked coefficient.

These operations give the needed uniformity in the
[classical recurrence §§1–5](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Theorem9-1-actual-gauge-classical-curvature-radius-dec30.md).
To state the induction explicitly, the first unmatched
link tensor is closed in every argument by the exact
gauge invariance of the stationary value. Solve the
cubic equation, make the full transported extension
and include its fourth-order term before solving the
quartic equation. Use the same procedure to compare
the bare unmasked base with the Wilson action. At
the terminal level $K=d^*d$ and $\widetilde H d=d$,
so the latter comparison starts in degree three.
In the induction the cubic and quartic radii satisfy
\[
 R'_3\le C_j(1+\mu^2 R_3),\qquad
 R'_4\le C_j(1+\mu^2 R_3+\mu^4 R_3^2+\mu^4 R_4).
\]
The only inverse in the quartic exchange is the one
estimated in §2. Indeed if $f$ is the fine/frame
gradient of the cubic on the stationary tangent,
gauge invariance makes $f$ annihilate gauge directions.
In the completed inverse applied to $f$, the gauge
condition vanishes by testing the equation against those
directions and using invertibility of the site ghost.
Thus $-\tfrac12 f^t Q_0^{-1} f$ is precisely the
exchange on the original slice. The force bound
$C_j(1+\mu^2R_3)$ in the cited §3 uses both counting
norms of the centered frame, already checked. Use
a common output width below the finitely many resulting
widths at each index, choose radii above twice the
constant terms including initialization, and choose
the ratios to make the remaining terms fit. Dependence
of an incoming transport on coarse waves uses only
$C_j/L$ of the incoming exponential rate. These choices
therefore do not force shrinking the strip on infinitely
many steps of a single index. They resolve the provisional
bounds in §1. In particular the use of stationary
existence in the recurrence is an induction on finite
depth, not an assumption about its eventual limit.

## 4. The determinant, the scalar loop array and the endpoint

Use [the finite mesh calculation §§1–6](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Theorem9-1-actual-gauge-loop-finite-mesh-normalization-dec30.md).
The Haar quotient in §1 above gives its determinant
identity for the uncut action. In its notation the
full completed Hessian $Q$ includes the second bond
variation paired with the bond gradient. Dropping that
term gives $\bar Q$ only for comparison. Its contribution
to the transverse kinetic jet vanishes by the two powers
of $K'$ and the zero of the one-bond trace response
(§5 there). It stays in the remainder. The gauge
determinant and site determinant use the same auxiliary
parameter $\mu=1/L$ in the comparison with the fine
reference. The gap and all zeroth, first and second
weighted vertices of that comparison are supplied by
§2 above. For a check on the dimension of the trace,
the common regulator gives singular values bounded
by $C(1+k)^{-1/4}$ for a half-weight in a cell,
by counting aliases with $|l|\le u$ using $C(1+u)^4$.
For $m>4$ such factors with bounded operators between
them, Schatten Hölder at exponent $m$ gives a uniform
trace norm. This applies through the two strikes since
the inverse derivative inserts a vertex between two
inverse factors. The coarse bond blocks have bounded
rank. Thus the comparison in §3 there uses a uniform
trace estimate even though the separate traces have
$L^4$ entries. The periodic sum is taken on full
cell traces, one per coarse momentum. The contour
displacement in §4 there costs $C_L e^{-c_L n}$ at
side $n$ in coarse sites. Symmetry and the two-slot
lift above give the required fourth-order zero of the
residual precision and second-order zero of its curvature
array. The inherited curvature array uses the divided
difference estimate of Schedule comparison §3 with
two differences. Its $L^{-2}$ gain survives the
$L^4$ count of fine preimages.

For the kinetic reading use the repository's
[annulus proof](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Theorem9-1-actual-gauge-annulus-kinetic-coefficient-dec30.md).
The uniformly bounded classical rows just obtained are
precisely its input for the low-momentum derivatives.
They include the order-three correction and the order-four
exchange. With the normalization of Frames,
$-\operatorname{tr}_{\rm ad}(\operatorname{ad}i\sigma_3)^2=8$.
The result for one step is
\[
 |u_g+11\log L/(3\pi^2)|\le C_j,\qquad
 R'_2\le C_j L^4+C_j L^{-2} R_2 ,
\]
where the second inequality is for the path norm of
the unscaled gauge loop kernel. Use the successive
plateau rule in [Stationary history §2](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
to propagate this inhomogeneous estimate. In particular
a change to a larger finer ratio can change the bound
on entry into the coarser plateau. One must allow the
neighboring ratio in that bound. The gauge loop array
is zero at initialization.

For arbitrary long intervals use the
[cut determinant comparison §§1–7](../mass_gap_u03_actual_stationary_fit_scalar_source_20261230/notes/U13-original-Stationary6-actual-gauge-common-cut-determinant-endpoint-telescope-dec30.md).
Its stationary equality is the full Hessian identity
through second background order, hence needs the
quartic exchange just checked. The two gauge cuts are
characters of the same coarse translation and the
external waves preserve this translation. The reference
field change is $-\kappa^{-1} K' B$. The mixed Ward
identity at a longitudinal wave and continuity at
fixed positive cut annihilate the constant polarization
in a joint slot, so even its cross term has zero kinetic
jet. By Schedule comparison §3 every nonprincipal
stationary amplitude vanishes to at least order $j$,
and the principal amplitude at zero is $1/L$. Thus
the two factors of amplitude, the two momentum
derivatives and the cell count give $L^{-2}L^{-2}L^4=1$.
The endpoint difference for the defect
$u_g+11\log L/(3\pi^2)$ is taken with fine cut $d$
and coarse cut $Ld$. Subsequent cuts use the actual
partial products. The intermediate terms cancel
before the limit in $d$ for any finite interval.
Only the two endpoint constants survive. This supplies
the gauge part of [Running §1](../overlap_adjoint_20261205/overlap_occupied_running_dec24.md)
without accumulation of the per-step constant. It
requires neither a new bare mass nor a new definition
of the physical gauge target.

The resulting stationary data are obtained before
inserting any wave, measured field or exterior
coefficient. For the physical conditional Gaussian
one must still compare the uncut quantities with the
actual windowed calculation, including the first two
cumulants at the literal tree prior. A determinant
of the completed stationary equation cannot replace
that calculation in a nonempty sector.
