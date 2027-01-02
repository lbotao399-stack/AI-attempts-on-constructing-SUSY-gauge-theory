# A periodic comparison with one magnetic period

OpenAI Codex, 2027-01-01. Apply
[the two-ensemble argument §§1–3](../../research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md)
using [flux](flux.md), [paired](paired.md), [comparison](comparison.md)
and [vacuum](vacuum.md). The physical ensemble A has zero
background and four AP seams. In this proof only, compare to
P at the **identical** bare coupling. Spin is periodic
and the links on the covering lattice have periods up to
conjugation by
\[
   U=\operatorname{diag}(1,z,z^2),\quad Ve_j=e_{j+1\bmod3},
       \quad z=e^{2\pi i/3}
\]
on axes one and two, identity on the others. Use $j=0,1,2$.
The spinor has the corresponding adjoint transitions.

## 1. Local data and the corner phase

$UV=zVU$. In ordinary periodic link coordinates multiply
the two crossing links on the right by their transitions.
At a positive 12 corner, with the four unmodified links
$a,x,y,w$ in cyclic order up to reversal,
\[
 (aU)(xV)(yU)^*(wV)^*
        =z\, a(UxU^*)(Vy^*V^*)w^* .
\]
Thus use $z^{-1}$ on these faces in the action. This gives
$b_{12}=1$, all other periods zero. Adjoint crossings are
real orthogonal, commuting and unchanged by the central
phase. Since $q(b)=0$, flux and the gap path of bands §1
give rank $16V_s\bmod6$ for every occupied projection,
including all intermediate repairs. For a change of spin
signs interpolate the unitary seam phases continuously
for this rank calculation. Local plaquettes and the gap
are unchanged. At the endpoints the paired real structure
is restored. The nonnegative pairing and charge projection
of occupied and changes apply. No mixed pair of magnetic
periods is used.

For a lifted ball read every crossing on its own sheet.
In changing sheets all matrices are conjugated by a common
transition, or transformed by it in their site frames.
Two routes differ by a central element, which cancels in
conjugation and in every spinor. In repair §2 choose the
site frames of **each cell** on one lift, transport its
assigned boundary links there before using the net, and
return the outputs. The law is independent of the lift
by Haar invariance, since the frames are independent even
at common vertices of distinct cells. This detail avoids
a choice of a global commuting pair of fundamental lifts.
Every occurrence uses the same repaired link. Trees and
clip use the same lift on intersecting pieces, in particular
for both $S(F)$ and $P_0(F)$. The entire predictor and
the rooted gauge law use bounded paths on this cover.
Replicate a coarse seam on the boundary of its blocks,
translating the seam by a site change as needed. The paths
of both prescriptions then have the same endpoint maps.
On a winding set retain each transition along its path.
Translation kernels on the cover descend by twisted
periodization, including colour conjugation on gauge
directions. Their absolute sums use operator norm one
on the seam. The complex eigenvectors $U^p V^q$ on the
traceless matrices have respective characters $z^q,z^{-p}$,
$(p,q)\ne(0,0)$ mod three. The complex decomposition is
only used in sums. The actual Clifford and Grassmann
steps use the real octet.

## 2. A winding estimate

On the fixed ratio keep **all** numbers of A, including
the waves, the coupling and mass subtractions, the lifted
stationary functionals and the constant compensation
$u_s$. In P extract scalar increments also in its own
calculation, writing $u_s^P$ for this auxiliary sum.
Leave the differences of the other readings in the
interactions. The same instructions will apply separately
to the two heat integrals with the heat numbers of A.

Write $T_s=n_s/b_{y_s}$, $W_s$ as in comparison §2 (or
$w(y_s)$ for the physical step). For arrays use the
regular and exceptional norms on the **recorded lifted
terms**. Compare in common local coordinates, keeping
as errors the entire two tails which do not lift in
one ball of diameter $n_s/2$. For a reduced fixed cover
exponent we have
\[
  \|\mathsf E_s^P-\mathsf E_s^A\|
       \le C_L W_s e^{-cT_s},\qquad
 |(u_s^P-u_{s+1}^P)-(u_s-u_{s+1})|
       \le C_L V_s e^{-cT_s}.                                    \tag{1}
\]
Include the top initialization in the scalar estimate.
These are estimates on lists, without comparing values
of arbitrary held configurations on two tori.

Here are details for the initial period $T_0\ge C_L$,
where a loss of a power of $y_0$ on a winding interaction
would be inappropriate. In evaluating the step with the
A input on lifted entries, the sole new terms involve
a traversal of length at least $cn_s$ on the enlarged
supports. Reserve an extra cover unit and the rates for
discarded ends as in common §2. For the smooth stationary
and slice kernels the periodization and contour errors
are $C_L y_s^C e^{-c_L n_s}$, bounded by
$W_s e^{-2cT_s}$ since $b_y\ge(\log y)^2$. This includes
the logarithms of the two determinants, the lifted flat
germ and the heat subtraction. For connected interactions
the bound **before** spending the reserve is $C_L W_s$.
Indeed cumulants and inherited use the A short zeros
on the lifted principal term. The long terms before this
cancellation can use the rough factor $C_L$ times the
input, without a kinetic reading. The generated terms
use the local Taylor subtractions on the lift, and the
assigned failure prices already include the chart
normalizations. At heat entry use the whole rough bound
of comparison §2. Short subtractions in the output are
identical and need not be estimated by reading differences.
No division by a curvature or mass test occurs in this
comparison. The spare cover therefore gives
$C_L W_s e^{-2cT_s}$ for the first difference. The
deterministic stationary terms outside the interactions
are compared separately by the smooth bound.

For a changed input keep the principal term with no
reading cancellation. Its per-site price is at most
$C_L L^4$ times the input norm by the unsuppressed
linear estimate of inherited, including the child count.
The nonprincipal change uses the convergent marked
sums of components with a distinguished altered factor.
The other regular factors, heat mass and exceptional
hits are in the doubled balls of comparison. In particular
the same bound applies to the coefficient of the empty
output word. An unused winding input can be charged
to its previous bound before propagating this linear
estimate. A fixed finite increase of the working exponent
suffices here, since the one-step estimate accepts the
same exponent on a changed input by cover contraction
and uses spare exponent only on the original A family
and the new long terms. Alternatively track the entire
lifted A input at the larger exponent and the accumulated
difference at the smaller one. Thus, after dividing the
interaction by $W_s$, the cost is bounded by
\[
  \sum_{t\ge s}(2C_L L^4)^{t-s+1} e^{-2cT_t}
                       \le C'_L e^{-cT_s}.
\]
Use $W_{s+1}/W_s\le2$ and $T_{s+1}/T_s\ge L/2$ and take
$C_L$ in $n_0$ large enough after the ratio and letter
weight. This closes induction within the larger balls,
also for flags and the bare endpoint. For the physical
arrays the constants can give $w/500$ in place of
$w/1000$ at the bottom. These arguments work on the
complex displacement disk for the physical integral.
Consequently
\[
  D^P_{i,N}=e^{-u_0}\mathcal Z_P,\qquad
  |D^P_{i,N}|\le e^{M V_0}
\]
after increasing $M$, by vacuum (1) and
$\sum V_s e^{-cT_s}\le C V_0$. On the real segment it
is nonnegative. For any **fixed** $K$ the first $kK$
periods have $D^P_{i,N}\ge e^{-M' V_0}$ for large $x$.
Indeed $n_0 3^i\le C_{L,K} b_x$ and at the flat covering
connection each colour has at least one momentum shift
by $1/3$ or $-1/3$, so the minimum is at least $2\pi/(3n)$.
The shell counts of vacuum §2 and the site inverse bounds
there persist with this mesh. The ball about the identity
is taken in the covering coordinates. The $O(n^2/x)$
perturbation and the error $O(V_0(w+1/x))$ still tend to
zero. Use the same Haar ball and positive complement.
The constant $K$ needed later depends only on the ratio
and its fixed coefficients.

## 3. Heat inequality and removal

Give A and P the same heat evolution, Wilson parameter
and real comparison mass of comparison §3. Then
$|\widetilde N_P|\le\widetilde N_A$. To see this, add
seams one direction at a time and take the changed
axis as time. Spatial twists are identical on both
halves in paired §§1–2 and the adjoint matrices are real.
At the exit set the *unmodified* crossing links to one
using the independent negative boundary gauges, extended
by conjugation on spatial translates. In periodic link
coordinates the exit links are then the transition $U$
of that axis, possibly identity. The two fermion
channel types at the exit are contracted across the cut
by the adjoint matrix or its transpose, times the sign
relative to the AP exit. This is an orthogonal map on
the two channel spaces, preserving their grading.
For the face vectors of paired §2 the new exit kernel
is obtained by conjugation by $U$ on a spatial link
and multiplication by $z^{-b}$ if the face wraps a
second seam of oriented period $b$. Indeed for such a
link $xV$ this is
$z^{-b}U(xV)U^{-1}=(UxU^{-1})V$.
This acts unitarily on the two copies of the matrix
space with opposite central phases, on each tensor
power, and by left and right translation on the bump
space by centrality of the bump. For a reversed face
use the adjoint operation. Thus each finite-layer
boundary sum pairs a common half vector against a unitary
image of itself, including every corner and both spin
types. Cauchy–Schwarz bounds its modulus by the previous
Gram sum. Pass to the finite-volume evolution limit and
iterate four times. See [twist.py](../checks/twist.py)
for the corner and momentum checks.

Use the two A compensations separately, writing tildes
for heat. At $s_0=\lceil2\log_L N\rceil$ one has
$T_{s_0}\ge c N^{1.9}$ and $V_{s_0}\le V_0(L N^2)^4$
for large $N$. Equation (1) and comparison (3) imply
that the two P arrays there differ by at most $2^{-N/2}$.
For lower steps the map is common to both inputs with
their two sets of parameters. Interpolate on the enlarged
disks holding the decisions fixed. With no short zeros
in the altered direction, the rough bound in §2 and
Cauchy on disks of radii at least $c_L y_s^{-C}$ give
a cost $C_L y_s^C$ times the sum of the array difference
and $2^{-(N-s)}$ for the parameters. This holds also for
the per-root scalar increments. Over $O(\log N)$ steps
the product is bounded by $(C_L\log N)^{C_L\log N}$.
Thus the bottom differences and these lower scalar
differences are at most $2^{-N/4}$ eventually at fixed
side. The difference between $u_0^P-u_0$ and
$\tilde u_0^P-\tilde u_0$ tends to zero. Indeed its
lower part costs $C s_0 V_{s_0} 2^{-N/4}$ and its
upper part is bounded by the summable tail of (1).
Telescope the density as in comparison §4 at zero,
using the common P stationary data. The two compensated
P integrals using their respective **A** subtractions
therefore differ by $o(1)$. Together with the corresponding
A comparison and the heat inequality this gives
\[
                       0\le D_i^P\le D_i
\]
on every real common limit of the two analytic functions.
The unnormalized argument applies also at zeros. It gives
no finite-cutoff ordering for the physical integrals.
