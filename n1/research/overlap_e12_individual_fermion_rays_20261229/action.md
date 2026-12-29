# Individual weak variations with fixed-anchor fermion rays

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6abc79158a784995d0b6afee2e4951145145b5cd).

## 1. Enlarged measurement list

Use [Cuts §1](cuts.md) including the cited analytic assumptions.
In the statement of
[Local tangents §§1–2](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md)
allow also the elementary fixed-anchor fermion rays of
[Table §1](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
and [Basic §§1–5](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
Include both signs and any fixed number of ordinary and
equation rays. Anchors and profiles, including their lifts
and coincidences, obey those original prescriptions. Take
the full joint observation of
[Frames](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md),
including the full retained exterior output and history at
and below $t$, the measured graph $W$ or $W_0$ and the
allowed gauge averages. Keep all the other elementary
families there, including the tree square budgets down to
side one with the actual births, the four- and six-run
extras above the prescribed lower width, the six-run
clovers and all sixteen local columns. Degree and retained
level are fixed in the cutoff bounds.

In components, for the adjoint transporter $R_{Y,v}$
from $v$ to anchor $Y$, the added arguments are
$$
       a^{5/2}\sum_v f_j(av)R_{Y,v}\lambda(v),\qquad
       a^{3/2}\sum_v f_i(av)R_{Y,v}(D\lambda)(v).
$$
Here $D$ is the massless half-overlap. Include the
original deterministic spin transitions in $f_i,f_j$.
The second entry joins the **one** stack in the corrected
equation square of [Shift (1)](../overlap_adjoint_20261205/overlap_marked_shift_dec29.md).
Mark before translating that stack and the independent
birth variables. Use both velocities in Shift §2, in
particular the two link endpoints with the original
one-bond transport and derivative of an inverse. The
coefficients of the clover shift and each link velocity
are respectively $2Z_N/(h_Nt_N)$ and
$Z_Ng^2/(2h_Nt_N)$ in the notation of Shift.

Perform precisely Shift (3)–(6), with its incident difference
for a shared square, and the local-only subtraction in
Local tangents (2). These are operations on the actual
complementary products. In particular the gauge subtraction
at a marked ordinary transport includes the velocity hit
on any of its bonds. A varied equation retains the
left derivative $-I[v(\lambda)\dot r^\ell\partial_\ell W]$
in the notation of Shift (6), where $W$ in that formula
is the translated polynomial. The gluino variation of
the equation is removed as specified there. A local
ordinary vacuum number is subtracted with its finite
deletion and original ordered sign. There is no additional
vacuum counterterm on a ray.

## 2. Formula and nonlocal part of the proof

Use $\nu,\mu_N,\mathfrak m_N,\mathfrak p_{ij,N}$ of
Frames §1 and the enlarged rule of Local tangents §2.
The change to the pairings is exactly the following.

* A ray equation can pair passively with an ordinary
  ray at the **same** anchor. Use the original mixed
  matrix $M$ of Table §1 with the identity color
  connector. The field entry in equation-first order is
  the negative of the ordered source entry. Include the
  original spin transitions, even when the transports
  coincide.
* All other passive entries involving a ray are zero.
  In particular it has no birth column. A ray contributes
  no active clover-to-ordinary entry. In disjoint active
  pairs involving the other arguments, keep the preceding
  ray rule on their complementary list.

Keep the original permutation signs, including the sign
taking the active ordinary to the front. With $G$ the
gauge integral and $\kappa$ the clover variance in
[Compensation §2](../overlap_adjoint_20261205/overlap_equation_compensation_dec29.md)
and $d_N=g\sqrt a Z_N/(h_Nt_N)$, the three bounds in
full coefficient variation are
$$
\begin{aligned}
 \|\mu_N-\mathfrak m_N\otimes\nu\|_{\rm TV}
       &\le C_{t,d} y^{-1/60},\\
 \left\|\mathcal G_i^0-
       d_NG\sum_{j\ \mathrm{ordinary}}\mathfrak p_{ij,N}\otimes\nu
        \right\|_{\rm TV}&\le C_{t,d} y^{-1/60},\\
 \left\|\mathcal L_j^0+
       2d_N\kappa\sum_{i\ \mathrm{clovers}}\mathfrak p_{ij,N}\otimes\nu
        \right\|_{\rm TV}&\le C_{t,d} y^{-1/60}.                   \tag{1}
\end{aligned}
$$
Use a zero leading term for every position which cannot be
active. Each retained transporter tangent separately is
$O_{t,d}(y^{-2/5})$. The two individual retained operations
on a marked local column after the specified subtractions
still cost $O_{t,d}(a^{1/10})$. The ray statements hold
before summing marks and before any invariant projection
on the measured graph or retained vector.

First leave out the sixteen local columns. Expand the
finite exterior coefficient in its original order as in
[Tree §§1–3](../overlap_adjoint_20261205/overlap_tree_compensation_dec29.md).
Translation through the corrected equation square is
algebraic on every rank. For a surviving equation
derivative a direct hit on a transported ordinary gives
the derivative of the coefficient of that equation
transport, with the original sign. A derivative to output
has the assigned column gain. A ray ordinary shifted
by the gluino velocity remains a ray with a clover at
its terminal, counted among the $m$ of [Witness](witness.md).
None of these operations requires division by the
pointwise vacuum.

Apply Witness §§2–4 on every term with a free ray. Apply
Witness §5 for passive mismatches and ordinary fine half
pairs, then [Prefix](prefix.md) for a marked common
transport. The remaining ray occurrences all reduce by
orthogonality to passive scalar entries. They have bounded
absolute sums, for each fixed degree. Pull out these actual
entries, apply Frames (1) and its separate transporter
bound to the remaining **whole** nonray list, and include
the associated ordered sign. This is legitimate because
the same-anchor contraction of an unvaried pair is
literally independent of the gauge and history. Any
fixed deterministic coupled weight can stay in a bound
on the paired site sums where the original profile
hypotheses permit it. No such replacement was used for
an individual tangent on that pair.

In particular (1) retains exactly the original product
Haar law on the measured variables, with one common
argument for repeated links, and the same treatment of
gauge averages below the measured scale. There is no
separate Haar sample for a ray. The comparison is a
measure on the tested arguments, before a common bounded
Borel function of them.

## 3. Restoring the local rows

We spell out the changes to
[Local action §§1–5](../overlap_adjoint_20261205/overlap_local_action_dec29.md).
Use $M=a_0/a$ there. Arbitrarily small fixed losses
$C_\epsilon M^\epsilon$ are allowed at the intermediate
stages.

Multiply by the same $e^{-B}$ of actual unmarked local
vacuum pairs. Resolve the sign, actual contacts, one
mark, prescribed centered coordinates, assigned output
columns and complementary local sums as in Local action
§1. Every new ray is a transported path for this
bookkeeping. The derivative of the local rank convention
is exactly that of
[Local differential §1](../overlap_adjoint_20261205/overlap_local_differential_dec29.md).
There is at most one singular stencil. For signed errors
use its invariant truncation as in Cuts §5.
[Local singleton §§1–4](../overlap_adjoint_20261205/overlap_local_singleton_dec29.md)
allows the fixed number of extra monotone matrix entries
at the recorded sites, including the two pieces of any
cut path. Indeed the reduction of
[Transport §§2–4](../overlap_adjoint_20261205/overlap_breaking_rays_graph_dec28.md)
to polynomially many straight readings can be performed
independently of the unrecorded local sums. Prescribed
extra coordinates and assigned first windows are skipped
in its errors only.

The following price check ensures that no earlier small
gain is spent on an uncontrolled number of ray turns.

* First hold all transported pairs and any bounded-offset
  two-path contact with one local mark. Their fixed-width
  absolute masses apart from the displayed spacing powers
  are bounded by counting Cauchy–Schwarz, including for a
  ray of nominal side $n$. Use the root tests before the
  absolute estimates as in Local action §2. The differentiated
  local tensor with its velocity is covariant even when a
  fine contraction fixes the endpoint.
* Every remaining single ray terminal in Local action
  (1) has at least $a^{1/2}$, before a possible single
  variation price $a^{-1/2}$. A ray used directly against
  a local row has the stronger $a^2$ or $a^3$ price. Use
  the witness and cut tests with any prescribed extra
  items. For $q\ge2$ free ray terminals, the turn loss
  is at most $T^{b+c}$ with $T=a^{-1/4}$ and the counts
  of Witness §3. It is paid by those terminals, leaving
  at least $a^{1/4}$ even after a variation. For $q=1$
  the single-site bound of Witness §4 gives $a^{1/4}$
  in addition to the row price. Extra variable nonray
  stencils can occupy only polynomially many lines.
  For $q=0$ all witnesses to fixed rays have the
  monotone cell bound. In particular the path count
  with the unvaried terminal prices included has at
  worst a polynomial loss. One may keep the full
  worst-case $a^{-1/2}$ in the old local error estimates.
* For an unmarked list or a mark away from the local
  columns, a nonempty complementary local list retains
  its $a$ gain, apart from losses. A direct path-to-local
  hit retains its $a^2$ or better, if charged separately.
  To see the latter when that path is a ray, pay the
  turn cost with at most one half power of its $a^2$,
  leaving at least $a^{3/2}$. A velocity meeting a local
  ordinary by the original fine half form still has the
  additional $a^{5/2}$ at its determined site. Empty
  local remainders with no such contact are exactly the
  nonlocal calculation of §2.
* For the marked local ordinary and marked local equation
  use the explicit prices in Local action (2) and §5.
  With two transported partners at bounded offsets, hold
  this pair first as above. With a single transported
  partner at the local mark its worst price is
  $a^{3/2}h^{-2}$, including the marked coefficient.
  If a ray, reserve at most $a^{1/2}$ of this power in
  the preceding count. An unpaired charged ray elsewhere
  already carries its own $a^{1/2}$. The even and odd
  locally summed occurrences, the cases with a local
  ordinary half pair, and the cases with an additional
  output column then have the same positive margins of
  Local action §§4–5.
* In its last centered-velocity case the marked local
  equation and output column cost $a^{7/2}$ before
  summing the site $u$. For a far velocity the gain
  $a^{7/10}$ is available for every fixed assignment,
  giving $a^{1/5}$ after the site sum. Near another
  prescribed centered coordinate use the two orders
  of summation of Local action §5. If no arrow targets
  $u$ or its bounded offsets, sum the other terminals
  with their prices first, then the $O(M^2)$ possible
  $u$. Otherwise count one such arrow together with
  $u$, paying $P_y h^2\le C_d P_y M^2$ after its tail
  weight. If the tail is a ray, treat it as a fixed
  ray for the remaining paths. It cannot be on a
  cycle. The remaining unvaried prices still pay their
  own turn costs. The root test is independent of $u$
  as before. The near count therefore suffices too.

In these counts no new position depending on an unrecorded
local summation is needed. A free local singlet supplies
no witness. If a path is taken at bounded displacement
from a recorded occurrence, keep its actual transported
tensor and treat the adjacent stencil as its own for the
terminal test, exactly as in Local action §2. This includes
the two possible sites of the velocity.

The disposable terms thus keep at least a fifth power
before arbitrarily small losses. Restore the finite
exponential on the original list, with actual means.
Only in leading pairs replace the unmarked local means
as in Local tangents §2. They are bounded at fixed period.
These steps prove all of (1), including the unchanged
$a^{1/10}$ bound for the two marked local operations.

## 4. The positive derivative and the remaining boundary

Make the corrected equation insertion $\mathcal D_i(f)$
of Frames §4 on a marked clover, $f=\epsilon^TC$.
Its equation is on the enlarged common stack. Its mixed
entry against a ray is zero in the comparison, just as
the corresponding active clover incidence is zero.
The derivation sign and the reordering of the equation
still cancel. Consequently its leading term remains
$-\sum_j\mathfrak p_{ij,N}\otimes\nu$. Put
$$
 \mathcal G_i=\mathcal G_i^0+
     d_N(G-2\kappa/q_N)\mathcal D_i(f),\qquad
 \mathcal L_j=\mathcal L_j^0
$$
with the original nonzero fitted relative coefficient
$q_N$. On a set $L$ of marked positions, using the
incident difference on the shared square once, the
positive derivative multipliers $-q_N,-1$ give
$$
 2d_N\kappa\sum_{i,j}
   (\mathbf1_{j\in L}-\mathbf1_{i\in L})
             \mathfrak p_{ij,N}\otimes\nu
            +O_{\rm TV}(y^{-1/60}).                                \tag{2}
$$
The sum runs over clover and ordinary positions. The same
conclusion holds with the prescribed reflected phase
and spin matrices. The error estimate with the three
input errors separated is in [Signal.lean](Signal.lean).
All fitted multipliers here obey the original bounds of
Frames §4. The six-run plateau calibration is unchanged.

Use any fixed retained physical polynomial list $I$,
including its sublist changes and scalar correction,
in the order of Frames §4. The retained operator costs
are bounded at fixed $t,d$ by
[Products (12)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
Against the microscopic physical marginal at observed
level $s<t$ the full error is still
$$
          C_{t,d,I}y^{-1/60}
            + C_{s,d,I}(a_s/a_{t-1})^{-1/20}.
$$
The new same-anchor factors are bounded deterministic
quadratures with the original spin signs. This preserves
the uniform measured variation required by
[Sewing (2)](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
On the fixed graph take the fixed-list limits of Basic
in their stated order. The mixed entries stabilize on
local boxes and have bounded local integrals at every
sufficiently large period by
[Volume §§1–3](../overlap_adjoint_20261205/overlap_joint_schedule_volume_dec26.md).

These are separate operations on the specified elementary
arguments with joint observations as spectators. They
do not define a derivative on an arbitrary Borel observation.
The common action on conditional measurements and the
comparison of separately varied products through all
changes of physical representatives require further
proof. This result does not commute a new microscopic
physical mark with an elementary one. No E12.2 closure
or grade change is claimed.
