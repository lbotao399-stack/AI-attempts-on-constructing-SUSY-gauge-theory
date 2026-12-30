# Local charts, actual insertions and held coordinates

Read [the domain and assumptions](README.md) first. W denotes positive_words,
A the pinned adjoint research folder, F the original external-source packet.
N denotes the fixed November analytic manuscript. We work
**conditionally on the unmarked step inputs** listed in README.
The comparison of unmarked flows is a separate question.

## 1. One physical argument for every read

Use W/transfer §1 with the double-wrap representative. If
$b=uv^T+vu^T$, take $\Omega_\mu=I^{u_\mu}J_c^{v_\mu}$,
$I=-i\sigma_1$, $J_c=-i\sigma_2$. On one period the periodic
fundamental variables are the cover variables right multiplied by
$\Omega_\mu$ on outgoing wraps. The group commutator on crossing two
wraps is $(-1)^{b_{\mu\nu}}$ and is canceled by the external face
correction. For a negatively oriented face use the inverse with its
actual path to the base point. The deck action on the gauge algebra is
$O_\mu=\operatorname{Ad}\Omega_\mu$, with the three real diagonal signs
given by $v_\mu,u_\mu,u_\mu+v_\mu$ as exponents. Each spinor action is
$-O_\mu$, with the minus on **every** axis. The Lie actions commute.
The projective center sign is needed in the fundamental lifts.

Use the four positively oriented leaves based at the site in each
plane, each contributing $(P-P^{-1})/8$ in the Lie convention of
A/overlap_edge_target_dec23 lines 94–98. Here $P$ is the corrected
fundamental face including any base transport. Correct the leaves
before summing. Retain all six columns at once for
$Y=F_{\rm clover}/g_{\rm bare}$ and its polar array. The list requires
at most $6\cdot4\cdot4$ directed bond reads before any auxiliary paths,
including the support of a column which happens to vanish. Changing a
sheet or a local gauge frame acts at the root by one $O\in SO(3)$.
Functional calculus gives
$$
        ((OY)(OY)^T)^{-1/2}OY=O(YY^T)^{-1/2}Y
$$
at full row rank. The zero continuation transforms the same way.
Their column norms are at most $C\sqrt{\beta_{\rm bare}}$ and one,
respectively. Both are equivariant Borel functions, including at
rank loss. The spin test carries the AP sign across a cut. Real
adjoint rotations and real seam signs respect the conjugate partner
formed with $J_{\rm spin}$. Use the **sum** over color in a site
bilinear, since a single prescribed color need not be a singlet.

An odd occurrence is a summand at $v$ of $fX$ or $\bar f J_{\rm spin}X$,
where the factor $a^2$ is outside the bounded stencil. An even occurrence is
the signed local opposite pair sum of W/moments (W1). Keep its prescribed
two letters together. Split the odd summation labels by original site
before estimating, with the original tag and site both recorded. One may
use independent odd variables for this finer list, then identify all
copies with the original variable at the end. Reordering is signed,
a collision of equal original odd labels vanishes, and the absolute
coefficient sum cannot increase with equal radii. Thus the first
selected (tag, site) in fixed lexicographic order has a well-defined
root, also when later
contractions delete every letter. This overcount requires no
translation of an anchored coefficient to a different tag position.
Profile restrictions at every merge are contractions. We use only
the bounded tests, so the argument also works with the Lipschitz
restrictions of A/division_tests §1, with all four signs.

Take the tree slice of N §7.1 as in A/occupied_integrand 204–252.
A root-fixing gauge $h$ acts also on the auxiliary Haar frames by
$g\mapsto gh^{-1}$ in that conditional integral. It sets the gauge
slice tree links to one. The separate auxiliary forest in
A/occupied_repair §2 is retained with its tests. Its compatible
column is the same one used in the unmarked step. Do not replace a
microscopic clover argument by a repaired link. In the slice the
rotations in a stencil cancel against the centered letter. The field
read by the stencil is the actual fine field on the chosen slice.
Pull back original spectators with any cochain change.

On a support with no single global lift, a link, a physical Gaussian
coordinate and a site instruction are each sampled only once.
Repeated occurrences in other charts use the recorded transitions
of that variable. Eligibility tests use *whole site tensors* before
coordinates are resolved. Include every path of the stencil,
tree and branch decisions, assigned and negative tests, fine arguments,
protector supports, tag windows and their dependence buffers,
priorities, and projected parents in the record. Following N (11.7),(11.9), the final
fixed-output predicate testing the bad plaquette set in a support
records its answers but its exterior one-plaquette halo is not
recursively charged to current overlap. Include that halo when
the predicate becomes an incoming read. Join a kernel path
to the sender, including the physical target. Include all calls of a
comparison read even when it made no change. A changed decision meets
the deciding support by this construction. Thus disjoint enlarged
components still have independent restrictions of the auxiliary law,
disjoint Haar calls and zero Gaussian cross blocks as in
A/occupied_integrand 240–276. No independent integration is performed
on two overlapping marks.

## 2. Why enlarging a held list is legitimate

Here are the details needed beyond an estimate on an integrated
unmarked scalar. Work on a fixed branch of the unmarked Gaussian
construction in N §§10.3–10.4, with its actual selected Gram rows,
windows and inactive identity completion. Write $y=x_{s+1}$,
$g_y=y^{-1/2}$, $t_y=g_y S_y$, $b=b(x_s)$ as in README.
Use $g_y$ only as the comparison scale in this step.

For clarity, the ellipticity argument of N Lemma 10.5, pp. 122–123,
is local. On each active-link patch the estimate from (8.37) controls
the square of the tested link by the sum of squares of the canonical
curl and block rows on the patch, with the fixed tree enlargement.
For fixed $L$ these patches lift by the side requirement. Constant
cell rotations and the twisted transition are orthogonal on Lie
inputs and outputs. In the patch axial gauge the selected curved rows
are within $C_L t_y$ of the flat rows there. Every row acting on an
active coordinate is included. Sum over patches with bounded overlap,
using the common positive channel. The error is at most
$C_L t_y^2\|a_{\rm act}\|^2$ and is absorbed after delay. This gives a
positive lower bound for the full selected precision $A_\Sigma$.
Extending vectors by zero gives the same bound on every principal
compression **retaining crossing Gram rows**. The upper and derivative
bounds in (10.17) use absolute sums of isometric real transports with
fixed-order insertions. Grouping deck images can only decrease those
sums. Direction weights use physical distance, bounded by any lifted
path length. This argument uses the local affine and channel estimates
in the unmarked inputs. The inverse can depend on the holonomies.

In particular conjugating any compressed precision by
$\exp(\epsilon\,\mathrm{dist}(\cdot,i))$ changes it by at most
$C_L\epsilon$ in operator norm by the exponential row and column
bounds. Choose $\epsilon$ smaller than the gap divided by $2C_L$.
Its inverse entries then decay exponentially. In N (10.18) each
column retains the window of radius $b/20$ in coarse units with all
colors. The inverse residual vanishes inside the window and outside
has exponentially small row and column sums by the preceding decay
and the $b/25$ distance test. Differentiating the inverse inserts
$\partial A_\Sigma$ between resolvents, with ordered partitions
at higher orders. At most six insertions and the polynomial direction
weights fit after decreasing the decay rate. This gives N (10.20)–(10.22)
on the same physical metric. In the mean formula include also the
frozen affine source estimate of N (10.16). At order $j$ its bound
$C_L t_y^{1-j}(t')^j$ is $O_L(t_y)$ for the next scale size $t'$
with the frozen Haar arguments fixed. In particular the symmetrized window
covariance $C$ of (10.19) differs from $A_\Sigma^{-1}$ by
$O_L(e^{-c_L b})$ in norm. It is finite range by its definition and
$c_L 1\le C\le C_L 1$, as in Lemma 10.6.

For an enlarged component take the union $I$ of **distinct** Gaussian
arguments of all its factors. Its coordinate injection $E_I$ is
isometric. Thus $C_I=E_I^* C E_I$ has these same two bounds, and
so does its inverse up to changing the constants. Differentiate
$C_I^{-1}C_I=1$ at fixed tests. This uses the inverse of the marginal,
never a submatrix of a precomputed inverse. Reversals and chart
changes give the orthogonal coordinate transformations of N (12.6),
with derivative costs for the moving chart retained as there.
A repeated bond read on another sheet must not be appended as a
second random coordinate. For example $(Z,O_\mu Z)$ has the exact
linear relation $Z_2-O_\mu Z_1=0$ and its enlarged covariance
has no inverse. The distinct-coordinate rule avoids that error
even on a winding component.

## 3. The first integration, without derivatives of the polar map

Use A/overlap_spectrum_local_dec25 72–178 and
A/occupied_components §§2–4 with the following enlarged argument set.
On the intact broad charts put the hard protector of N §11.1 on
every possible regular non-tree stencil argument. It equals one
there. Retain the protector with that occurrence under subset
expansion. Include the argument in the Gaussian component before
using factorization. Frozen links keep their actual Haar coordinates conditional
on the assignment. Seed status alone does not freeze a variable.
A raw insertion itself need not force a seed.

On a regular component add the regular non-tree reads of each selected
stencil (also in seed products and on currently vanishing branches)
to the held subset $J'\subset I$ of N (12.6), with a wider
profile equal to one on a neighborhood of their protector supports.
Use one copy of that change of variables. With $\bar V_e$ the copied
coarse link, $\bar a_e$ the branch mean and $j$ the Haar chart density,
$$
 a_e=\log(U_e\bar V_e^{-1}),\qquad
 Z_e=(a_e-\bar a_e)/g_y,\qquad
 p(Z)\, g_y^{-\dim J'}\prod_{e\in J'} j(a_e)^{-1}.
$$
The dimension counts real Lie coordinates. The last expression is
the new density with Haar in the held variables. Use the full joint
marginal density $p$ on $I$. All hard Borel values are now fixed in
the coarse derivative. Shared smooth factors at that argument use the
same variables. At the evaluation point transform back **including**
the Jacobian. The derivatives leave density scores and derivatives of
smooth factors, with no surviving inverse-volume factor per held bond.

For component size $m$ as on p. 154 of N, including all added supports,
$|I|\le C_L(1+b)^4 m$. By §2 a positive normalized derivative of
the covariance or mean has a factor $t_y$ times a fixed polynomial
in $1+b+m$. Held velocities cost this divided by $g_y$. Through
six derivatives each log-density derivative has at most two powers
of $\|Z\|$, with traces bounded by dimension times the corresponding
operator bounds. The score (differentiated density over density) is
therefore bounded by
$$
 C_L(1+b+S_y+m)^C(1+\|Z\|)^{12}.                                     \tag{B1}
$$
This is the fixed-order argument in N (12.7). The compact charts and
the small relative quadratic bound (10.25) leave Gaussian domination
on a neighborhood at each fixed period. In the uniform estimate use
the joint Gaussian moments, the ratio and tail reservations in
A/occupied_components 446–500 and a fixed fraction of the cover
reserve. The fourth, fourth and second Hölder exponents there apply
to the ratio product, the event and the score with its polynomial
factors. A repeated tail coordinate still contributes one event.
For a complex bare coupling in the H0 band the absolute marginal
loss is at most $\exp[9\dim(I)/(1+\log y)^{60}]$, absorbed by the
same reserve. Only the real trajectory is needed for our bounds.
An assigned exceptional output uses its value test directly.

The number of possible origins of one fixed stencil reading a given
bond is bounded. For raw failures meeting flags, first take nonzero
monomials in the raw list. There are at most twelve independent raw
coordinates per site. Every odd or pair insertion here uses at least
one. Hence the number of selected raw insertions near any one
flag is bounded by a fixed multiple of the number of possible sites,
even if the dictionary has arbitrarily many labels. This retains
the per-flag gain of A/division_insertions §2 and occupied_startup
before making independent overcounts. The additional fixed stencils
and their halo costs are polynomial per hit. The [step proof](step.md)
sums these estimates at arbitrary order.
