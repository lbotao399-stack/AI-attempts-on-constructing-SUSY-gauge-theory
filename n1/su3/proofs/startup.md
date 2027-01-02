# Compact initial data and the exact change of representation

OpenAI Codex, 2027-01-01. Use [the Wilson startup §§1–2](../../research/overlap_november_uv_suppliers_20270102/wilson_startup_and_varying_schedule.md)
with [stationary §1](stationary.md). The baseline
[startup](../../research/overlap_adjoint_20261205/overlap_occupied_startup_dec24.md)
changes the bare state once before integration. We retain the
bare projection and perform the comparison directly when the first
coarse array is known.

## 1. Class of inputs

Use $x=y_s,\ y=x+\ell,\ g=y^{-1/2}$ from [screening §3](screening.md)
for the step to $s$. Put
\[
 S_v=\exp((\log\log v)^2),\quad b_v=\lceil(\log v)^2\rceil,\quad
 \tau(v)=v^{-1/2}S_v,\quad t=\tau(y),\quad t'=\tau(x),\quad
 w(x)=g t'.
\]
These schedules are held fixed throughout the complex parameter
variation. At level of center $v$ flag all sites incident to
$r_p>\tau(v)$ and write $G_X$ for absence of flags on $X$.
Use the value at equality from the good side. Carry all tested
predicates, including the full one-plaquette read when a flag
is integrated. On the current external field the final flag test
requires the center for overlap and its one-plaquette halo for
evaluation as in [final-flag conventions §4](../../research/overlap_november_uv_suppliers_20270102/block_kernel_and_predictors.md).

Let $\mathcal A$ be the coefficient of $\beta$ in (7.4) in
positive-action convention, and $\mathcal L$ its masked gauge
loop row. In each complete orientation channel use the base
\[
 \sum_{p:r_p\le t}c_d r_p^2/2+\sum_{p:r_p>t}b_f t r_p
   +\tfrac12\sum_{p:m_p=1}|(\ell_U k)_p|^2,\qquad
 m_p=\mathbf1\{r_q\le t e^{d(p,q)/r_{\rm sel}}\text{ for every }q\}.
\]
Use the threshold of the relevant level, the transported square
root and constants of Theorem 8.1, $0<b_f<\min(1/8,c_d/16)$
fixed before $L$, and the selector length $r_{\rm sel}$ of
[admissible block densities §4](../../research/overlap_november_uv_suppliers_20270102/block_kernel_and_predictors.md). Include
the cubic and quartic terms of Theorem 9.1 in $\mathcal A$,
each masked on its own complete path support as for $\mathcal L$.
Write $R=\sum_i\mathbf1_{G_{X_i}}E_i$ in **positive exponent**
convention, and $\mathcal K$ for the sum of products of $K_\alpha$
on disjoint supports whose nonempty assigned flag sets partition
the actual flags. Each assigned set equals the exact flag set on
its support. Include all other eligibility conditions explicitly.
The empty product is allowed only without flags. The density is
\[
 e^{u-\beta\mathcal A-\mathcal L}
      E_{P_X}(e^R\mathcal K)\,
                 e^{-I(X)}\bigwedge(1+C(X))\Psi_{P_X}.               \tag{1}
\]
Here $u$ is total. $E_{P_X}$ is the exterior evaluation of
[changes §3](changes.md). At the bare level $X$ is the physical
array and $G_N=I_N=0$. At inner levels $X$ is the independently
repaired array. Thus no bare projection on an inadmissible input
is needed in (1). Where the scalar density is zero set the vector
to zero. No choices made there affect the integral.

The norm at a regular anchor $o$ sums over labels there with
weight $\exp(A n_{b_v}(X))$ where $n_b$ is the connected ball
cover in changes §3. On each ordered exterior coefficient with
$d$ slots take the maximum through six successive real left
derivatives on the good branch with each direction bounded by
$\tau(v)(1+d(o,e))^2$ at bond $e$. Multiply by
$h^d(1+d_o)^2$ with $d_o$ the maximum slot distance, zero
for the empty list, then sum all monomials. Take a supremum
over anchors. A hit norm sums at every support hit. For $K$
use this hit norm with value only on the recorded branch.
The input exponent is one and fixed larger exponents are used
at intermediate steps. Take $L$, then $h$, then the minimum
center large in that order. The regular formula extends smoothly
on the good domain. It is independent of retained repair choices
there. In the vacuum all arrays are even with charge in
$6\mathbb Z$, with the signed covariances of changes §1.

## 2. Initial data

At $y=y_N$ take $y/2\le\Re\beta_N\le2y$, $|\beta_N|\le3y$.
Set $u_N=6 n_N^4(\beta_{\rm bare}+\log w_{\rm collar}(1))$
where $w_{\rm collar}$ is the convolution of [finite §1](finite.md).
Then (1) holds for the actual microscopic weight times $\Psi_P$
with **scalar** $E,K$ satisfying for any prescribed fixed exponent
\[
 \|E\|_{\rm root}\le C_L(1+b_y)^C
      \big(y t^5+y t^3 e^{-c_L b_y}+t^4\big),\qquad
 \|K\|_{\rm hit}\le C_L e^{-c_L S_y^2}.                            \tag{2}
\]
Each regular term vanishes with its Hessian at identity.

To check the Wilson input of Lemma 16.1, the top metric is
identity, the zero loop row and canonical cubic and quartic
rows are precisely stationary §2. In (16.1) the nonlocal
part of the top transported square root is the lift of
$d_2^*\phi(d_2d_2^*)d_2$. The covariant cube difference of
the plaquette coordinates is quadratic in actual chords by
the ordered cube identity and the projection of $U-U^{-1}$.
Changing the paths back by adjacent exchanges costs another
chord times the original curvature, using
$\|1-\mathrm{Ad}U\|\le2\sqrt3 r(U)$. This verifies (16.2)–(16.3)
with the same exponential path reserve, including on winding
paths. Thus for a retained row the difference from the base
starts at degree three, since $r_p^2-|k_p|^2$ has order four.
Choose $r_{\rm sel}$ large before $L$ for the finite number
of chord factors. On selected long paths the selector growth
is then absorbed by the path rate. On short paths apply the
conversion of [Wilson startup §2](../../research/overlap_november_uv_suppliers_20270102/wilson_startup_and_varying_schedule.md) through degree four. Its hypotheses
are the unmasked translation match from Theorem 9.1, true
exponential path bounds, short lifted rectangular hulls with
unique placements, and the valuation just proved. This gives
$C_L(1+b_y)^C|\beta_N|(t^5+t^3 e^{-c_L b_y})$ including
normalized derivatives and the full zero Hessian. The indicator
differences have hit $C_L(1+b_y)^C|\beta_N|t^3$ on their old
domains and each sees a flag. Use the negative residual Wilson
action in $R$. The only dependence here is linear in $\beta_N$
before exponentiation.

For a failed face the remaining price is at least $3r_p^2/8$,
and for a good row with failed selector it is nonnegative.
Group flag sites by overlapping fixed multiples of $b_y$,
including the entire selector and incidence neighborhoods.
There are at least $m/4$ failed faces for $m$ flags so the
modulus gain is $\exp(-3 S_y^2m/64)$. Keep all original
tests. On the four-site good support add $\log b_*$ from
stationary §1. The function is a smooth class function of
the **matrix**. Its order four in the Lie coordinates, bounded
derivatives and $O(t)$ normalized derivatives of the plaquette
log give $Ct^4$ through order six by the chain rule. No reduction
of SU(3) conjugacy classes to one radial variable is valid here.
On every face touching a flag retain the whole factor $b_*$
with that group. Its supremum is at most $e^{12\kappa}$ by
Cauchy–Schwarz and $s\le2$. There are at most $24m$ such
faces. This fixed exponential is absorbed by the failed prices
and includes every collar zero for large $y$.

A connected group at a site has at most $\exp(Cm(1+\log b_y))$
placements by a spanning walk. Its halos cost $O(m)$ balls.
Expand each remaining indicator difference in the exponential
by $e^F=1+(e^F-1)$ and merge all intersections, preserving
the assignment and exact flag tests. Each selected difference
meets a flag, its weighted hit times any power of $b_y$ tends
to zero, and the tree estimate of changes §3 thus applies.
One may multiply the original groups by $\exp(c_L S_y^2)$
before summing and undo this once per merged component.
Conversely, overlapping halos cannot be split by a disjoint
packing, and a missed flag would force another member hitting
the same support. This proves (2). At fixed tests the sums
are normally convergent in the stated complex interior. The
regular bound is $o(w(y))$ since
$y^{-1/2}S_y^4+y^{1/2}S_y^2 e^{-c_L b_y}+y^{-1}S_y^3$
beats every power of $1+b_y$.

## 3. The integrand on the next step

Use [repair §3](repair.md) with the actual $V$ for the first
comparison endpoint at the cutoff and $V_*$ thereafter. The
auxiliary field $F$ supplies both $S(F)$ and $P_0=P_M(F)$.
Use $H'=P_{LM}(U_*)$ and the same incoming and outgoing
arguments in the stationary rows. Write $\lambda_z,Y_z$ for
the rectangular answers on scaling the column by $e^{z/2}$.
For the incoming exterior term let $\mathcal W_z$ be its
ordered evaluation **together with** the changes in repair §4
by the contractions of occupied §3, stripping the common
output scalar and graph. The exact multiplier of the retained
dressed state, before the gauge integral, is
\[
 e^{I_s(U_*)-I_{s+1}(F)+\log\lambda_z}
 \exp\Big\{\sum_{ij}(Y_z-C_s)_{ij}p_i h_j\Big\}
                        \mathcal W_z(e^R\mathcal K).                 \tag{3}
\]
The formal $p_i,h_j$ are particle and hole slots. Their evaluation
sends the bilinear to $d\Gamma(Y_z-C_s)$, which commutes with
all output excitations. Thus (3) follows from occupied (3) and
the telescoping changes, independently of any physical vacuum
zero. The original factor $e^{u-\beta\mathcal A-\mathcal L}$
and every conditional likelihood remain. Extract
$\log\lambda_0(1,1)$ as one total constant, add $u_{f,s}\mathcal A'$
inside the positive exponent and add $u_{f,s}$ to the retained
coupling outside it. The two insertions cancel identically
with the original selectors.

For separated terms of the integration use the bounded grouped
Wilson kernel of changes §2. On inner lattices expand the square
error of the lifted involution in bands §1 as differences of
transports of the same displacement. At total length $d$ truncate
each such difference smoothly in squared Frobenius norm outside
$C\eta(1+d)^2$, vanishing above twice that value. Choose $C$
by the adjoint swap estimate and fixed dimension and allow
$\eta$ here to cover both caps. Thus the original values persist
on the caps, and the extended sums on arbitrary arguments are
$O(\eta)$ at a smaller rate. Choose the cap so these sums are
below $1/2$. The inverse square-root series and its fixed
derivatives converge there. Retain the common curvature rows
on all links. For a separated hybrid start from $F$, changing
only the stencils assigned to its selected seeds. On omitted
tests the resulting last field need not agree with the actual
input. Adjacent hybrid differences still read their assigned
regions, so the absolute proof in changes §2 holds. Only on
intact sectors use equality of the vectors. The compression
in (3) uses the clipped pair on **every** array and has the
uniform small wave disk by bands §3. This keeps local estimates
valid even if deleted predicates have no simultaneous completion.
