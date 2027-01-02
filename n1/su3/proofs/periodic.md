# Subtracting the periodic flux at one fixed side

OpenAI Codex, 2027-01-01. This supplies the local comparison
in [the energy argument §4](../../research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md).
Use the original A and the one-flux P of [magnetic](magnetic.md).
We take one actual incident current and its integrated normal
test. No short-distance sum of order $a_q^{-4}$ composite
approximations is needed here.

## 1. Fixed-side choices

At fixed $i$ choose any subsequence with analytic limits
$D_i,D_i^P$ and all fixed-level $\beta_s$ of the first fit.
Take an interior real displacement $\delta$ with $D_i>0$.
All further choices in this note are at that point only.
Take a common subsequence of fixed-ratio and varying-order
descriptions by common §§1–4. The latter construction uses
the bound of vacuum (5) with its constant for this side,
without any restriction on future volume choices. Work on
coordinate balls in the torus. For odd labels the profiles
in A are transported with the AP transition, those in P
periodically. All fields used in P are local colour singlets.

Here are the changes in the separated arguments at finite
side. The compactness of jetlimits §1 and whole at fixed
side only needs the compensation bound there. Use all
polynomial tests on the torus, tensor-expanded on charts,
and take the limiting planes without a second limit.
In short §§2–3 and fixed §2 the total norm $C P_q^C
M_{0,q}^{-29/10}$ at level zero bounds a nonempty
subtracted cluster directly, at cost $C_{i,\delta}$ by
the fixed-site estimate on the remaining vacuum. Beside
a fixed separated word $W$ the same bound holds in the
connected difference. A join at $s<q$ costs
$C_W P_q^C M_{s,q}^{-29/10}\exp(-c M_{0,s}^{19/20})$
above a fixed onset, and at $s\ge q$ the traversal
to $W$ alone suffices for all powers. Terms with only
extracted cluster numbers cancel. No chessboard bound
is needed. The flat comparison, free detecting systems
and null-plane lower bound in nulls §§1–3 only test finite
sets of separated charts, which fit at every sufficiently
small scale. Identification (1)–(4) uses the same two
bare stencils with this one fixed $d$ and the same
positive half tests. Hence it gives the isomorphism
on the low spaces at this side, including equality of
all **separated centered** products of the lower fields.
The connected quotient in onecontact is now defined with
torus spectators and the detecting matrices can still
be chosen finite by separation. In particular low,
tensor and shells through §1 hold there. No global
rotation of a torus is being asserted. All equations
for the tensor identification used only local annuli.

Translate a small annulus together with its enclosed
$J$ in A. By jetlimits §5 and conservation, the mean of
its $\bar Q$ action on $J_{\mu\alpha}(g)$ is a translation
invariant distribution of the inner argument, hence a
constant times $\int g$. For example fix the annulus on
an open inner ball and move compact tests inside that
ball, moving the plateau back by conservation. Overlap
these balls. By proper lattice symmetry the tensor is
$m_i t^\mu_{\alpha a}$. The reflected ordering has the
same number. Indeed take the translation-invariant
two-current extension, restrict to a relative chart and
write its kernel in $z=x-y$ as $G_{\nu\mu}$. Its two
divergences are supported at zero and have finite order.
In $G_{\nu\mu}(\partial_\nu h)$ the undifferentiated
coefficient is $m_i t^\mu h(0)$. In
$G_{\nu\mu}(\partial_\mu h)$ it is
$\tilde m_i t^\nu h(0)$, since reversing the odd order
and reversing the relative coordinate both contribute
a minus. Apply these formulas to $\partial_\mu k$ and
$\partial_\nu k$ respectively. Commutation of derivatives
and independence of the first Taylor entries give
$m_i=\tilde m_i$. This applies on four-space as well.
In units of low (3) write $e_i=-m_i$. If the current
is kept in another normalization, divide the negative
mean by its positive derivative coefficient.

## 2. Marks on P using the coefficients of A

At the original cutoff define
\[
       w_{P,N}(Y)=\mathcal Z_A^{-1}\int_P Y,\qquad
       r_N=w_{P,N}(1),\qquad
       \mathfrak D_N=w_{P,N}-r_N\omega_{A,N}.
\]
The integral includes the entire weight with the paired
orientation, also in a zero Pfaffian sector. Use the
same starting physical polynomial columns, equation rows
and all numerical subtractions as in A on a common lift.
We need finitely many of each at a time, with supports
in charts except for integrated neutral singleton tests.

We record why the fixed-side estimates of nulls and
onecontact transport to $w_{P,N}$. On the second schedule
write $T_s=n_s/b_s$, $m_s=M_{0,s}$. Choose the initial
level sufficiently late that $T_s\ge b_s$ throughout.
Use common (2) with **no** changes of the numbers and
with the winding prescription in magnetic §2. Without
the short cancellations on the input difference, the
rough step bound is $C'_j y_s^{C'_j}$ by orderstep §2
and the unrestricted child count. This also bounds
one fixed number of marks by differentiation of the
convergent lists, using their prescribed moment and
derivative norms, as in jetmaps §1. For clarity, one
principal linear insertion uses a full child sum and
finitely many marked Taylor arguments. Additional marks
use the reserved cover and the corresponding ordered
coefficients of the exponential. The costs of each
local conversion, the powers of $L_{s+1}$ and any
$1/w_s$ for a changed unmarked input fit this rough
bound by orderstep (1). There is no new fitted root.
The comparison is of forward images of fixed inputs.
Thus the scalar and array differences with no marks
are bounded per site by $C e^{-cT_s^{3/4}}$ by the
same backward induction as common (2). The corresponding
scalar **sum**, times $V_s$, is summable in $s$.
Use the actual compensation of A in integration. Taking
its terminal ket norm now costs a fixed $C_{i,\delta}$
also on P by common §4.

More precisely let $G_s(I)$ be any of the physical
marked arrays after all the A coefficients have been
inserted at the bare end, at an indicated subset $I$.
They have a bound $C m_s^C$ per root, by extension (2).
For one distinguished small difference as in nulls (4)
the bound has the additional factor
$K\omega_s=K M_{s,N}^{-1/20}$ on subsets containing
that difference, by nulls §2, including its local
subtractions. Then the changes in the nonscalar arrays
and newly extracted per-root scalars in P satisfy
\[
 C m_s^{C}e^{-c T_s^{3/4}}
       \begin{cases} K\omega_s &\text{on marked subsets},\\
                     1 &\text{otherwise}.
       \end{cases}                                                \tag{1}
\]
Indeed the unmarked estimate handles every change of
an unmarked factor. Induct on subset size, then down
the scales. A changed proper input supplies the exponential
at $s+1$, and its factor times those of unchanged
proper inputs costs at most a fixed power of $m_{s+1}$
outside it. Almost all of this exponential is spare
since $T_{s+1}\ge L_{s+1}T_s/2$. The full-size changed
input occurs only linearly and uses the rough bound
above. The factor $\omega_{s+1}/\omega_s=L_{s+1}^{1/20}$
also fits. A new winding term in a product of unaltered
inputs pays $e^{-c'_j T_s}$ in the spare cover, or the
smooth exponential of common §2. Here
$\log m_s=O(1+\log n_s)$ and $b_s=O((1+\log y_s)^2)$,
so the powers of $m_s$ are harmless. One may decrease
$c$ at each subset size, taking a fixed finite initial
segment separately. At startup apply the same estimates
to chain tails in deletions §3 and to every subtracted
input. A bare small difference with size $K$ has
$\omega_N=1$. The induction keeps the **A** lifts in all
subtractions. A translated numerical correction of
jetlimits (5) multiplies lower words by bounded numbers
of A and has the same support restrictions. This proves
(1). In particular on the marked subsets the difference
of the extracted scalar sums is $O_{i,\delta}(K m_N^{-1/20})$
by summing (1) with $V_s$. The unmarked changes are
bounded. Thus the small-error claims (6)–(8) of nulls
hold also with the same A renormalizations on P. In
(8) the number from a one-label subtraction is the
one from A, with the A mean there. It multiplies the
remaining P value. The bare zero-mean row itself has
zero integral in both by the same deletion identity,
including charge projection by magnetic §1. Separations
and the exponential tail in (5) of nulls are unchanged.

## 3. One flux difference

Take iterated limits of the needed bounded linear
evaluations, denoting $r_i=D_i^P/D_i$ and
$\mathfrak D=w_P-r_i\omega_A$. For any single null
label $\mathfrak D(O)=0$ by lifting with the same
finite equation plane and applying §2 to nulls §3.
Indeed the A number cancels identically under
$\mathfrak D_N$, leaving only the row and the small
difference. The same proof with one separated spectator
shows conservation of the A currents beside that
spectator in $w_P$ since the currents are odd. This
uses local charts and a finite partition of unity on
the torus, with all periodic images.

In onecontact (1) take the first input to be the
profile divergence of $\bar J$ and the second $J$.
Use $\mathfrak D$ on the pair in place of the connected
test against $W$. The output coefficients are exactly
those determined in A. In detail, use the finite
equation representatives of onecontact §1. The pure
numbers on the pair vanish under $\mathfrak D_N$.
The term from the mean of the first field is zero by
parity. The variation and two subtractions have the
same bare stencils on the lift. Apply (1) to the
projected error of onecontact §2 and to its equation
part. Its prefactor $K_N$ is bounded by the finite
detecting systems of A. The rest is the same single
field on both sides with convergent coefficients. This
proves the asserted substitution without dividing by
$r_i$ and without imposing any symmetry of P under
permutation of the flux plane.

Choose $f=1$ near the inner support. The P value of
$\bar J(\partial f)J(g)$ is zero by conservation on
$1-f$, admissible because the singlet spinor is periodic.
The A value is $m_i t^\mu\int g$. Only the constant
normal coefficient of onecontact remains. It is
$t^\nu T_{\mu\nu}$ by tensor (1), since the shell
computes precisely that centered class. Sum over $g$
in a partition of unity. Both improvement terms are
derivatives on the torus and give zero on $1$. Thus
\[
              \mathfrak D(\Theta_{\mu\nu}(1))
                         =r_i e_i\,d^4\,\delta_{\mu\nu}.           \tag{2}
\]
Only the untwisted functional enters the definition
of $e_i$. This formula also explains why a constant
added to a representative of $\Theta$ cannot be used
to adjust the energy.
