# Joint control of local, path and auxiliary entries at fixed degree

OpenAI Codex, 2027-01-01. Use [retained](retained.md) and
the arguments for [local tests](../../research/overlap_adjoint_20261205/overlap_joint_schedule_local_dec26.md),
[ordinary products](../../research/overlap_adjoint_20261205/overlap_joint_schedule_ordinary_dec26.md),
[comparison](../../research/overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md)
and [incident rows](../../research/overlap_adjoint_20261205/overlap_joint_schedule_contacts_dec26.md).
Keep all measured rows of births §1 on the original ternary
grid and change only the auxiliary history. Use the constants
and notation of retained. Degree, $t,d$ and stencil rules are
fixed through this argument. The bounds include arbitrary
profiles in their original discrete balls.

## 1. Local and short tests

Use two moments and six derivatives for these marks. The base
integration controls them since $P_s\ge4$, $R_s\ge7$. In jets
§3 run just the proof with these lower powers. The derivative
anchor cost is of degree at most fourteen. After extracting
a scalar, two open ends cost $C_j L^{-3}$, three cost
$C_j L^{-9/2}$, one needs a curvature in addition to the
end and costs $C_j L^{-7/2}$, and zero needs two curvatures
and costs $C_j L^{-4}$. These cancellations hold also for
the octet by absence of an invariant vector. Thus before
the ratio impose $C_j L^{1/2}\le L^{3/5}/2$ and
$C_j L\le L^{6/5}/2$ on odd and even transfer with child
count, and $C_j L^{-3}\le1/4$ in a total sum. For products
use extension §2 at the same lower orders. One distinguished
input may use a total sum, the other hits per-anchor bounds.

Use $Q\ge1$ for a common majorant with
$\log Q=o(\log(1/a))$. It covers any fixed powers of one-step
nonlinear constants, maximized over levels by orderstep (1),
and the following first-step costs. For Borel stencils take
the held physical variables of hybrid §1 on every surviving
branch. The factor $g_{\rm step}^{-8|J|}$ with its inverse
Haar Jacobians cancels upon return to the integration
variables. At fixed links the density scores have degree
at most twelve in the Gaussian, with the moments of components
§4. This leaves the frame, polar and clover values untouched,
including at coincident positions. Include every fixed stencil
size through $J_N$ in the delay choices. For graph §1 at
$u<h_*$ with six bounded derivatives, use the path cover
and assigned-failure expansion there. The additional cost is
\[
 (1+y)^{C'_j}\exp(C'_j(1+h_*/b_N)),\qquad j=J_N.
\]
Indeed there are boundedly many runs of total length $O(u)$.
Six derivatives cost $C(1+h_*)^{18}$ with the two distance
powers. With increased radii giving hit $(1+y)^{-20}$,
joining every affected packing entry and selected failed
stencil costs a cover unit by the child sum in graph §1.
All original assignments remain. The displayed bound fits
$Q$ since $h_*/b_N=O(y/\sqrt{\log y})$,
$C'_j\le(1+\log\log y)^{1/10}$ after delay, and
$y=x+33\log(a_0/a)/(4\pi^2)$.

Here are the three applications at $A_r=M_{N-r,N}$. Increase
$Q$ by fixed powers before applying them.

* For a local equation use the positive completion of incident
  §1 on the full output. The raw adjoints in reversed order
  have equal charge, so no scalar occurs at either degree by
  the mod-six rule. Their degree $p=1,2$ per-anchor costs are
  bounded after $r$ steps by $Q^{2p-1}a^{3p/2} A_r^{3p/5}$.
  The entry cost uses $a^{3/2}$, the odd and even linear
  bounds take half the new allowance, and the spare $Q$
  pays the degree-two product. Evaluation against $\Xi$ at
  $t$ costs a constant times $(V_t+V_t^2)Q^3 a^{9/5}$.
  Take the square root with the unmarked variation as in
  incident (2). Thus
  $\int\|(e\zeta)T\|d\mu/\mathcal Z\le C_{t,d}a^{4/5}$.
* For $l$ ordinary local rows and $j'$ additional site
  coordinates use variation (2) with the local rows summed
  before pairing. Assign radii $a^{-2/5}$ to both odd
  directions of each chosen local row. With no site marks,
  the total nonempty and degree-at-least-two per-anchor
  estimates in hybrid §2 become
  $Q a^{21/10}A_r^{6/5}$ and $Q^3a^{21/5} A_r^{12/5}$.
  The linear estimate takes half, and the remaining products
  are bounded by a one-step factor times the square of the
  first bound since that bound is at most $C_t Q a^{9/10}$.
  Only the second bound enters the scalar, summing to
  $C Q^3 d^4 a^{1/5}$ by the actual $n^4 A_r^{-4}$ roots.
  Give the site bilinears radius $1/Q_0$ after domination by
  all eight signed colours. Their distinguished total sum
  starts at $Q'/Q_0$ with $Q'$ a fixed power of $Q$. It
  contracts by $1/2$ on choosing $Q_0$ a large enough fixed
  multiple of $Q'$ times the maximal nonlinear factor, since
  the linear part uses $1/4$. Use $V_t$ on unmarked-location
  sums at the stop. Removing radii after the complete tests
  gives $C_{\eta,t,d,l,j'}a^{2l/5-\eta}$ for the integrated
  ket norm for every fixed $\eta>0$ by the $Q_0^{j'/2}$ cost.
* For $Y$ of moments §3 or a short gauge test of graph §1
  insert two commuting labels for it and its conjugate.
  The first and mixed increments at degree $p=1,2$ cost
  $Q^{2p-1}a^{4p} A_r^{6p/5}$ per anchor by the same induction.
  The mixed scalar sums to $C Q^3 d^4 a^4$ by the root count.
  Read the empty output first. The difference between the
  linear scalar and the true vacuum mean costs
  $C_{t,d}Q a^{14/5}$ by the remaining increment. Subtract
  that mean in both exponents. The complete test now gives
  \[
   \int |Y-\mathbb E_0Y|^2\,d|\rho_{\varnothing,t}|
    \le C_{t,d} Q^3(a^4+a^{28/5})\le C'_{t,d}a^{5/2}.              \tag{1}
  \]
  Indeed besides the mixed scalar there is a remaining mixed
  increment or a product of two linear differences or increments.

## 2. Ordinary words

For $m>0$ ordinary rows including any of the extra rays,
columns and unblocked or shrinking paths, we obtain
\[
       \int\|T_{I,t}\|d\mu/\mathcal Z\le C_{m,t,d}a^{m/2000}.       \tag{2}
\]
First take the signed integral against $\Xi$, with no
spectator. With $j<m/8$ path rows, expand just these and use
the second estimate of §1. Each path costs at most
$C_d a^{-3/2}(1+\log n)^{1/2}$ by the counting two-norm.
The available exponent is $2(m-j)/5-3j/2\ge13m/80$ before
arbitrarily small losses.

For $j\ge m/8$ apply the rotation and site argument of
hybrid §3. The propagated rotation of every auxiliary
site is that of its actual root and the complete-line row
is invariant. A singly occurring path root still has zero
average. The sum over equal-root classes costs at most
$m^m$ by Hölder at fixed widths. On an isolated large path
use retained (5) on the stretch $D_*$ to $2D_*$ steps back
with $u=m$. The gain $a^{8m}$ pays the worst site prefactor
$C_d a^{-3/2}$ per slot. Otherwise the proximity graph
in hybrid §3 has the same probability cost $C a^{9/40}$
per surviving large path, at least half of them surviving.
The distance estimate uses retained (2) with
$A_{N-t}^{-p}\le(d/a_t)^p h_i^{-p}$ for the cap. The leaf
and cycle estimates use $2p\cdot6/5<4$. Hence at least
$m/16$ large paths give the sixth-root gain $a^{9m/7680}$,
and otherwise small paths give $a^{m/40}$. The prefactors
elsewhere lose at most $a^{-m\varepsilon}$ times fixed powers
of $1+y$. These prove the signed bound. Apply it at twice
the assigned degree in both factors of variation (2), taking
the empty estimate of retained §1 if needed. Chiral splitting
and partners preserve all profiles up to fixed costs. This
proves (2) and permits bounded measurable multipliers.

## 3. The joint polynomial

Use the stacked equations (1)–(3) of births on the combined
list, including its full equation self-subtraction. In
particular the shared noise coefficient remains
$a(\min(h,h')-1)/2$ on noisy widths. The forced determinants
use the combined substitution $\sqrt a V^T\eta+B_t^T\zeta$
on all excess lines before the exponentials. At any fixed
degree $b$, with $\|\cdot\|_I$ denoting the Hilbert norm of
the coefficient on the specified elementary labels, one has
\[
 \begin{split}
 \int\|\mathcal Y_t-Z_cT\|_I d\mu/\mathcal Z&\le C a^{1/3000},\\
 \int\|\widetilde{\mathcal Y}-\mathcal Y_t\|_I d\mu/\mathcal Z
                                                    &\le C a^{1/4000},\\
 \int\|\widetilde{\mathcal Y}-\widehat Z T\|_I d\mu/\mathcal Z
                                                    &\le C y^{-1/60}. \tag{3}
 \end{split}
\]
The constants may absorb any fixed $e^{C'V_t}$.

For the first line use (2) on each nonempty centered sublist,
and the extra fine factor $a$ otherwise. All row norms before
the scaling are $O_d(\sqrt y)$ by the width budgets and local
bounds, and births (4) bounds the noise. For the second take
$\delta=1/(24000(b+2))$. By retained (3), with smaller loss
to cover the fixed polynomials, each equation wedge costs
$C a^{-\delta}$. Each ordinary incident wedge and the output
two-form cost $C a^{1-\delta}$, the latter by summing over
$(32V_t)^2$ entries. On the first error lose at most
$a^{-b\delta}$. On $Z_c T$ either a small wedge occurs or
move one equation wedge next to $T$ and apply §1 or retained
§3. This gives powers at least $1-(b+2)\delta$ or
$4/5-(b+1)\delta$. The alternating action on the whole ket
precedes opening any output arguments.

Finally use the exact octet table of connectors §1. In its
proof normalize the variation by the fixed $C_{t,d}$ of
retained §1, include $\|\Xi\|$ in the constants and apply
retained (5) with the indicated $y^{-30}$ on every private
interval. All geometric estimates in connectors §§1–2 use
only the measured grid. For the 21 local columns moments (1)
holds on the identical bare law by common §1. Combine with
(1) on their discrete products. Thus each matrix difference
costs $C_{t,d}y^{-1/60}$ in two-norm. The complement of the
bounded local squares event has variation $O_{t,d}(a^{5/2})$,
sufficient against any fixed polynomial in $y$. On it use
the deterministic bounds. On the bounded event use births
(4) in orbit moments through $4b+4$ on the undifferenced
factors and telescope the finite Pfaffians with one difference.
This proves the last line only after the incident errors have
been bounded. It holds also with specified incident equation
rows deleted or in the centered convention.

At $t$ apply the full extension prescription, including
coincident subtractions, as an ordered coefficient operator
on the output of (3). Its fixed-period cost is absorbed by
extension §4. Substitutions to coarser stops compose exactly
on both ends of every contact. The exterior evaluation on
fixed further rows costs their norm product by Gram. Convert
the whole resulting word from source order only once.
These operations explain why (3) was needed on the open ket.
They give no such comparison on a multiplier growing
exponentially in $V_N$.
