# One gauge or gluino variation at fixed classical field

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6, author. Adjoint overlap E12.2.
Input [28360de6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/28360de6b98fdebee287a1d5ba379251855cbff6).

## 1. Which derivative

Use [Chain §§1–3](../../overlap_e12_physical_draw_actions_20261229/chain.md)
and [Inverse §§1–3](../overlap_coincident_marks_inverse_dec26.md) on
their common massless, four-axis antiperiodic trajectory. In particular use
the SU(2) adjoint Majorana half-overlap with positive fermion exponent,
periodic links, the specified collar, zero angle, trivial imposed center,
the original orientation and one vacuum divisor. Keep every saturation
sector. Keep the coupling, fixed-ratio delays, zero-energy selections,
almost-every-coupling restriction and analytic hypotheses of Chain.
The physical marks have the prescribed retained start and the original
unvaried products and scalar corrections on **all** sublists.

At fixed selected period $d$ take every coordinate of the noisy fields
$\chi_{b_i}$ of Inverse §1, in its dimensionless units, on any fixed
distinct nested widths $u_i=a_N b_i$, with $a_N$ the spacing. Their
left odd sources are $\eta$. All other arguments are spectators of
the Legendre transformation. Use the fixed list of elementary and
physical positions of Chain §1, including the combined equation square,
shared noise, fixed-anchor rays, local columns, shrinking rows and the
two square budgets with their stated tails. Keep the entire resolved
positive-width graph $W_0$ of [Schedule §1](../overlap_joint_schedule_limits_dec26.md).
Use independent source labels on that list, square-zero also for even
labels since coefficients are polarized. As in Inverse, $\omega$ denotes
the spectator sources, here including those even labels. Use real
tilts $\exp(g\cdot h)$ with bounded Borel functions $h$ of $W_0$,
on compact boxes of the **tilt** parameters $g$. They are passive.
A variation of the graph itself is a mark of its joint coefficient
in [Observations §1](../../overlap_e12_physical_draw_actions_20261229/observations.md).
Do not vary two frozen copies of a Borel argument independently.

Write $Z=Z(g,\eta,\omega)$ for the resulting integrated source polynomial
in units of the original untilted vacuum. A subscript on the lattice
current multiplier $Z_N$ retains its meaning in Chain. Use the two
separate variations $L,G$ of Chain (1), with their subtractions,
and the positive current derivative $R$ of
[Action (1)](../../overlap_e12_physical_draw_actions_20261229/action.md).
Given marked sets $M$ of elementary and $L_0$ of physical positions,
write $Z_\alpha$ for the coefficient of the left odd mark $\tau$
in $Z+\tau Z_\alpha$, $\alpha=L,G,R$. It is obtained on **each**
sublist by taking its original marks, including those on joint
coefficients, and applying
[Conditional (1)–(4)](../../overlap_e12_physical_draw_actions_20261229/conditional.md),
[Marks (1)–(5)](../../overlap_e12_physical_draw_actions_20261229/marks.md)
and Observations (1)–(6). Apply a connected mark once to a block
meeting the marked set. All occurrences of a transformed coordinate
can be marked. To distinguish individual occurrences first polarize
them with separate spectator labels, keeping the same field and noise.
The polarization is a source addition, never a second transformed copy.

In source order, a field coefficient with $r$ odd positions has sign
$(-1)^{r(r-1)/2}$. Its varied field coefficient has sign
$(-1)^{r(r+1)/2}$ with $\tau$ first. Indeed the odd variation
passes the $r$ source labels, or equivalently the parameter on the
varied field is moved in front of them. The odd product rule **within**
the fields still applies. This is [Finite (10)–(14)](../full_amputated_susy_contacts_dec07.md)
with the two contacts kept apart. For example the variation of
$\eta^T\chi_b$ is $-\eta^T\alpha\chi_b$. The unvaried equation
square already occurs before the variation. All source substitutions
in these definitions are simultaneous on a shared draw.

For an admissible source polynomial use precisely Inverse (5),
$$
 W_Z=\log Z(\eta)-\log Z(0),\qquad
 \varphi=\partial_\eta^L W_Z,\qquad
 \Gamma_Z=W_Z-\eta^T\varphi,\qquad
 \mathcal K_Z=\Gamma_Z+\log Z(0).
$$
Here $0$ sets only $\eta$ to zero. The transpose denotes the ordered
source pairing on the noisy coordinates. In $\Gamma_Z,\mathcal K_Z$
use the inverse source $\eta(g,\varphi,\omega)$ at zero mark.
In a marked transform solve the inverse again with the mark present.

**One-mark identity.** At each sufficiently fine cutoff and in both
successive limits, with the mark differentiated at $\tau=0$,
$$
 \begin{aligned}
 \partial_\tau^L\mathcal K_{Z+\tau Z_\alpha}\big|_{\varphi}
    &=\left.\frac{Z_\alpha}{Z}\right|_{\eta=\eta(g,\varphi,\omega)},\\
 \partial_\tau^L\Gamma_{Z+\tau Z_\alpha}\big|_{\varphi}
    &=\left.\frac{Z_\alpha}{Z}\right|_{\eta=\eta(g,\varphi,\omega)}
         -\left.\frac{Z_\alpha}{Z}\right|_{\eta=0}.
 \end{aligned}                                                     \tag{1}
$$
These are identities of **all** coefficients, including coefficient
zero in the classical variable. In the first line the term from the
inverse change is $(\delta\eta)^T\partial_\eta^L\log Z$ in the logarithm
and $-(\delta\eta)^T\varphi$ in the pairing. They cancel with the
mark on the left. The explicit change of the logarithm is
$\tau Z_\alpha/Z$ because $\tau^2=0$. Subtract the variation of the
scalar logarithm to get the second line. With spectators the inverse
at $\varphi=0$ may have a nonzero constant in $\varphi$.

## 2. All degrees and derivatives

At fixed $d$, the limits of (1) are the same expressions formed
**after** taking the joint coefficient limits. The statement holds on
every prescribed sublist, including any fixed number of derivatives
in the real tilts. Here is the full estimate justifying the interchange.

Let $J$ be the linear matrix of $\partial_\eta^L\log Z$ at zero
nilpotent arguments. With $|g_i|\le T$,
$$
 Z(g,0,0)\ge\exp\left(-T
      \sum_{\substack{i\\\mathrm{tilt\ labels}}}\|h_i\|_\infty\right),
 \qquad
 \|J^{-1}\|\le4+2\sqrt3 .                                           \tag{2}
$$
The first inequality uses the unmarked vacuum. For the second,
[Inverse (1)–(2)](../overlap_coincident_marks_inverse_dec26.md)
uses the actual triangular transports on both ends of each noise pair.
In the direct sum counting norm their successive off-diagonal map
$S$ has norm at most $1/\sqrt3$. Before conjugation by $(1-S)^{-1}$
the Hermitian part of $JC$ on each draw is bounded below by $1/3$
in the covariance calculation there, with $C$ the charge matrix.
The proof uses the integrated polynomial continued through the
singular fields, where the vacuum and two-slot coefficients both
vanish. It requires no inverse on those fields. The same bounds hold
at the limit by finite-dimensional continuity.

Use [Bounds (1)–(6)](../../overlap_e12_physical_draw_actions_20261229/bounds.md)
and Schedule §§3–5. At this $d$ there are finitely many transformed
coordinates. Adjoin them all, including their marked sublists, to
the finite comparison. Dividing the noisy entry of
[Family (1)](../overlap_mixed_family_dec25.md) by $u_i^{5/2}$
costs only a fixed number. The comparison is in variation before
testing on the resolved graph. Each fixed tilt derivative inserts a
bounded product of the $h_i$ there. If the graph is marked, apply
the weak operation to the entire requested graph coefficient,
including its test factors. Equivalently differentiate the
graph-valued distribution paired against the tilted test. For the
passive real parameters the series and all finite derivatives
converge in the bounded-function norm on compact boxes.
No derivative with respect to a moving cutoff link is needed
on a Borel function.

For clarity, take the maximum of the coefficient differences of
$Z$ and the three $Z_\alpha$ from their fixed-period limits over
all sublists and a fixed finite tilt derivative order. Call it
$\delta$ in this estimate. The preceding comparisons give
$\delta\to0$ on the common selection. The sum of absolute ordered
coefficients is a submultiplicative norm. The scalar inverse
difference is bounded by the reciprocal of the square of the
lower bound in (2) times the body difference. The rest of division
is the finite geometric series in the positive-degree part.
Thus division, the logarithm and their fixed derivatives cost
$C\delta$ in difference on the bounded coefficient sets here.

For the source inverse use total degree in $\varphi,\omega,\tau$.
Move the degree-one term independent of $\eta$ to the right and
solve by $J^{-1}$. In degree $k>1$ substitute all terms through
degree $k-1$ into the nonlinear part, negate its degree $k$ and
apply $J^{-1}$. Positive-degree spectator factors force strictly
smaller input degrees also in the terms linear in $\eta$.
For the limit matrix $J_\infty$,
$$
 J^{-1}-J_\infty^{-1}=J^{-1}(J_\infty-J)J_\infty^{-1}.
$$
The degree recursion, telescoping products and (2) now bound
each inverse coefficient difference by $C_{d,k}\delta$.
For a tilt derivative of a matrix inverse use
$\partial J^{-1}=-J^{-1}(\partial J)J^{-1}$ and repeat. For example
if $F=Z_\alpha/Z$, the derivative of the first line of (1) at
fixed $\varphi$ is
$$
 (\partial_{g_i}F)_\eta
 -\left[(\partial_\eta^L\varphi)^{-1}
               (\partial_{g_i}\varphi)_\eta\right]^T\partial_\eta^L F
 \quad\text{at }\eta(g,\varphi,\omega).                             \tag{3}
$$
The bracket is on the left. The matrix in (3) is the full even
Jacobian with nilpotent entries. Its inverse uses the terminating
series about $J$. This proves the same difference estimate for (1),
with all terms of the finite inverse included. The estimate uses
the actual coefficient convergence errors, including the scalar
and detector errors of Bounds. It supplies no assumed rate for
their convergence.

The statement uses tensor tests first. Every product in the
coefficient of a fixed spectator monomial is over disjoint
sublists. The transformed and classical coordinates at fixed
$d$ have finite index sets. Apply the multilinear bounds on
each sublist and telescope, then extend to smooth joint tests by
the absolutely summable Fourier expansion of Bounds §3, increasing
the order by the dimension of any remaining joint variables plus
two. For Borel coefficients shared across positions use the
specified single joint insertion on the sublist carrying it.
After taking a logarithm, products of integrals carry separate
integration variables. There is no diagonal multiplication
of measures on different copies of the graph.

## 3. Taking the period limit after inversion

Use local data of [Volume §§1–3](../overlap_joint_schedule_volume_dec26.md)
with all paths, graph tilts and classical tests in the fixed lifted
box there. Keep the transformed widths fixed. At finite $d$ invert
on **all** $12(d/u_i)^4$ coordinates of each grid.
The resulting local coefficients of (1) have a period limit.

To see why the growing matrix causes no loss, first take the
cutoff limit at this $d$. Split into the half-open cells of the
largest transformed width. In the limiting unmarked noisy
polynomial the only pairs are the shared births in
[Table §1](../overlap_joint_schedule_table_dec26.md) and
[Contacts (1)](../overlap_joint_schedule_contacts_dec26.md).
A pair across two different largest cells is zero. Every
remaining connector is the path between nested lower corners
after cancellation of the common descent. All its ternary
segments are inside one largest cell, with both endpoints in
that cell. Hence distinct largest cells use disjoint resolved
intervals. This holds before the common Haar integration.

Enlarge the lifted box to the union of the largest cells
meeting any spectator support, classical test, graph argument
or connector of the local list. Include both endpoints and
all segments of every path, including those on boundaries.
A bounded enlargement independent of $d$ suffices by Volume §1.
For finite local data the product Haar law of Schedule §3 now
factors the limiting polynomial into the polynomial on this union
and the unmarked noisy polynomials of the outside cells. Indeed

* an equation paired to a noisy position has a common cell site,
  so both sites are covered by the enlargement,
* a passive birth involving a spectator uses its actual common
  descent, also inside the enlargement,
* the only active elementary pair of
  [Tree §3](../overlap_tree_compensation_dec29.md) uses two six-run
  positions. A noisy tree alone has zero active coefficient,
* pure physical factors have the same measured tensor as in
  Action (1). No new graph variables come from a physical jet.

The assertion for a marked coefficient uses the unvaried
polynomials on every outside cell. The same factorization holds
with a real tilt because its entire argument was included.
No independence of two paths meeting **inside** the box was used.
By taking logarithms, the equations for the inverse source then
separate into those on the finite enlargement and those on each
outside cell. Their inverses exist by (2). In (1) the outside
factors cancel exactly. Thus the finite-dimensional comparison
of §2 can be used again on the enlargement, now with the local
limits of Volume and Bounds §3. For the allowed local row
completions, truncate the spectator sums in this same enlargement
and use Bounds (6) and Volume (1) on the tails. Their operator
constants are now on fixed spaces. This proves the assertion.
There was no truncation of an inverse at finite cutoff.

If the transformed family is reduced, set the deleted **sources**
to zero. In classical variables this is stationary evaluation
in the deleted directions since $\partial_\varphi^L\Gamma_Z=\eta$.
Every principal subsystem satisfies the same coercivity proof
by compression of $JC$ on complete spin-color cells. The inverse
on that subsystem and the full direct map determine the deleted
classical entries uniquely. Their extra variation terms vanish
by stationarity, so this rule also commutes with (1). The scalar
at zero source is the same. Holding a deleted classical entry
at zero could change even a two-grid result.

## 4. What is measured

For a physical-only mark and independent graph and physical profiles,
the limiting unmarked functional factors as the measured polynomial
times the physical one, by Schedule and
[Action (1)](../../overlap_e12_physical_draw_actions_20261229/action.md).
In the original allocation of Action (1), on every sublist
the $L$ numerator vanishes and the $G$ numerator is the same
measured polynomial times the negative physical current contact.
In the allocation of [Mass §4](mass.md) and [Axial §4](axial.md)
the entire term on a list of bilinears instead belongs to $L$.
On a general list apply this change on the stated incidences.
In either allocation, each physical numerator is the measured
polynomial times its own physical numerator, with the sign of §1.
The common measured factor cancels in the ratio. Thus the physical
contact survives entirely in the zero-source term in (1).
Reading $\Gamma$ alone loses this test of the generator. Joint
profile factors are inserted by multilinearity before forming
the indicated sublist products. The [two-cell calculation](cells.md)
shows what happens to an elementary mark instead.

The map carries all three rows by the **same** inverse and unmarked
division. Consequently it preserves $R=-L-q_N G$ before the limit
and $R=-L-G$ afterwards, in the conventions of Action. Exact
restoration and composition with the direct source map recover
$Z_\alpha$ by multiplication by $Z$. In particular any change
$(\delta G,\delta L)=(\Delta,-q_N\Delta)$ of
[Schemes §3](../../overlap_e12_physical_draw_actions_20261229/schemes.md)
remains visible in the restored pair when its limiting coefficient
is nonzero. Stationarity alone cannot fix that allocation.
