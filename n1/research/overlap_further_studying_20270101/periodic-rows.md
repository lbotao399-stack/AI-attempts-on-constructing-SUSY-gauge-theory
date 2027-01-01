# The null rows needed for the low-field chiral test

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This gives the comparison step for
[Square shell §2](square-shell.md) on the increasing schedule,
under the following inputs of the common construction.

* Use its A hypotheses, the actual equation rows and array
  estimate (14) of [Equations](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
  through the indicated orders, and the fixed-period A bound
  in the proof of (14a).
* On the auxiliary periodic spin geometry use the common lifted
  unmarked and absolute marked estimates of
  [Functional §§2–3](../mass_gap_20261227/gap_periodic_functional_dec27.md)
  including the compensated terminal upper bound. Use the actual
  corrected choices of roots, reads and common lists as in
  [the comparison](../actual_corrected_common_gap_original_antecedents_20261231/whole-canceled-AP-high-marked-source.md).
  Include the overlap localization bound for the operator and its
  first link derivative on that geometry. The auxiliary massless
  vacuum needs no lower bound in this calculation.
* For the last step use the common merged-word estimates of
  Square shell §3, with the two-label version beside one fixed
  separated low insertion for the movements. We spell out the
  quotient orders needed. A common choice of A calibration for
  the physical mass and current is required.

The notation $p$ includes the scalar compensation throughout.
The argument gives a rate in the cutoff at **fixed physical
periods and fixed tests** for the moving equation rows. It does
not give a rate of convergence of the null spaces themselves.

## 1. A cutoff estimate on the actual moving space

Write $D_N=a_0/a_N$, $D_s=a_0/a_s$. Fix $\eta>0$ small. On
the exact A subspace $\mathcal N_{d,N}$ of Equations (12), use
the same coefficients on the periodic lifts. For the centered
bare representative and each of the following tests one has
\[
       |p(\overline O_N(V;f)\,W)|\le C_{d,f,W,\eta}\,
                                D_N^{-1+\eta}|V| .                   \tag{1}
\]
The cases are

* even through six, $W=1$,
* either parity at its bound four or $9/2$, with one separated
  mass or current multiplet field of dimension at most $7/2$,
* odd through $9/2$ with the at most three interior fields of
  Square shell chosen as in [Mass minors §3](mass-minors.md).

Here $d$ includes the fixed physical A period. The support
buffers and any interior resolution are part of the tests.
Only standard local field stencils are used for $W$.

**Exact part.** Let $R,G$ denote the equation and the residual
of Equations (13) with their coefficients held fixed. On the
periodic geometry form them with its own transports, overlap
and force. As in Functional (7), exactly
\[
       \overline O_N(V;f)= R-G+\omega_{A,N}(G)\,1 .                 \tag{2}
\]
Indeed $R-G$ is the bare column, the mean of $R$ in A is zero,
and any one-label scalar cancels on centering. The coefficient
$\omega_{A,N}(G)$ includes the scalar of the **A** residual.
In particular centering (2) at a periodic expectation could
destroy the comparison.

With no spectator the undivided integral of $R$ is exactly zero.
This uses Haar integration with the differentiated density for
the gauge row, the polynomial gluino identity at every rank
and exact summation by parts. With the odd divergence or odd
equation rows, [Mass minors (4)–(6)](mass-minors.md) gives an
exponential bound for the far terms, using the extra odd degrees
there if needed. For an even row through four the gluino
equation can have at most one extra gluino, so after deletion
there are at most two slots beside a single low spectator.
A gauge equation has no available covariant open adjoint
polynomial of weight at most one. A fixed nonzero adjoint
vector is excluded by color invariance. This accounts for
the other cases. No separated mixed correlation involving
a gauge force has to be estimated here.

**Residual.** Keep the first estimate of Equations (14) before
replacing its last scale power by $1/20$. With $2\epsilon<\eta$
it reads
\[
     |G_s|\le C_\epsilon |V| D_N^{-1+2\epsilon}D_s^{\bar w-3}.
                                                                    \tag{3}
\]
In particular the power of $D_s$ after extracting the small
factor is independent of $\epsilon$. The equation coefficient
bound and the bounded birth stencils, including the density
interpretation of the differentiated gauge weight, obey this
estimate up to fixed scale factors at the birth. On the common
short lists the bare combination is identical. A discarded
overlap path at the top has the long-path bound times at most
a fixed power of $D_N$, absorbed by decreasing its exponential
constant. For the comparison between levels put
$K_s=C_\epsilon |V|D_N^{-1+2\epsilon}(1+D_s)^p$ with fixed
$p$ covering (3) and spare output costs. For an extra output
reserve one can apply the absolute single-occurrence estimate
to the previous **combined** input, paying $B_s$ and the ratio
$K_{s+1}/K_s$, as in Functional (3). The telescoping sum there
permits these fixed polynomial factors. More explicitly a
source at $s$ contributes at most
\[
 C |V|D_N^{-1+2\epsilon}(1+D_{s+1})^p
               e^{-c u_s}\prod_{i\le s}(1+B_i)^C
\]
to a terminal difference. The polynomial can also cover the
number of roots for its emitted scalar. Here $u_s=(n_s/b_s)^{3/4}$
and $u_{s+1}\ge3u_s$. The sum is finite by the growth and delay
conditions of Functional §2. The same bound from $i\ge t$
gives a polynomial times $e^{-c' u_t}$ at intermediate level
$t$. Consequently both the sum of singleton scalar differences
and the remaining auxiliary terminal singleton retain the
factor $D_N^{-1+2\epsilon}$.

For a separated mixed array containing this mark, every term
at a partition contains it once. Divide its bound by this
same small factor before applying Functional (5). The normalized
singletons have only a fixed polynomial growth in $D_s$.
The separated gain $e^{-c D_s^{19/20}}$ absorbs those powers
and the finite list constants as in the proof of (5). Restoring
the factor at the end therefore gives the same rate for the
mixed terms and their emitted scalars. The last scalar needed
in (2) is the A expectation of $G$ less the scalar extracted
in A. At a fixed level beyond the finite-period vacuum onset
(3) bounds the remaining singleton density in the proof of
Equations (14a) by $C_{d,\epsilon} D_N^{-1+2\epsilon}|V|$.
There are finitely many roots there, and no further factor
depending on the starting depth. This proves (1). In particular
no smallness of the raw scalar, or separate application of (3)
to the summands defining $G$, is justified or needed.

## 2. Passage to the one-point row and the empty complement

Take any subsequential limits on the fixed finite tests, extending
the choice to translated profiles by the fixed-period seminorm
bounds. Such bounds on periodic words with the A scalar retained
follow from Functional (4),(5) and the undivided terminal upper
bound by summing the singleton differences and the mixed terms.
There is only multiplication by the compensated vacuum on a
scalar. Mesh translations give translation invariance on each
chart in the limits. First at fixed A period and then along
periods use the moving null spaces of Equations Theorem 1.
On a basis of the limiting null space there are converging
bounded vectors from the moving spaces. Hence (1) and boundedness
on the entire finite coordinate space give vanishing on the
limiting null space. The period-dependent constant in (1)
disappears at the first limit. This proves the required
one-point row on $U_6$, with no periodic probes beside an
order-six output. Apply Square shell §3 to get (5) there.

For the divergence of the physical current use the odd case
of (1) with the $X_{l,j}$ held fixed. The divergence is zero
in the A quotient by Symmetry. For a shell replace $F_{l,z}$
by $F_{l,z}-1$, then partition this test into charts supported
away from all interior fields. This uses periodic spin.
The differentiated partition adds to the original derivative.
Consequently $p(H_{l,j})=0$ in these limits at fixed $l$.

For a movement of a mass profile one needs the local shell
identity only on $\varphi$ and its dimension-$7/2$ descendant
$a_\mu$ with one other low field present. For either field of
dimension $w$ take the simultaneous two-label expansion of
[Functional (9)](../mass_gap_20261227/gap_periodic_functional_dec27.md)
through $w+1/2$ with that spectator, multiplying by $r^3$
for the derivative shell. The error is $O(r^{0.9})$.
The A scalar is zero. The same-insertion comparison in A
against a fixed separating minor identifies the coefficient
with $qV+o(1)$ in the fixed quotient, by
[Nonvanishing (3)–(4)](../mass_gap_20261227/gap_nonvanishing_dec27.md).
The second case of (1) permits using this quotient in the
periodic reading. Replace the small shell by a fixed cutoff
using the third case of (1) for the two low spectators
(their total odd slot count is at most three). Then take the
shell radius to zero. This proves the periodic product identity
on that pair by the complementary cutoff argument. Since
$q\varphi=0$ and $q a_\mu=\partial_\mu\varphi$, both derivatives
of the separated mass pair vanish. This proves the movements,
including signed profiles of integral one. Only for the flux
on these two low fields was a further shrinking shell used.

It follows that every such subsequential limit has $s=b\xi$
by (4) of Square shell. Equivalently the ordered absolute
limsup of their difference is zero, by the same extraction
applied to a sequence approaching that limsup. This remains
an implication using the indicated original analytic inputs.
In particular strict positivity at one finite cutoff cannot
replace a common lower bound on $s$.
