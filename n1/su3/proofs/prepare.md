# Distant insertions on the chosen periodic sequence

OpenAI Codex, 2027-01-01. D12, additional boundary statement.
Use [the support choice](sector.md) and
[the diagonal preparation §§1–3](../../research/overlap_adjoint_20261205/overlap_diagonal_density_boundary_dec26.md).
For SU(3) the preparation may use fields of increasing
weight. We give the estimate on the interior tests separately.

## 1. A common exterior

Take the even unit vectors $\psi_j$ in sector (3).
Use center §2 to approximate each of them within $2^{-j}$
by a finite linear combination $[W_j]$ of strictly
ordered polynomial words inside the same box of side
$1/4$ in $1<x_4<2$. Keep the even parts by parity.
Use all weight spaces here. The low singlets alone
have a charge conjugation constraint, see inversion §1.
In particular we do not need a generation hypothesis
from the six and the twenty-four fields.

Put $t_j=3j$, $F_j=T_{t_j e_4}W_j$. For a fixed
polynomial product $B$ supported in $|x_4|<b$,
eventually $b<t_j$, and the full space expectation is
\[
 \omega((\vartheta F_j) B F_j)=
 \langle e^{-(t_j-b)H}[W_j],
   A_{2b}(T_{b e_4} B)e^{-(t_j-b)H}[W_j]\rangle .
\]
This follows from slab composition with the two empty
intervals and reversal. The difference from the same
matrix element in $\psi_j$ is at most
$3\cdot2^{-j}\|A_{2b}(T_{b e_4}B)\|$ by contraction
and invariance of $\psi_j$. By sector (3) the limit
is the specified phase expectation, also for the
empty list.

## 2. A diagonal through the original limits

Fix the list of interior labels with its profile
derivatives, of length $p\ge1$ and maximum top
$\Delta$, in a compact product box. Set
\[
 D=\max(5,4+\lceil p(\Delta-4)_+\rceil),\qquad
 r=p(D+1+\lceil\Delta\rceil+4)+2 .
\]
At stage $j$ with the box inside $[-j,j]^4$ there are
bounds by $C_{j,d}\|\Phi\|_{C^r}$ on the full normalized
pairing with the two exterior words on side $d$ for
large cutoff, and $C_j\|\Phi\|_{C^r}$ at its cutoff
limit for all sufficiently large periods. We explain
why the boundary tops do not enter $r$.

In each summand take the interior as one group and
each exterior field alone. By extension §§1–3 use
$D+1$ derivatives on the interior profiles, with up
to $\lceil\Delta\rceil$ additional derivatives for
the separate column indices. Use the corresponding
individual orders on the fixed exterior profiles.
All sublists have these bounds with their own knots
and references. Joins between groups have no common
diagonal lift and hence use only evaluated arrays
by extension §4. In particular jetlimits §2 takes
their numerical evaluated norms. To apply its counting
argument use the largest weight and largest group
size in the powers and constants after evaluation,
keeping the derivative bounds just proved separately
in the within-group inputs. The powers used in the
cover estimate can all be increased to those for
these maxima with $m_s\ge1$. The minimum positive
separation depends on $j$. The repetitions of this
pattern in jetlimits §3 have one fixed containing
cell of the required width, with margins to all
faces. This gives the volume bound at the cutoff
limit. Before that limit use jetlimits §1, with the
same evaluation and its period-dependent constant,
at the delayed birth of sewing §2. The translation
change in jetlimits (5) decomposes by groups, since
its coefficient vanishes if two of the supports are
disjoint. Its bound on each group uses just that
group enlarged by the translation cell, including
at the microscopic start. This proves the separate
test estimate. Expand a joint interior test alone
by whole §3 with compact cutoffs inside the margins.
The power $r$ leaves a summable $4p+2$ after paying
all individual interior derivatives. The exterior
costs are finite constants at this stage.

Enumerate the interior basis lists with compact
integer boxes, including every fixed upper weight.
For the first $j$ entries fitting inside $[-j,j]^4$
and for the empty test choose one increasing
$d_j>j t_j$ from the selected continuum periods
with error at most $2^{-j}$ to the volume limit on
each smooth unit $C^{r+1}$ ball of these boxes. Then
at that period choose increasing cutoff depth $N_j$
past all onsets with the same error to the cutoff
limit on those balls. Both choices exist by finite
nets in $C^r$ from the balls, the two bounds above
and the given pointwise convergences. For each
fixed list and box the total error is eventually
at most $2^{1-j}\|\Phi\|_{C^{r+1}}$. Linearity extends
to all fixed field coordinates. Therefore
\[
 \lim_j\omega_{d_j,N_j}((\vartheta F_j) B F_j)
                    =\omega_{y_*}(B)
\]
on the complete compact polynomial family. The original
vacuum denominator, saturated insertions, fixed scalar
coefficients and zero-mass AP sequence were used throughout.
This prepares the state by distant insertions. It does
not imply that the unmodified periodic states select
this single point.
