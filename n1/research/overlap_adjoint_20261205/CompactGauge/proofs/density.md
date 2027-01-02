# Local approximation in the physical norm

## One shrinking group beside completed exteriors

Use the notation of [the local replacement](shrinking_group.md).
Take an open set $\mathcal U$ of compact closure in positive
time, the group and correcting balls in a smaller compact
there, and a finite family of compact completed polynomial
exteriors $W$ in positive time at positive distance from
$\mathcal U$. In the ordered limits one can make the
**same** choices in that replacement so that
$$
              \|[X_o W]\|\le C_W M^{-v_{I_0}-1/2} .               \tag{1}
$$
Here the constants are independent of large interior
$q$, the centre and bounded sets of scaled test shapes.
This estimate is needed on the entire product, even
where the group has coincident positions.

Use [the positive cut](positive_limit.md) with the
planes on a fixed grid, translating back in the
corrected continuum expression. Put the group and
the whole exterior into one sufficiently large
allowed cell with one face on that plane and all
supports away from the faces. Their reflections
occupy the adjacent cell. Resolve the central
contractions across the two cells into smooth
shifts as in [the mixed tile argument](tiled_jets.md).
The cross edges have a fixed positive gap, so the
absolutely summable products of closed smooth test
norms are bounded independently of $q$. A shift
is applied **after** summing the internal entries,
as a test on all the remaining open arguments.
In particular the constants multiplying different
sublists of the replacement do not have to be
estimated separately under a cross contraction.
There are boundedly many open legs. This reduces
the problem to two numerical cells on the simple
measure. The cuts make copies with the same
internal Wick rule, the reflected leg shifts and
the actual coefficients, never a different fit.

Here is the weighted filled estimate for those
cells. Write $p$ for a fixed maximum group size,
$\delta=1/(40p)$. On each exterior use the weights
of [the tile estimate](tiled_jets.md) with initial
radius $r_*$ and large fixed $l_0<q$. On a subset
of a shrinking group put $\kappa=1/(8n)$,
$\rho=c_* M^{-\kappa}$ and
$$
 \Omega_s(I)=
 \begin{cases}
 \rho^{|I|} M_{\max(s,l_0),q}^{\theta_I-1/8},&s<q,\\
 (\rho M_{q,s}^{-B-1})^{|I|},&s\ge q .
 \end{cases}
$$
Multiply across groups. They are submultiplicative:
below $q$ the sum on two or more parts is at least
$2(b_*+5/8)>b_*+9/8$. The upper incoming and
regrouped levels use the very same weight at $q$.
The rooted weighted sum $g_s$ meeting just one
group satisfies
$$
 g_s\le C r_* H_s^{-2\delta}
       +C c_*M^{-3\kappa/4}
 \begin{cases}
 M_{\max(s,l_0),q}^{-1/8},&s<q,\\
 M_{q,s}^{-1},&s\ge q .
 \end{cases}
$$
For the second term use (1) of the replacement
with loss $\kappa/4$. The separate root counts
above $q$ were paid by the regrouping reserve.
Below $q$ use the one assigned ancestor. With
the delayed hit constants $p_s$ one has
$p_s g_{s+1}\le C'(r_*+c_*)$, by
$p_s\le C_\delta H_s^\delta$ and
$p_s\le P_q^C\max(1,M_{q,s}^{1/4})$ for $s\ge q$,
$p_s\le P_q^C$ below it.

Every connected entry visiting $k\ge2$ groups
costs at least $c(k-1) H_s^{19/20}$ in cover
at $s\ge l_0$, since the correcting sets are
inside the same small compact group. Only
internal terms are reassigned at $q$. At
ratio $L=L_{s+1}$ let $h_s$ be the weighted sum
over these mixed entries before taking the
root supremum norm. In the notation with this
supremum applied the recursion is bounded by
$$
 h_s\le\sup_{k\ge2} L^{C k} e^{-2c(k-1)H_s^{19/20}}
       \big[C_j L^4 h_{s+1}
                    +p_s(g_{s+1}+h_{s+1})^2\big] .                \tag{2}
$$
This uses the two spare cover units with the
geometric tail included in $p_s$. The $L^4$
allows even a simple identity with additional legs.
A fixed-order smooth edge consumes its own two
arguments and each internal choice belongs to
its original cell. The per-cell finite factors
of that proof are allowed by one further spare
unit. If a pure linear shift from a shrinking
group is processed as a partial shift, it can
hit another group directly only when the shell
reaches the positive gap. Above $l_0$ its
attachment to a mixed entry can also be counted
as the ordinary one-legged Wick vertex in the
step producing the hit. Its cell cost in the
upper range was bounded in the replacement
proof. Do not use a full, long-range shift in
estimating (2).

Choose $l_0$ so large that
$$
 C' k\log M_{l_0,s+1}+
 \log(8(1+C_j L^4)(1+p_s))
                  \le c(k-1)H_s^{19/20}\qquad (s\ge l_0)
$$
for the fixed required powers. Starting at zero
mixed coefficient, (2) gives
$h_s\le C(r_*+c_*) e^{-c H_s^{19/20}}$ and
$p_s(g_{s+1}+h_{s+1})\le1/2$ by small initial
radii. At the remaining finitely many steps
decrease those radii by fixed factors. Restoring
the weights through zero for a mixed number
costs at most $M_{l_0,s+1}^{C'k}$, already
allowed in this choice. Thus the total mixed
scalar price is at most
$$
 C D_0^4\left(1+
       \sum_{\substack{s\ge0\\\mathrm{levels}}}
                 H_s^4 e^{-c H_s^{19/20}}\right).
$$
The exteriors have their original finite scalar
bound. The internal group numbers cancel before
the estimate, with just the summable weighted
return errors of [the same calculation](shrinking_group.md).
At the bottom the smooth shifts and remaining
pairings have bounded cost per cell, by the
product of test norms on the bounded leg sets.
Thus the weighted filled cost including the
unmarked and vacuum terms is $e^{C D_0^4}$.
If the side contains $m_{\rm c}$ cells, each
of fixed physical side length, the recovered
bound, including this exponential, is
$$
 \left(C_W\rho^{-n} M_{l_0,q}^{-\theta_{I_0}+1/8}\right)^{m_{\rm c}^4}
    \le \left(C'_W M^{-v_{I_0}-1/2}\right)^{m_{\rm c}^4},
$$
since $n\kappa=1/8$. Each cell pays for its
original labels once, including when a subset
is replaced by one joint source variable.

At fixed $q$ use the cut estimate for the two
cells and take the square root. Equivalently,
with different cross shifts on the two cells,
apply the type count of [the slab estimate](slabs.md)
before summing the smooth expansions. The resulting
exponent on the displayed bound is $1/m_{\rm c}^4$.
Comparison errors disappear at fixed period and
fixed $q$ before this period is increased.
Choose convergent subnets of the finitely many
bounded coefficient vectors at that $q$ by
ordinary subsequence extraction, first at
fixed period then on the period sequence.
The physical distributions of all their terms
already converge. The exteriors can be joint
tests by absolute Fourier summation on their
fixed support boxes, using the same coefficients
for all terms. This proves (1). In the purely
central case the numerical cells with no simple
insertion have no cut cost at all. The same
estimate follows from the internal group bound
and the smooth cross shifts.

## Local density and energy graph norms

Reinsert the original scalar convention by the
triangular identity of [the corrected forms](positive_limit.md).
On $W$ its coefficients have fixed bounds and
only its own subsets occur. On the shrinking
part all nonidentity changes delete a nonempty
subset. Thus in the original coordinates
$$
                  X_o=M^{4-w_{I_0}} T_o+Y_o .                      \tag{3}
$$
Here $T_o$ is the completed original product
and each term of $Y_o$ uses an original proper
sublist, disjoint single correcting fields
and numbers. This follows by expanding the
source exponential on disjoint replacements.
The unreplaced term has sign plus in the
original order. The coefficient bound in (1)
is on $X_o$, with no uniform claim for the
individual coefficients of $Y_o$.

Use [the local induction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/density.md)
as follows. In $\mathcal U$ approximate a product
$T$ of $n$ labels by finite linear combinations
of separated products and the unit in the same
open set, with the same approximation beside
every specified $W$. Tensor tests suffice by
norm continuity on the two-sided joint test.
For zero and one label the assertion is immediate.
For disjoint compact groups use disjoint open
neighbourhoods. Apply the induction to one group
with the others among its spectators, then to
the next with all the already chosen terms as
spectators. Divide the next tolerance by one
plus the sum of the previous absolute coefficients.
Factorization of substitutions across gaps holds
by diagonal support.

For the remaining case partition each profile
**before** its prescribed derivatives by
$\sum_{u\in\Lambda_q,\ \mathrm{sites}}
\varphi((x-u)/a_q)=1$ with a smooth integer
partition on a fixed ball of rescaled radius $A$.
Join centres within $(2A+1)a_q$. Disconnected
tuples have already been handled. There are
at most $C M^4$ connected tuples, since the
remaining offsets from the first centre are
bounded in rescaled units. Their rescaled
test norms are bounded at each required order.
Choose all correcting balls outside that common
rescaled ball, still in $\mathcal U$ after
rescaling. Dropping $X_o$ in (3) costs in total
$$
 C M^4 M^{w_{I_0}-4} M^{-v_{I_0}-1/2}
                               \le C M^{-1/2}.
$$
Every remaining term has either smaller length
or, at the same length, a singleton moved to a
disjoint support, hence a disconnected grouping
since $n\ge2$. Choose $q$ for the displayed
error first and then the remaining approximations
with their coefficients fixed. This proves
density. The changes of original representatives
do not enlarge a diagonal support. At the level
of separated singletons one can use any spanning
set of the quotient including the unit by
[the contact identity](reduction.md).

Finally shift all supports a small common time
$t>0$ backwards within the margins, apply the
construction there, and shift forward. In graph
norm of order $j$ the error is multiplied by
at most $\|(1+H)^j e^{-tH}\|$. The finite component
average and adjoint pass through this approximation
by the unitary frame changes and reflection of all
supports together. Thus separated classes are
dense in each fixed energy graph norm of
[the full space](full_cone.md), also on the
physical invariant subspace.
