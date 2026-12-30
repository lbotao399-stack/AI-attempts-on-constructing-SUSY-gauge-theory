# The precise filled-torus statement at zero mass

[Upstream declaration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ffb7d482ae52bc77835bf53b5a1546620e3ee6ff/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L817-L820) · [Question on the word and quantifiers](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8203946252) · [Lean proof](FilledLeaf.lean)

The output of `XuGap.Filled.cell_bound` is `LatticeDag.BoundsSplit.FilledCells D`.
The [input excerpt](slices.py) is from the authors' public branch
at `ffb7d482ae52bc77835bf53b5a1546620e3ee6ff`. It includes the upstream
division proof. The local contribution is the implication to its
numerator hypothesis from the separate estimates on marked entries.
The calculations use the massless copy `massless tr` and the same
numerical subtraction `D.z` as that statement.

## The order matters twice

1. Fix the label pool, capacity $k$, side multiplier $m$ and separation
   $\delta$. Choose the derivative order, calendar and numerical
   data once. After a first period $i$, for every $H$ with side
   $2H(2m a_0)$, choose a cutoff onset. At every later cutoff the
   [local estimates](FilledLeafSources.lean) are required **simultaneously
   for all the allowed words**. This is stronger than an onset for each
   fixed word. The proof also passes the fixed terminal level before
   inspecting the word. The base and derivative order have no dependence
   on $i,H,N$ or the word.
2. The grid cardinality is $(2H)^4$. [Counting](FilledLeafCount.lean)
   uses only the multiset identity of `Filled` to find
   $|w|\le k(2H)^4$. [Evaluation](FilledLeafWord.lean) goes back to the
   original list. Its `get` enumeration has exactly the given product
   and scalar shifts. This step does not use a rule that permits
   arbitrary permutations of odd fields.

`LocalExpansion` requires an exact integral with the specified
scalar $u(i,N)$ extracted and estimates on almost every reference
argument. In the closure one must supply single-set charges, the
cross-group walk, the propagation rule, assignment of terminal and
extracted entries, and the estimates on individual ordered factors.
[The input guide](bridge.md) details these conditions. This is the
part to derive from the physical integration, and it remains open.
In particular, the proof gives no inference from cutoff bounds for
one fixed word to simultaneous control over words.

### What an existential representation does not settle

The DAG authors' [one-point example](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1766#issuecomment-8204937029)
shows in Lean that unrestricted existence of a `Representation`
at the relevant quantifiers is equivalent to the numerator estimate.
The example makes the entire integral one term and gives it a
scalar account. This is a useful test of how to read the implication.
Here `CellSources` exposes the individual charges, tree and actions,
but still quantifies over input data. We do **not** claim that
existence of such data by itself is a strictly simpler open problem.
The [B7 source work](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1766#issuecomment-8205084631)
is fixing the physical arrays and contractions separately. To apply
the calculation, instantiate it on those arrays and derive the
identity and the estimates for those fixed objects separately.

### Division

With these data `cell_numerator` gives the actual
[`FilledNumerator D u`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ffb7d482ae52bc77835bf53b5a1546620e3ee6ff/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L788-L791).
For the divided result use [`VacuumLower u`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ffb7d482ae52bc77835bf53b5a1546620e3ee6ff/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L777-L779)
with the **same** $u$. If its constant is $C$ and the side of a cell is
$\ell=2m a_0$, the extra factor in the base is at most
$\exp(|C|\ell^4)$. This division and its proof are due to the
upstream DAG authors. We do not claim a proof of the lower bound for
the scalar from the block integration.

If an independent vacuum comparison uses $v$ in place of $u$, it
suffices to prove, eventually at the same two stages,
$u(i,N)-v(i,N)\le E\,\mathrm{side}(i)^4$ with $E$ independent
of the stages. Indeed
$u-(C+E)\,\mathrm{side}^4\le v-C\,\mathrm{side}^4$,
so the lower bound with $v,C$ gives the required one with $u,C+E$
by monotonicity of the exponential. One needs only this direction.
We have no such comparison for an unverified physical scalar.

## The half-spacing shift

For the source count in [Limits §3](../overlap_adjoint_20261205/overlap_schedule_limits_dec26.md#3-a-bound-independent-of-the-number-of-groups)
one may keep the walls of the DAG. In particular one does not need
$\delta>a_0/2$. Keep a mark assigned to its original cell. If a
shell of radius $\ell R(1+n)$ about an arbitrary point $z$ meets a
lifted cell of index $j$ on one axis, then

$$
 \left\lfloor z/\ell\right\rfloor-R(1+n)-1
 \ \le j \le\
 \left\lfloor z/\ell\right\rfloor+R(1+n).
$$

[The integer calculation](FilledWalls.lean) includes both endpoints.
The origin does not have to lie on the lattice. Subtract the lower
endpoint to get a coordinate in `Fin ((2*R+2)*(1+n))`. Use all four
coordinates, the group and the subset. This is exactly the
[box code](FilledBoxes.lean) needed for the number of possible first
sources. [The injection](FilledOrigin.lean) requires that the cell,
group and subset determine the candidate. It does not require the
test support to stay on one side of an auxiliary wall.

[Periodic copies](FilledPeriodic.lean) may be chosen separately for
each candidate. Two equal lifted coordinates have equal representatives
in $[-H,H)$, since they differ by a multiple of $2H$ before lifting.
Thus the count charges a source only once. If the localization radius
is $C(1+n)$ take $R\ge C/\ell$ integral, rounding up any fixed
thickening in the same way. The result is uniform over a translation
of the root, including $a_0/2$.

This argument addresses the counting question for ordinary field words.
It does not move an actual reflection plane, prove covariance of a
subtraction, or transfer an estimate for auxiliary observations tied to
a particular boundary. Nor does it by itself prove a uniform individual
charge if the proof of that charge uses a wall. [Finite controls](check_origins.py)
include supports which straddle the shifted wall.

[Scope](README.md) · [Inputs](bridge.md) · [Verification](replay.md)
