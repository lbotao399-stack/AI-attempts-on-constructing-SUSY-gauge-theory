# Ordinary fields before any selection

This construction uses a submodule $A$ of the original lattice
[coefficient families](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/OneMap.lean#L22-L48).
Its null submodule $Z$ is exactly
[`OneMap.null tr A`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/SameLimit.lean#L123-L126).
The marked insertion must have
[iterated limit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean#L294-L296) zero for every separated
test tuple and every choice of spectators in $A$. In particular this
requires inner limits at all sufficiently large period indices.
A bound on bare coefficients alone gives no such conclusion.

## Differentiate before passing to the limit

The operator $v_\mu$ in [`vertical`](Vertical.lean#L86) negates a profile and appends
$\mu-1$ modulo four to every derivative list. This index follows
from [`profile`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L79-L81), which uses a right fold
and adds one to the stored direction. In particular
[`profile_snoc`](Vertical.lean#L31) gives exactly the test differentiated in direction
$\mu$. A list gains one entry. Replacing $n$ by $n+2$ leaves
$n-2|\gamma|$ unchanged in both the dimension test and the exponent
of the [coefficient bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/OneMap.lean#L156-L160).
The proof [`vertical_good`](Vertical.lean#L88) keeps the period uniformity of this bound.

The identity in [`vertical_field`](Vertical.lean#L108) includes the field's own mean.
For any slot, at **every** lattice and with arbitrary spectators,
[`vertical_corr`](Vertical.lean#L126) gives

$$
 C_{i,N}(F[j\gets v_\mu U], f)
 =-C_{i,N}(F[j\gets U], f[j\gets\partial_\mu f_j]).
$$

This is for the ordinary correlation. For separated tests,
[`vertical_null`](Vertical.lean#L138) therefore takes $Z$ to $Z$ provided the output
belongs to $A$. The other invariances used below follow from
[`Stable`](Gluing.lean#L36), closure of $A$ under the four vertical shifts,
fermion parity and the four coordinate reflections, together with
the DAG symmetry theorems.

For an ordinary schedule $R$ write $J(V)=\mathrm{fam}(R)(V)$.
If all $J(V)$ lie in $A$, the [`Tied`](Vertical.lean#L167) condition is

$$
 J(D_\mu V)-v_\mu J(V)\in Z\qquad\text{for all }V.
$$

Thus [`tied_insertion`](Vertical.lean#L187) gives the ordered derivative rule on **every**
selection whenever `Ordered.Near` compares the ordinary and ordered
correlations. This comparison is an explicit premise. The existing
[`near_of_ordered`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Fields/Glue3.lean#L165-L167)
obtains it from renormalization, contact, many-field and mass
comparison hypotheses in the small lattice input. The ordinary
identity by itself would leave the ordered contact error uncontrolled.

## Building one schedule and four operators

Suppose one has schedules $J_n$ tested through $E_n$. In addition to
stable $A$, admission and parity and reflection covariance modulo $Z$,
[`Levels`](Gluing.lean#L55) asks for two inclusions.

1. For $V\in E_n$, the later field $J_{n+1}(V)$ is represented by
   $J_n(W)$ modulo $Z$ for some $W\in E_n$.
2. For $V\in E_n$, the field $v_\mu J_n(V)$ is represented by
   $J_{n+2}(W)$ modulo $Z$ for some $W\in E_{n+2}$.

[`Levels.aligned`](Gluing.lean#L92) makes covariance exact by averaging. We use
symmetry-preserving projections and the existing `OneChoice.Steps.glue`
to assemble a single prescription, taking the new directions in each
successive level. [`Bands.covers`](Gluing.lean#L161) and [`Bands.tower`](Gluing.lean#L210) show that the
resulting spaces contain the original fields modulo $Z$ and are closed
under $v_\mu$ with level increase two. Applying [`filtered_lift`](Lifts.lean#L79) and
the signed average [`average`](Reflections.lean#L115) gives [`build_schedule`](Gluing.lean#L250).

The signs are part of the conclusion. By [`Axial`](Reflections.lean#L87), $D_\mu$ commutes
with fermion parity. Under reflection of lattice axis $a$ its sign
is negative exactly when $a=\mu-1$ modulo four. This uses the same
shift convention as [`snoc`](Vertical.lean#L28). The result does not supply full
rotation covariance.

## How dimensions can give both inclusions

For a fixed $n$, assume every $d_n+1$ admissible
`Good tr n` families in $A$ are dependent modulo $Z$ and that some
$d_n$ labels in $E_n$ give independent $J_n$ fields modulo $Z$.
These are [`Upper`](Saturation.lean#L40) and [`Lower`](Saturation.lean#L45). They apply even if $A$ is
infinite dimensional. An independent list of size $d_n$ must span
every such family by [`Upper.span`](Saturation.lean#L49), since otherwise it could be
extended. The first inclusion now follows by applying this at level
$n$ to $J_{n+1}(V)$. Apply it at level $n+2$ to $v_\mu J_n(V)$ for
the second. This proves [`Saturated.levels`](Saturation.lean#L108).

Use $d_n=$ [`freeSize`](Saturation.lean#L188) at each level. [`Complete`](ProfileTests.lean#L190) records exact
covariance, admission, representation of every admissible good
family at its own level, and the free dimension of the invisible
label space. The [period tests](periods.md) produce this conclusion
as well as [`Uniform`](Uniformity.lean#L54). The latter fixes $D_\mu$ before selecting
ordered fields, moves or smooth kernels.

## What follows from the upper bound alone

Even for an arbitrary admitted schedule, [`equations`](Saturation.lean#L259) needs only
the upper bound at each free size, the comparison `Near` and the
smooth separated words. The map into the ordinary quotient has rank
at most $d_n$. Its kernel maps into the selected null space by
[`invisible_le`](Saturation.lean#L242). Rank-nullity proves the field-equation inequality.

If the ordinary schedule is complete, [`retention_iff`](Survival.lean#L46) identifies
the one extra requirement for equality. The selected response must
keep a nonvanishing determinant at size $d_n$. Precisely then its
null space on $E_n$ equals the invisible space. The independent
period test alone permits further losses along a selection.
