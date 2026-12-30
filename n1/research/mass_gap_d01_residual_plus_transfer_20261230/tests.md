# Six physical readings suffice

Fix a programme $P$ and its Euclidean data $E$. Assume
[`FreeLimit P E`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L231-L238).
[`fixed_six`](Criteria.lean) has the following order of
quantifiers.

* Choose once a function sending **each** ordinary
  selection $s$ to a set $I_s$ of six probes. A probe
  $j=(W_j,f_j,g_j)$ has time-ordered test functions,
  with $W_j$ in the first position.
* For any notes $D$ and any auxiliary data $X$ satisfying
  `BoundsLeaves P.R D` and `OneMap.Renorm X D`, the
  following are equivalent.
  1. [`MassZero X`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Xi.lean#L96-L111), including both
     the ordinary words and the assertion for every witness
     of [`PlusInA`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean#L314-L319).
  2. For every $s$ and $j\in I_s$,
     $b^0_{iN,j}-b^A_{iN,j}$ is `Tiny`. Here
     $b^\sigma_{iN,j}$ is the expectation of the field
     $W_j(f_j)$ followed by the **centered bare** plus
     insertion at $g_j$ multiplied by $Z_{iN}$, using
     the corresponding law and renormalization at
     $\sigma=0,A$. The indices mean $s.p(i),s.c(N)$.

These are six complex tests **per selection**. No common
set of profiles for all limits, computable choice of
probes, or uniform conditioning constant is asserted.
All bare expectations use the actual normalization on
each side. [Source](Source.lean) and
[BarePairs](BarePairs.lean) give the formulas.

## Which limits enter

Write $t=(i,N)$. Eventual membership for `stages` means
“for all sufficiently large $i$, for all sufficiently
large $N$ depending on $i$”. Convergence to zero on
this filter means [`Tiny`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/XiSymmetry.lean#L246).
An error tolerance is fixed *before* both thresholds.
[`IterLim`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean#L295-L296) is stronger.
It gives a cutoff limit on each late row and a limit
of those row limits. [Testing](Testing.lean) proves the
implication used here. We never infer row limits just
from `Tiny`.

For a fixed selection the ordered readings of a *fixed*
last label $V$ at positive residual mass converge to

$$
 \ell_j(V)=s.S(2;\ W_j,V;\ f_j,g_j).
$$

These functionals are linear by passage from the finite
cutoff slot. [Ordinary comparison](scalar.md) gives the
same limit at zero. For general separated words used
later the proof only needs bounded positive readings
and small ordinary differences. In
[ReadingBounds](ReadingBounds.lean) and
[Criteria](Criteria.lean) these follow from the stated
bounds and common choice. Those hypotheses carry
substantial physical content.

## Choosing the probes

Let $K$ be the intersection of the kernels of *all*
$\ell_j$. In [Separation](Separation.lean) use as first
labels the starred images of the rescaled labels in
`FreeLimit`. The reflected scaled profiles are ordered
against the positive-time ones. For each scale the sum
of readings vanishes on the preimage of $K$ under that
scale's linear map. The limiting form has diagonal
kernel contained in `freeNull`. Applying the pinned
[`rank_dim`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L498) gives

$$
 \dim(K\cap T)\le\dim(\mathrm{freeNull}\cap T)=0,
 \qquad T=\mathrm{Label.dim}\ 6.
$$

The last step is [algebraic](labels.md). This proof
allows the scale maps to vary. It does not identify a
fixed vector in all their preimages. Choose readings
one at a time to lower the kernel dimension until it
is zero. This takes at most six steps
([FiniteTests](FiniteTests.lean)). Conversely an
injective linear map from $T$ to the space of readings
needs at least six scalar coordinates
([Roster](Roster.lean)). This lower bound concerns
detection of arbitrary vectors in $T$.

## Recovering just one preimage

Use [the leading maps](DegreeThree.lean)
$L_t^\sigma:T\to T$ and the common target
$w_t=Z_t\,\mathrm{plusName}$. Write $A^\sigma_{tj}(v)$
for the renormalized reading with last label $v\in T$.
The two finite-cutoff implications are exact,

$$
 L_t^\sigma v=0\ \Longrightarrow\ A^\sigma_{tj}(v)=0,
 \qquad
 L_t^\sigma v=w_t\ \Longrightarrow\
 A^\sigma_{tj}(v)=b^\sigma_{tj}.
$$

They follow from the ordered quotient and exact centering
in [Front](Front.lean) and [BarePairs](BarePairs.lean).
In particular we do not estimate a change of basis by
the norm of its inverse.

Here is the compactness argument of
[Probes](Probes.lean) and [Solve](Solve.lean).
Whenever each $b_{tj}$ is eventually bounded, for
some $B>0$ eventually every unit coordinate vector $v$
has some $j$ with $|b_{tj}|<B|A_{tj}(v)|$. For each
point of the sphere choose a nonvanishing limiting
reading. Continuity in the vector and convergence on
a basis give a lower bound in a neighborhood, jointly
for late $t$. Use compactness for one threshold and
one $B$. This excludes a nonzero kernel of $L_t$.
In finite dimension the map is now bijective.
Normalizing an exact solution of $L_t x_t=w_t$ gives
$\|x_t\|\le B$. When the bare readings converge, each
cluster point of the solutions realizes those limiting
readings. Separation gives uniqueness and convergence.
See [Coordinates](Coordinates.lean),
[Resolve](Resolve.lean) and [Recover](Recover.lean).
In particular neither an a priori bound on $Z_t$ nor
a bound on arbitrary inverse images was used.

## Both implications

The [positive-mass normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Prescriptions.lean#L88-L90)
in `OneMap.Renorm` supplies a single nonzero $c$ for
which the positive bare readings converge to
$\ell_j(c\,\mathrm{plusName})$. The six comparisons
give the same limits for the zero-mass bare readings.
[BothSides](BothSides.lean) applies recovery to both
systems. The two exact solutions converge to the same
vector $c\,\mathrm{plusName}$ in coordinates.

For an arbitrary separated word with a first slot,
write $F_t,G_t$ for its renormalized readings at zero
and positive mass respectively. If $x_t,z_t$ are
solutions at zero and positive mass, the bare difference is

$$
 (F_t-G_t)x_t+G_t(x_t-z_t).
$$

Expand in a fixed basis. The first term vanishes by
ordinary comparison and boundedness of $x_t$. The
second vanishes by the fixed-reading bounds and
$x_t-z_t\to0$. This is [Near](Near.lean) and
[Joint](Joint.lean). Add the positive witness error
and subtract the ordinary comparison for **that same**
witness to obtain `PlusIn0`.

Conversely [Witness](Witness.lean) gives a positive
witness from `CarriesPlus`. Apply `MassZero` to it and
to the corresponding ordinary pair. Exchanging the
centered bare bilinear with the other field costs no
sign because the insertion is even. The exchange here
is under the expectation, proved at both masses.
[PairTest](PairTest.lean) thus obtains the comparison
for every ordered probe.

[Equivalence](Equivalence.lean) records alternate
criteria. Under the same assumptions one may check
convergence of both solutions to the named direction,
or just eventual exact solutions with one bounded
and their difference tending to zero. The latter
suffices in the displayed decomposition, even without
knowing their individual limits.
