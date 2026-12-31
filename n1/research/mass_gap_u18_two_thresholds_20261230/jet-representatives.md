# A symmetric choice of representatives

[Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap · U1.U12, U13, U18

The [all-weight contact formula](grouped-derivatives.md) asks for
a particular support condition on the ordinary polynomials. Is it
possible to impose this restriction without losing any classical
fields, breaking lattice symmetries or moving the plus insertion?
[`Jets.adjust`](SectorGap/JetChoice.lean) gives a single linear
change on the coefficients which achieves all three objectives on
the original trajectory, before any limits are taken.

## Statements and quantifiers

Let $R$ be any `Renormalization` in the statement package. Write
$R_*$ for `adjust R`. For each period $i$, cutoff $N$, label $V$
and test derivative index $\gamma$, put
$P=R_{iN}(V)_\gamma$ and $Q=(R_*)_{iN}(V)_\gamma$.

| Quantity | What is proved |
|---|---|
| Classical polynomial | $P$ and $Q$ agree on all smooth gauge and gluino fields and for every exterior algebra size. No equations of motion are imposed. |
| Raw polynomial | $Q$ is gauge invariant and has [grouped support](SectorGap/BlockBridge.lean). Every input word contributes only at exactly its own weight. |
| Uniformity | The dimension bound and the original coefficient bound hold, with the same loss parameter. The finite constants can change. |
| Symmetries | The map commutes with color rotations, quarter turns, antilinear reflections and hence parity. `QuarterCovariant` and `TimeFlip` pass from $R$ to $R_*$. |
| Fixed coefficients | $Q=P$ for every already grouped input. This includes every input of weight at most eleven. The transformation is idempotent. |
| Selections | The operation commutes with both subsequence maps and with setting the trajectory mass to zero. |

[JetLabels](SectorGap/JetLabels.lean) also proves an assertion independent
of $R$. Every label of dimension at most $k/2$ has a grouped gauge-invariant
representative of dimension at most $k/2$ without a constant term.

## Why the classical quotient is unchanged

Simply sorting derivatives would remove a curvature term. For the
actual derivative and cross product, [JetDerivative](SectorGap/JetDerivative.lean)
proves

$$
D_\mu D_\nu v=D_\nu D_\mu v+F_{\mu\nu}\times v .
$$

The only regularity used for commuting the two ordinary derivatives is
smoothness. Apply the remaining prefix to this formula, distributing
it over the cross product by the covariant Leibniz rule. Each remainder
has a shorter gluino derivative string. A curvature adds four weight
units and replaces two derivatives of weight two each. Further derivatives
can land on either factor at no change of total weight.
[JetReorder](SectorGap/JetReorder.lean) combines induction on the length
with induction on the permutation. Sorting just the gluino strings
to $0,1,2,3$ gives a first representative.

It is important that all colors of a letter are chosen together.
The [color calculation](SectorGap/JetOrientation.lean) uses the trace
of three actual color basis matrices and the orthogonal adjoint rows.
The [free-algebra substitution](SectorGap/JetMap.lean) commutes with
the adjoint action and preserves the evaluation on all smooth fields.
The cross product is read with curvature on the left, with no exchange
of the raw factors. The specified axis order is used only for existence.

## Removing the preference for an axis order

Declare the distinct free words orthonormal. At one exact weight $k$,
write $B_k$ for the span of all grouped words and
$N_k=B_k\cap\mathrm{classicalZero}$. Given a homogeneous $P$, choose
$Q\in B_k$ with $P-Q$ classically zero and orthogonal to $N_k$.

Start with the representative above. Add the component of its residual
in $N_k$. The [finite dual argument](SectorGap/JetProjection.lean)
proves existence. The restriction of the Hermitian form to $N_k$
has no annihilator, so its conjugate-linear map onto the dual is
surjective. Two solutions differ by an element of $N_k$ orthogonal
to itself. They therefore coincide. [JetBest](SectorGap/JetBest.lean)
extends the solution on words to the whole algebra by linearity.
This lift has no multiplicativity requirement.

For any other $Q'\in B_k$ with the same classical value,
[JetMinimum](SectorGap/JetMinimum.lean) proves the exact identity

$$
\|P-Q'\|^2=\|P-Q\|^2+\|Q-Q'\|^2 .
$$

The norm here is the Euclidean norm of word coefficients through
weight $k$. This statement concerns neither a vacuum norm nor the
size of an interacting expectation.

Each symmetry preserves $B_k$, preserves classical zero and is
unitary or antiunitary in these word coordinates. The
[shape argument](SectorGap/JetShape.lean) carries the common
permutation for each pair through axis changes and reversal.
[JetTensor](SectorGap/JetTensor.lean) reduces the metric check to
the single-letter rows. [JetSpinRows](SectorGap/JetSpinRows.lean)
checks both spin matrices. [JetClassical](SectorGap/JetClassical.lean)
rotates the smooth gauge potential and gluinos in the evaluation
map. By [uniqueness](SectorGap/JetIsometry.lean), the lift commutes
with these symmetries, including the reversal in time reflection.
[JetRenSymmetry](SectorGap/JetRenSymmetry.lean) checks the test
indices and signs in the families. The coefficient estimate in
[JetRen](SectorGap/JetRen.lean) uses only the finite roster at fixed
weight and the absence of entries mixing weights.

## Exact finite observations

Two gluinos already use six weight units. Through weight eleven
there are at most two derivatives on the pair. Either ordering
of two axes is possible. [JetSmall](SectorGap/JetSmall.lean)
therefore proves that the change acts as the identity on the full
low subspace, including `plusRaw`.

* [JetLowData](SectorGap/JetLowData.lean) gives literal equality
  whenever $V\in\mathrm{Label.dim}(k)$ and $k\le11+2|\gamma|$.
  For all words of labels of weight at most eleven, the original
  and changed ordinary correlations are equal at every finite size.
  With three or more sites per axis they also equal the corrected
  ordered correlations.
* [JetMagnetic](SectorGap/JetMagnetic.lean) keeps the original box,
  spacing, bare coupling, profiles and positive scalar on the other
  torus. All such low words agree there too. The magnetic plus pair
  and its short moment test agree exactly, with the subtraction
  still taken from the ordinary torus at zero mass.
* At arbitrary weights [`Reduction.equality`](SectorGap/JetRen.lean)
  compares $R_*$ to its ordered transform. Fix a period and any finite
  set of labels. At every sufficiently fine cutoff it applies to
  all words in these labels with arbitrary test functions.

## What the application requires

[`conditional_of_jets`](SectorGap/Application.lean) uses the same
[rational windows](ratio-windows.md), cut, selections and outcome.
Start with an ordinary input $R$ having the two lattice symmetries and
the literal plus normalization. [`LiftSetup`](SectorGap/JetProgramme.lean)
fixes the chosen programme to $P.R=R_*$. The grouped support test
and the full contact comparison follow. Supply the remaining
large-torus, periodic, matching and continuum estimates on these
chosen maps. In particular the new programme needs a limit map
on `Selection R_*`. No map between the two sets of selections
is inferred.

Equality on smooth fields does not imply equality on link
configurations. The comparison at higher weights starts with the
changed scheme. There is no general assertion that the original
and changed interacting Schwinger functions agree. Proving the
uniform estimates for the selected scheme remains an open input.

[check_jets.py](check_jets.py) tests the remainder independently
on integer Taylor derivatives for all strings of length up to six
and three longer strings. It checks two oriented color frames.
Of 5,464 strings, 5,254 distinguish naive sorting. All 24 tested
three-step descents distinguish omission of the differentiated
curvature. A separate test checks 7,225 pairs and includes the cycle
$01,12,20$ with a common order for each pair but none for all three.
