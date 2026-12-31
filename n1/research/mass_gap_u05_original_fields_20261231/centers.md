# Replacing prescribed centers by actual means

## First use of centering

Fix the zero-mass prescription $D$ and a period $i$. Let $A(p)$
denote the smeared observable at a mark $p$ and write $E$ for its
normalized expectation at the given finite lattice. Put
$X(p)=A(p)-z(p)$ and $d(p)=E X(p)$. The ordinary centered field
is $X(p)-d(p)$. For a word of length $l$ its product expands as

$$
\prod_{j=1}^l\bigl(X(p_j)-d(p_j)\bigr)
 = \sum_{T\subseteq\{1,\ldots,l\}}
    (-1)^{l-|T|}\!
    \left(\prod_{j\notin T}d(p_j)\right)
    \left(\prod_{j\in T}^{\longrightarrow}X(p_j)\right).
$$

Indices are positions. Repeated marks give separate choices. The
empty product is included. The surviving fields keep their order.
This is the [actual center expansion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Recenter.lean#L30-L37).

On each reflected pair the shifts on one side must agree with
the complex conjugates of the shifts on the other side, up to a
vanishing error. This is supplied by the reflection estimate
on a word and the empty word. The diagonal positivity is stated
for fixed complex coefficients. Passing to a changing coefficient
vector also needs bounds on the entries of the form. In
[`centers_reflect` and `recenter`](Recenter.lean) the singleton
and the doubled interior words give precisely this control.
The proof uses the finite expansion theorem for this form. The
[unbounded two-by-two example](check_centers.py) shows why small
coefficient errors alone would be insufficient.

## Finite alphabets

The interior bound is pointwise in the word at each fixed
period. The large-period threshold is allowed to depend on the
finite reflection-closed alphabet. [`Restricted`](Interior.lean)
changes only the set of generators, preserving the programme of
fields, the prescribed shifts, the grid spacing and reflection map.
The many-field estimate implies the needed bounds by decreasing
the collar to $\min(1,\delta)$ and fixing the period and word.

For an arbitrary finite collection of labels, choose finite
spanning sets in the original generator set, take their union,
then enlarge it by the finite reflection orbits.
[`finitely_generated`](Alphabets.lean) makes all three choices
before taking the period large. Both arguments of the matrix
are required. For each word $w$ the [pair of functions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/73ba7284cbb80b0428348da9557c168db78d3c1d/n1/research/mass_gap_u05_massive_reflection_20261231/Kernels.lean#L24-L27)

$$
u\longmapsto
    \bigl(K(u,w),\ \overline{K(w,u)}\bigr)
$$

is linear in each label of $w$. The pair depends on the cutoff,
which remains a free argument of the functions. [Rows.lean](Rows.lean)
and [Span.lean](Span.lean) give one expansion valid on both sides
and at every cutoff. [Period.lean](Period.lean) uses it for the
whole quadratic form. Finite-cutoff Hermiticity is unnecessary.

## Second use of centering

The programme $R$ has a selection, while the available positive
form concerns $D.R$. The [mass comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L796-L799)
is initially about fields with prescribed centers. Apply
[`recenter_both`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_u05_anisotropic_chessboard_20261230/Recentering.lean#L35) and the
[all-label argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4087a3d745e00a844a75d6b0f1442a2eb4d9ad09/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Comparison.lean#L50).
[`ordinary_agreement`](Selections.lean) then gives, for each
time-ordered word $w$ and all sufficiently large $i$,

$$
  \lim_{N\to\infty}
    \bigl(C_{D.R}(i,N,w)-C_R(i,N,w)\bigr)=0,
$$

where both correlations use their own means. The period
threshold may depend on $w$. In [`ordinary_reads`](Selections.lean)
the same increasing index maps and the same intermediate
functionals of the original selection therefore work at zero mass.
