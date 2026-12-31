# Prescribing just the independent fields

The classical result has a useful consequence for choosing one
field map in all engineering dimensions.

## The domain of the data

At step $n$ write $C_n=E_{n+1}+d(E_n^4)$ and choose a projection
$q_n$ onto the covered subspace as in the
[extension procedure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/extension.md). It fixes $C_n$ and
respects parity and all four reflections. One may arrange it to
commute with the projection onto pure gauge fields as well by
[the aligned choice](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Prescriptions.lean#L73).
The fresh part in [`fresh`](Data.lean#L27) is
$$
 B_n=E_{n+2}\cap\ker q_n,\qquad E_{n+2}=C_n\oplus B_n .
$$
The data [`Samples`](Data.lean#L30) are just complex linear assignments $T_n$ on
$B_n$. Their values are coefficient families indexed by period,
cutoff and a finite derivative list. No value on a derivative of
an older column needs to be supplied.

The three requirements [`LocalData`](Data.lean#L34) on these assignments are
the original [power and profile bounds](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/profiles.md) at
level $n+2$, reflection covariance and fermion parity covariance.
The last two are stated on pairs in the fresh subspace. The
reflection convention includes the conjugation and directional
signs of the original problem.

## Extension and uniqueness

Write $S_i$ for negative ordered insertion of the corresponding
lattice axis in the test derivative profile. We want a single
admissible, covariant map $T$ such that
$$
 T|_{B_n}=T_n,\qquad T(D_i V)=S_i T(V)
$$
for every level, label and direction. These are [`Agrees`](Data.lean#L39)
and [`Fulfils`](Data.lean#L42). Their restriction immediately gives the three
requirements by [`necessary`](Data.lean#L45).

Conversely, [`fresh_project`](Data.lean#L52) constructs an equivariant projection
from all labels onto $B_n$. First project to $E_{n+2}$, then apply
$1-q_n$. This kills $E_{n+1}$ and fixes $B_n$. Composing $T_n$ with
this projection constructs a seed on the whole space by [`local_seed`](Data.lean#L79).
The bounds below $n+2$ are automatic by vanishing, and higher
bounds follow by raising the allowed level. [`local_matches`](Data.lean#L98)
identifies the seed condition with agreement on $B_n$.

For $V\in E_{n+1}$ and $U\in E_n^4$ the rule on $C_n$ must be
$$
 T(V+dU)=T(V)+\sum_i S_i T(U_i).
$$
It is single-valued by [vanishing of the obstruction](relations.md).
The [recursion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Recursion.lean) supplies the extension and
its uniqueness. [`complete_seeds`](Exactness.lean#L62) uses the theorem for seeds on
the ambient space. [`solve`](Data.lean#L110) and [`solve_iff`](Data.lean#L120) give the equivalence
for the smaller data, including all filtration bounds. The choices
of linear complements are allowed to be noncomputable.

## All labels can be read back

One possible normalization places a representative $P$ of each
new input in the empty derivative profile with zero elsewhere.
The [covariant seed construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/recovery.md) and
[`normalize`](Exactness.lean#L73) provide this choice linearly and simultaneously.
The normalization [`Normalized`](Exactness.lean#L67) is imposed only on fresh columns.

Take any linear map $b$ returning the class of a raw polynomial
whenever that class is a label. Such a map exists by
[projection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Recovery.lean#L41). At fixed period and cutoff
decode the table $c$ by the finite sum
$$
 \mathcal D_b c=\sum_\gamma (-1)^{|\gamma|}
 \partial_{\gamma_1}\cdots\partial_{\gamma_{|\gamma|}} b(c_\gamma),
$$
where the partials use lattice numbering. Negative insertion
then becomes the classical total derivative. The error
$\mathcal D_b T-1$ commutes with all derivatives and vanishes
on $B_n$ by [`Normalized.initial`](Exactness.lean#L82). Induction through $C_n$ and
$B_n$ gives [`Normalized.collapse_eq`](Exactness.lean#L88). Hence
[`Normalized.recover`](Exactness.lean#L99) and [`Normalized.injective`](Exactness.lean#L104) recover all
labels at each period and cutoff, including arbitrary mixtures of
pure gauge and positive gluino degree.

The recovered class is read from the raw coefficients. Evaluation
as a lattice observable, integration against the Majorana measure
and passage to a limit can each discard information.
