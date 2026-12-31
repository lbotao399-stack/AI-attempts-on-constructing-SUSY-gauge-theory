# Positivity on arbitrary labels

At fixed period the [face input](PositiveLimit.lean) requires
conventions, covariance, the specified label reflection and,
eventually in the period, the polynomial floor together with the
[full signed test](Coordinate.lean). A pairwise test does not in
general imply a positive semidefinite matrix of arbitrary size.
Here the signed test is imposed separately for each finite family
of strict words in the generating labels.

## Why the reduction carries two rows

Fix the period $i$ and axis $\mu$. Write
$$
 H_N(u,v)=\mathrm{corrAO}_{iN}(\Theta_\mu u\,v)
$$
with the actual mass and exact means. A general label is a
finite linear combination of generators, but the left and right
insertions have different conjugation rules. One must not use
Hermiticity of this finite matrix as an input. Define the
[paired evaluations](Kernels.lean)
$$
 R(w)=\left((H_N(z,w))_{N,z},
             (\overline{H_N(w,z)})_{N,z}\right).
$$
The second conjugation makes the dependence on an individual
label linear in both components. [Insertion](Insertion.lean)
and [reflection](ReflectionRow.lean) prove these rules including
the subtracted means.

If $\sum_j a_j R(w_j)=\sum_j b_j R(u_j)$, use the first equality
in the right slot and the second equality in the left slot.
[match_quadratic](Matching.lean) proves, for every $N$,
$$
 \sum_{j,k}\bar a_j a_k H_N(w_j,w_k)
 = \sum_{j,k}\bar b_j b_k H_N(u_j,u_k).
$$
The replacement is simultaneous in every cutoff and every
partner word. A representation depending on $N$ would be
insufficient for an eventual estimate for fixed $b,u$.

[Finite spans](Spanning.lean), [relabeling](Relabel.lean) and
[generation](Generate.lean) replace one slot at a time without
altering supports. The resulting family can have more terms
than the original family. [WholePeriod](WholePeriod.lean)
gives the estimate for all labels, on a common period tail.
The script [check_rows.py](check_rows.py) gives a two-dimensional
failure of the one-sided version.

## Two limits

[Upper](Upper.lean) permits arbitrary mutually disjoint compact
supports strictly above the plane. A [common margin](StrictDomain.lean)
works for a fixed finite family at all sufficiently large
periods. Every reflected pair is separated, even if supports
of words from different family members overlap on the original
half. The two limits of a fixed entry therefore exist on the
common selection. The [closed cone](TwoPass.lean) gives
[positive semidefiniteness](OuterPositive.lean) of the limiting
matrix on every axis. No diagonal extraction over an uncountable
set of coefficient vectors is needed.

If an ordinary selection is already given, [Beside](Beside.lean)
only compares the time pairs used by that selection. It need
not identify all off-diagonal readings. With the indicated
[adjoint convention](Adjoint.lean), [TimeGram.exact](TimePositive.lean)
writes the full complex quadratic as a nonnegative real. The
label involution is checked separately. The remaining clauses
in the field reflection definition include reality on arbitrary
ordered words, a large-time bound and stability of the null
space. They are outside this package's claim.
