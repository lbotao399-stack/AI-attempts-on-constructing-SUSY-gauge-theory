# Exact insertion at finite cutoff

The family $T(V)$ has entries $T(V)_{i,N,\gamma}$, where $\gamma$
is a list of axes in lattice numbering. A term multiplies a
polynomial smeared against the corresponding derivative of the
test function. All equations here hold at fixed $i,N$.

## Why use ordered insertion

Appending an axis represents one more derivative, but two
appends in opposite orders need not give equal coefficient
tables. Sorting the entire old list would also identify distinct
old entries. Instead define $I_\mu$ by inserting $\mu-1$ before
the first entry greater than or equal to it, or at the end if
there is no such entry. Do not change the remaining suffix.

* Deleting the first occurrence of the inserted value recovers
  the input. This proves injectivity in [`put`](Profiles.lean#L26).
* For two different axes compare both with the first old entry.
  If both are larger, recurse on the tail. If exactly one is
  larger, only that one continues into the tail. If both are
  smaller or equal, they occupy the front in sorted order.
  [`ordered_comm`](Profiles.lean#L31) and [`put_comm`](Profiles.lean#L45) include equal axes and the
  empty list.
* [`put_perm`](Profiles.lean#L48) gives the permutation to the appended list.
  Smooth test derivatives commute, so [`profile_perm`](Profiles.lean#L52) and
  [`profile_put`](Profiles.lean#L57) identify the profiles.

For instance, inserting Euclidean axis 2 into $[3,0,2]$ gives
$[1,3,0,2]$. The order of the original three entries is intact.
An old word need never have been sorted.

Push the coefficient table along this injection by zero extension
off its range. The formulas [`push_at`](Profiles.lean#L77) and [`push_miss`](Profiles.lean#L80) determine
every entry. Set $S_\mu=-\operatorname{push}_\mu$ as in [`S`](Profiles.lean#L91).
Then [`S_comm`](Profiles.lean#L93) and [`S_injective`](Profiles.lean#L97) hold on the entire space of
tables.

## Cost and symmetry

Write $h(l)$ for twice the dimension of the raw word $l$. The
coefficient of $l$ at list $\gamma$ in a table allowed at level $n$
has a bound, for every $\epsilon>0$, of the form
$$
 C_{\epsilon,l,\gamma}\,a_N^{-\epsilon-(n-2|\gamma|-h(l))/2}.
$$
The constant is independent of $i,N$. The polynomial entry itself
must lie in the invariant subspace at level $n-2|\gamma|$, with
natural-number subtraction. Increasing $n$ by two and the list
length by one preserves both constraints. The proof uses
[`put_length`](Profiles.lean#L114), [`push_good`](Profiles.lean#L117) and [`S_good`](Profiles.lean#L139). The parity
operator does not change, and the reflected list picks up one
directional sign by [`sign_put`](Profiles.lean#L143), [`S_par`](Profiles.lean#L166) and [`S_refl`](Profiles.lean#L169).

## What is proved about products

The exact rule [`Compatible`](Products.lean#L31) is
$$
 T(D_\mu V)=S_\mu T(V).
$$
It is an equality of tables, including zero entries. Reindexing
the finite sum gives [`push_smear`](Products.lean#L34). Consequently the uncentered
insertion is the negative of that of $V$ against the differentiated
test by [`Compatible.smear`](Products.lean#L48). The defining mean subtraction is
linear. In each convention use that convention's own mean, obtaining
[`Compatible.ordinary`](Products.lean#L55) and [`Compatible.ordered`](Products.lean#L65).

In a word of any finite length choose a slot $j$. Both
[`Compatible.ordinary_words`](Products.lean#L91) and [`Compatible.ordered_words`](Products.lean#L78)
give exactly
$$
 C(\ldots,D_\mu V(f_j),\ldots)
 =-C(\ldots,V(\partial_\mu f_j),\ldots).
$$
The other entries stay fixed. In the ordinary identity their
tables may be arbitrary. There is no motion of an odd factor
across a neighbor, no omission of contacts and no distance
assumption. Iteration applies independently at any list of slots.

In particular the difference used by the separated insertion
criterion vanishes identically on the selected lattices. This
proves [`Compatible.rule`](Products.lean#L104) before taking a limit.
[`Compatible.goal`](Products.lean#L114) then uses the earlier
[passage to the point clause](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/06da70a5abe5318a3e86b43abfe54c377e56151b/n1/research/mass_gap_u05_derivative_fields_20261231/Leaves.lean#L45-L50).
The smooth separated-word realization is needed for that last
interpretation. This argument does not estimate any correlation
function on its own.
