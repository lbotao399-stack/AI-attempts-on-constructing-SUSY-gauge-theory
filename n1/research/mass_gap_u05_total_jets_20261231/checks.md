# Small exact checks

[check_profiles.py](check_profiles.py) runs with Python's standard
library. It uses integers, multiplicities and exact fractions.
Run `python3 -I -B -Werror check_profiles.py`.

| Test | Cases on 31 December 2026 | What is checked |
|---|---:|---|
| Insertion and erasure | 21,844 | Every list of length at most six on four axes, including empty lists |
| Two insertions | 87,376 | Equality of lists in both orders |
| Lowering commutators | 8,192 | Three letters, all eight species patterns, repeated derivative positions, all 16 axis pairs |
| Normally ordered derivatives | 770 | All four-variable monomials through total degree three with charges 0 through 4, through depth one greater than degree |
| Decoding three derivatives | 5,184 | Monomials with each exponent at most two, all ordered triples of axes |

Of the insertion outputs, 21,004 remain unsorted. This exercises
the part of [`put_comm`](Profiles.lean#L45) where one cannot argue by uniqueness
of a sorted permutation. In the last test 1,224 examples detect a
missing minus sign. The zero derivatives in the other cases
explain why sign checks on only a few monomials can miss a bug.

Two details make these tests sensitive to errors.

* The raw model keeps words and derivative lists in their original
  order. For a one-letter word, prefixing 0 then 1 produces a
  different letter from prefixing 1 then 0. The check requires that
  difference. The proof of commutation on classical labels uses
  [`deriv_comm`](Derivatives.lean#L99) after descent.
* In the normally ordered model $D_j$ multiplies by $p_j$ and
  $K_j$ acts by $c\,\partial_{p_j}$. On a monomial of degree $d$,
  $A_r$ acts by $c^r d(d-1)\cdots(d-r+1)$. The program compares
  this with direct enumeration of the ordered derivative axes.
  It also checks the finite polynomial used in [`sift_level`](Contraction.lean#L111) at
  the allowed nonnegative counts.

The examples test indexing, order, coefficients and signs. The
unbounded quantifiers and the descent to the SU(2) quotient are
proved in Lean. The tests perform no simulation of the interacting
measure.
