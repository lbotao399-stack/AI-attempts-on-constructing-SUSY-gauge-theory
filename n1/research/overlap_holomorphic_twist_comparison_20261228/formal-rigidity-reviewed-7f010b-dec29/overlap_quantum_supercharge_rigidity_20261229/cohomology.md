# Which SU(2) operators survive the complete charge

This applies the charge of [action.md](action.md) to all gauge-invariant words of low weight and counts the classes that remain. It is a check of the formula and of known results, not a new classification.

## Setting

Words are built from `∂^a b` and `∂^a c`, without undifferentiated ghosts, and are SU(2) invariant. The bidegree

    ∂_1^{a_1}∂_2^{a_2} b ↦ (1+a_1, 1+a_2),        ∂_1^{a_1}∂_2^{a_2} c ↦ (a_1, a_2)

is conserved by every `Q_n` and by `X'`, because each loop trades one `b` for one `∂_1` and one `∂_2`. So the complex splits into finite pieces, and in bidegree `(w_1,w_2)` only `Q_0, …, Q_{min(w_1,w_2)}` act.
For `α ≠ 0` the rescaling `b → b/α` removes the coupling, so the counts below hold for every nonzero value of `α`.

The alternating sum over ghost numbers does not depend on the charge. It is the coefficient of the perturbative index, for which Budzik, Gaiotto, Kulp, Williams, Wu and Yu,
[arXiv:2306.01039v2](https://arxiv.org/html/2306.01039v2), (146), give the closed form

    Σ_{ℓ≥0} (pq)^{ℓ(ℓ+1)/2} = 1 + pq + p³q³ + p⁶q⁶ + … .                                                    (1)

## Result

Dimension of the cohomology in ghost number 0, 1, 2, …:

| Bidegree | invariant words | tree charge | complete charge |
|---|---|---|---|
| (1,1) | 0 0 1 | 0 0 1 | **0 0 1** |
| (2,1) | 0 1 2 1 | 0 1 1 0 | 0 |
| (3,1) | 0 2 4 2 0 | 0 1 1 0 0 | 0 |
| (2,2) | 1 3 4 3 1 | 1 2 1 0 0 | 0 |
| (3,2) | 1 5 9 7 2 0 | 1 2 1 0 0 0 | 0 |
| (4,2) | 2 8 14 15 9 2 | 1 2 1 1 1 0 | 0 |
| (5,2) | 2 11 25 30 20 7 1 | 1 2 2 2 1 0 0 | 0 |
| (3,3) | 2 10 20 18 9 3 1 | 1 2 2 1 1 0 0 | **0 0 1 0 0 0 0** |
| (4,3) | 3 17 37 43 30 12 2 | 1 3 4 4 2 0 0 | 0 |
| (5,3) | 4 27 67 89 74 37 8 0 | 1 4 7 7 3 0 0 0 | 0 |
| (4,4) | 7 32 74 107 93 43 8 0 | 2 5 8 9 4 0 0 0 | 0 |
| (6,3) | 6 40 110 171 163 91 25 2 | 1 5 10 10 4 0 0 0 | 0 |
| (5,4) | 9 55 149 232 220 122 34 3 | 2 8 15 14 5 0 0 0 | 0 |
| (6,4) | 15 89 259 456 487 302 101 16 1 | 3 11 20 20 8 0 0 0 0 | 0 |
| (5,5) | 15 104 308 517 542 349 122 18 1 | 3 13 25 22 8 1 0 0 0 | **0 0 1 0 0 1 0 0 0** |

`(4,1)` and `(5,1)` are also zero for the complete charge. The class at `(1,1)` is `ε^{ij} κ(∂_i c, ∂_j c)`, the gaugino bilinear. The class at `(3,3)` also has two ghosts.

At `(5,5)` the index is zero but two classes remain, with two and with five ghosts. This is the pair found on the one-loop page in the cited paper, there called `C_4` and `B_{1,2}∂_2C_0∂_1²C_0`. The complete charge does not
remove it. So for the complete charge the surviving operators are more than the index counts, and the first excess is at `(5,5)`.

Three remarks.

* **Comparison.** The cited paper computes the one-loop page for SU(2) up to `w_1+w_2 = 14`. Its classes up to `w_1+w_2 = 10` are the four in the table. It argues from the sparseness of the result that higher loops change nothing. Here no page is
  used: the rank is that of the whole charge with all its loops. The two agree in the common range.
* **Higher loops are needed for the complex itself.** On invariants of bidegree `(5,2)` the square of `d_0+d_1` has rank 5. In bidegree `(4,3)` it has rank 9, and the square of `d_0+d_1+d_2` still has rank 1. With all loops the square is zero. So
  a charge truncated at one loop cannot be nilpotent on these operators, and the missing terms are the ones listed in [action.md](action.md).
* **The excluded term.** With `α ≠ 0` and `β = 5` the counts are those of the complete charge in every bidegree tested. So counting classes does not separate `X'` from the triangle for generic values. At `αC_A/2 + β = 0` the pair `O` stays closed
  and the tree classes of `(2,2)` and `(3,2)` all return, and for `α = 0` extra classes remain at `(4,2)` and `(3,3)`. The values of the charge on `(b·b)²`, or the condition on separated products, are what fixes `β`, see [lattice.md](lattice.md).

These are statements about the formal complex. For the lattice theory they need the dictionary discussed in [lattice.md](lattice.md). They are perturbative as well: the cited paper expects instantons to remove all classes except `1` and the gaugino bilinear.

## Method

The rank of an equivariant map on the SU(2) invariants equals its rank on words of charge 0 minus its rank on words of charge 1. [check_cohomology.py](check_cohomology.py) computes these ranks by sparse elimination modulo `2^31 - 19`. A rank modulo a prime can
only be smaller than the rational rank, so where the complete charge has the minimum allowed by (1) the result also holds over the rationals. The tree counts and the pair at `(5,5)` could in principle be too large for an unlucky prime. For the pair the agreement with the cited paper speaks against that.
The script writes the charge in a weight basis with its own code and compares it with `fans.py` of [#1437](../overlap_bf_quadratic_jets_20261229/fans.md) on random words.
