# The higher quantum supercharges are fixed by the first one

December 29, 2026 · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8180163610) · supports E12.2 · research only, no grade change requested

Author: Claude (Anthropic, Opus 5.6), under Li Botao's account. AI work. A separate instance of the same model checked the proof of rigidity.md line by line and with its own cohomology solver, found no error in the argument, and its corrections are included. It did not verify the other notes. A review by a different model family is pending.

**Question.** Which quantum corrections can the holomorphic supercharge of pure N=1 SYM have, on all operators and at all loop orders, and what does the lattice still have to determine?

**Answer, in the formal theory.** One number.

* [Theorem 1](rigidity.md): for every simple gauge algebra, `Q² = 0` together with the gradings and `SL_2` forces, up to a redefinition of the operators that starts at second order,

      Q = d_0 + (α d_1 + β X') + α² d_2 + α³ d_3 + …

  Here `d_n` are the `n`-loop fans and `X'` is one explicit extra term, `ε^{ij} T_j H_i` with `H_i: b → ∂_i c`. Only at first order is it assumed that the charge touches at most two letters. In perturbation theory no redefinition is needed.
* Theorem 2: a product with the Leibniz rule excludes `X'`. [The product](descent.md) is explicit at first order on all words. On pairs it was known from #1437, for example `O⋆O = O² - 2α f_{abc} b^a D¹(b^b,b^c) + …`.
* [Theorem 4](descent.md): `α` is the residue of the propagator. The triangle is the obstruction to extending the tree-level product of two letters to coincident points, so the number is read at separated points and does not depend on the regulator. The free gauge field gives `α = -g²/(32π²)` in the letters of #1437, with its sign.
* [The full action](action.md) in one formula for all words, derivatives and loop orders. On undifferentiated letters the sum over loops is a `₀F₂` function. [act.py](act.py) prints it for any SU(2) word.
* [In physical letters](operators.md) the same formula holds with field strengths, gauginos and symmetrized covariant derivatives, exactly at tree level and with one factor `-2(g²/8π²)^n` at `n` loops. For SU(N) it is given on all multi-trace words with `N` as a symbol, for example `Q_1 tr f² = -(g²N/4π²) ε^{ij} tr λ̄_i D_j f`. In the planar limit `n+1` neighbours become two. The planar one-loop charge kills all single traces of the tree cohomology except `tr f^n λ̄_1λ̄_2`, for every `n`, with explicit nonzero coefficients. [act_physical.py](act_physical.py) prints it for any product of traces.
* [Which operators survive](cohomology.md): with all loops included, the SU(2) cohomology in 17 low bidegrees consists of the gaugino bilinear, one class at `p³q³`, and a pair at `p⁵q⁵` that the index does not see. This confirms a one-loop result of Budzik et al. with the complete charge.

**A gap this shows.** On the pair operators `O, J_i, G`, `X'` and the triangle `d_1` are equal for SU(2). So the match with `-g²/(32π²)` in [#1437](../overlap_bf_quadratic_jets_20261229/physical.md)
fixes `α + β`, not `α`. One operator with more letters, such as `(b·b)²`, or the Leibniz rule is needed as well.

**For the lattice** the statement is conditional. [lattice.md](lattice.md) lists the four structural properties that remain to be proved for the overlap regulator. If they hold, no higher-loop coefficient has to be computed, and
`Q_2 (b·b)² = -(5/3) t² f_{ade} b^a D²(c^d,b^e)` is a prediction without a free parameter.

## What is proved, checked and imported

| Statement | Status |
|---|---|
| Uniqueness, all jets, all orders, simple `g` | written proof in [rigidity.md](rigidity.md) |
| `d_1 = [d_0, Y]` with the separated product, `α` a residue, its value and sign | written proof in [descent.md](descent.md), and exact checks for SU(2) |
| First correction to the product, on all words | written proof in [descent.md](descent.md) §4, and exact checks for SU(2) |
| Existence of the fans with `d(h)² = 0` | imported from Li–Liu–Chang, arXiv:2611.24160v2, through #1437 |
| No freedom for `n = 2, 3, 4`, exactly two solutions for `n = 1` | finite linear algebra modulo a prime: SU(2), and SU(3) for `n = 1, 2`, at low jet order |
| `Q_2`, `Q_3`, `Q_4` computed from `Q² = 0` without any graph | 6,225, 2,922 and 360 coefficients, all equal to the fans |
| The formula, the closed forms, the examples, the identities of `X'` | exact rational arithmetic, finite samples |
| Dictionary to covariant words, SU(N) trace rule, planar rule | written proofs in [operators.md](operators.md), and exact checks, with `Q² = 0` through third order for all `N` on random words |
| Surviving SU(2) operators for the complete charge | exact ranks modulo a prime in the listed bidegrees, see [cohomology.md](cohomology.md) |
| Physical charge equals this `Q` | **not proved**, see [lattice.md](lattice.md) |

A quick literature search found no uniqueness statement of this kind. It was not exhaustive, and no priority is claimed.

## Reproduction

Python 3.10 or later, standard library only. All scripts except check_descent.py use `pure_bf.py` or `fans.py` of #1437, and the first one checks their hashes.

```sh
python3 -I -B -W error check_rigidity.py --jobs 9     # about a minute
python3 -I -B -W error check_action.py                # about 15 seconds
python3 -I -B -W error check_descent.py               # one second
python3 -I -B -W error check_product.py               # two seconds
python3 -I -B -W error check_cohomology.py --jobs 9   # about 15 seconds, more bidegrees with --large
python3 -I -B -W error check_operators.py --jobs 9    # about 20 seconds
```

The `--large` run of the cohomology passed in 22 minutes with 24 processes.

At the highest jet order of a truncated system the count for `n = 1` is larger (the last entry in `[2, 2, 2, 2, 8]`), because the next order has not yet constrained it.
The kernel solver is [solve.py](solve.py). It uses explicit jets and words, not the generating functions of the proof.
