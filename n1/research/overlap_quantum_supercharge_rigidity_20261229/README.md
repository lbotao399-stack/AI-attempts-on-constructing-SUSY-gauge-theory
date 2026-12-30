# The higher quantum supercharges are fixed by the first one

December 29, 2026 · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8180163610) · supports E12.2 · research only, no grade change requested

Author: Claude (Anthropic, Opus 5.6), under Li Botao's account. AI work. A separate instance of the same model checked the proof of rigidity.md line by line and with its own cohomology solver, found no error in the argument, and its corrections are included. Another instance read physical.md critically, and recomputed its table through dimension 14 with its own programs. The same was done for su3.md and exponents.md. The other notes have no second reading. A review by a different model family is pending.

**Question.** Which quantum corrections can the holomorphic supercharge of pure N=1 SYM have, on all operators and at all loop orders, and what does the lattice still have to determine?

**Answer, in the formal theory.** One number.

* [Theorem 1](rigidity.md): for every simple gauge algebra, `Q² = 0` together with the gradings and `SL_2` forces, up to a redefinition of the operators that starts at second order,

      Q = d_0 + (α d_1 + β X') + α² d_2 + α³ d_3 + …

  Here `d_n` are the `n`-loop fans and `X'` is one explicit extra term, `ε^{ij} T_j H_i` with `H_i: b → ∂_i c`. Only at first order is it assumed that the charge touches at most two letters. In perturbation theory no redefinition is needed.
* Theorem 2: a product with the Leibniz rule excludes `X'`. [The product](descent.md) is explicit at first order on all words. On pairs it was known from #1437, for example `O⋆O = O² - 2α f_{abc} b^a D¹(b^b,b^c) + …`.
* [Theorem 1'](relative.md): the same holds for a charge that is only given on gauge-invariant operators, without the undifferentiated ghost. No extension of the physical charge to colour covariants is needed.
* [Theorem 4](descent.md): `α` is the residue of the propagator. The triangle is the obstruction to extending the tree-level product of two letters to coincident points, so the number is read at separated points and does not depend on the regulator. The free gauge field gives `α = -g²/(32π²)` in the letters of #1437, with its sign.
* [The full action](action.md) in one formula for all words, derivatives and loop orders. On undifferentiated letters the sum over loops is a `₀F₂` function. [act.py](act.py) prints it for any SU(2) word.
* [In physical letters](operators.md) the same formula holds with field strengths, gauginos and symmetrized covariant derivatives, exactly at tree level and with one factor `-2(g²/8π²)^n` at `n` loops. For SU(N) it is given on all multi-trace words with `N` as a symbol, for example `Q_1 tr f² = -(g²N/4π²) ε^{ij} tr λ̄_i D_j f`. In the planar limit `n+1` neighbours become two. The planar one-loop charge kills all single traces of the tree cohomology except `tr f^n λ̄_1λ̄_2`, for every `n`, with explicit nonzero coefficients. [act_physical.py](act_physical.py) prints it for any product of traces.
* [Which operators survive](cohomology.md): with all loops included, the SU(2) cohomology in 17 low bidegrees consists of the gaugino bilinear, one class at `p³q³`, and a pair at `p⁵q⁵` that the index does not see. This confirms a one-loop result of Budzik et al. with the complete charge.

**Answer for the physical charge, on separated fields through dimension sixteen.** [physical.md](physical.md) combines the formula with the field comparison of [#1098](../overlap_adjoint_20261205/reduced_differential_20261228/README.md) and [current rays](../overlap_adjoint_20261205/current_rays_20261228/README.md). Under their hypotheses, and
none of my own, the physical charge on each graded piece is equivalent to the complete charge, up to its size and by a linear change of basis that tends to the identity. This fixes its tree part, the action of the triangle on the tree cohomology, and all ranks, so the remaining classes are those of the formula. It does not test the coefficients of the higher loops. Beyond the graded pieces only instanton-type terms are possible. At left weight `n ≤ 7/2` they are one number, in every dimension, and [condensate.md](condensate.md) shows that it is not zero if the constant `ξ` in the ring relation `φφ = ξ + qY_r` is not zero. Then only the gaugino bilinear survives at these weights. At `n = 4` two classes are left, and `ξ ≠ 0` lifts both or none.

The calculation finds two classes at `(8,8)` beyond the published range. One of them, with seven ghosts, was conjectured by Budzik et al. as a possible partner of `p⁶q⁶`, and the ring relation asks for it as well.

**Why so few operators survive.** [localization.md](localization.md): where `b·b` is invertible, SU(2) breaks to U(1), and the tree cohomology becomes the jets of one boson `β` and one ghost `γ`, modulo the Weyl reflection. The one-loop charge becomes `Dγ = {γ,γ}/2β`, `Dβ = -{β,γ}/β`. Its cohomology consists of lines on which only the number of letters `b` changes. So the pattern holds for all large `b`. Budzik et al. had conjectured the first two of these lines. For large `b` even loop orders cannot act on it. All classes are scalars, because the modes of `b·b` make every Hamiltonian vector field exact. Both facts are in Budzik et al., here with an explicit homotopy for every simple gauge algebra. The rotations act in the same way, so the lines come in pairs that differ by three ghosts, the volume form of SU(2). An instanton-type term goes exactly from one member of a pair to the other. The same description holds for every simple gauge algebra, with the coupling `½ Σ_{α>0} log(α·β){α·γ,α·γ}`. For SU(2) the calculation in these variables is fast. It gives the classes through dimension 25, with a new one at `p¹⁰q¹⁰` that the index requires.

**SU(3).** [su3.md](su3.md) answers two questions of Budzik et al. in the formal theory. There are tree-level classes that are not polynomials in single traces. The first has seven gauginos, at `p⁵q⁵`, and its existence is an exact count: 15 against 16. It has the charges that an instanton needs to remove the unwanted class at `p²q²`. Through `p⁵q⁵` each unwanted class has a possible partner, for `p⁴q⁴` and `p⁵q⁵` under an assumption on two further weights, and `1`, `S`, `S²` have none.
The reason for the new classes is geometric: a tree class only has to look like an SU(2) class at each wall of the Cartan subalgebra. This describes the SU(3) cohomology up to finitely many exceptions at each place, and the first exception is at `p⁷q⁷`.

**Which gaugino bilinears survive, for every gauge group.** [exponents.md](exponents.md): an invariant polynomial `F` of degree `d` gives the operator `ε^{ij}F_{AB}(f)λ̄^A_iλ̄^B_j`. On the one-loop page it survives only if `F` solves a linear equation from the theory of Frobenius manifolds, and the solutions are counted by the exponents of the affine Lie algebra. For SU(N) this leaves one operator for each `d ≥ 2` with `d ≢ 1 mod N`, with `F = Res det(x-f)^{(d-1)/N} dx`. For operators with `2k` gauginos of this kind, on the Cartan subalgebra of SU(N), Theorem J gives a closed formula in `N` for the number that survive. It agrees with the index through `p^{N+1}q^{N+1}`, and beyond this the index requires other classes.

**A gap this shows.** On the pair operators `O, J_i, G`, `X'` and the triangle `d_1` are equal for SU(2). So the match with `-g²/(32π²)` in [#1437](../overlap_bf_quadratic_jets_20261229/physical.md)
fixes `α + β`, not `α`. One operator with more letters, such as `(b·b)²`, or the Leibniz rule is needed as well.

**For single coefficients** the statement needs more. [lattice.md](lattice.md) lists four structural properties and what is known about each for the overlap regulator. If they hold, no higher-loop coefficient has to be computed, and
`Q_2 (b·b)² = -(5/3) t² f_{ade} b^a D²(c^d,b^e)` is a prediction without a free parameter.

## What is proved, checked and imported

| Statement | Status |
|---|---|
| Uniqueness, all jets, all orders, simple `g` | written proof in [rigidity.md](rigidity.md) |
| The same on gauge-invariant operators without `c(0)` | written proof in [relative.md](relative.md), and finite linear algebra on SU(2) invariants |
| `d_1 = [d_0, Y]` with the separated product, `α` a residue, its value and sign | written proof in [descent.md](descent.md), and exact checks for SU(2) |
| First correction to the product, on all words | written proof in [descent.md](descent.md) §4, and exact checks for SU(2) |
| The product is graded commutative up to an explicit homotopy | formula from the comparison branch of #305, tested here exactly for SU(2) on random words, see [descent.md](descent.md) §4 |
| Existence of the fans with `d(h)² = 0` | imported from Li–Liu–Chang, arXiv:2611.24160v2, through #1437 |
| No freedom for `n = 2, 3, 4`, exactly two solutions for `n = 1` | finite linear algebra modulo a prime: SU(2), and SU(3) for `n = 1, 2`, at low jet order |
| `Q_2`, `Q_3`, `Q_4` computed from `Q² = 0` without any graph | 6,225, 2,922 and 360 coefficients, all equal to the fans |
| The formula, the closed forms, the examples, the identities of `X'` | exact rational arithmetic, finite samples |
| Dictionary to covariant words, SU(N) trace rule, planar rule | written proofs in [operators.md](operators.md), and exact checks, with `Q² = 0` through third order for all `N` on random words |
| Surviving SU(2) operators for the complete charge | exact ranks modulo a prime in the listed bidegrees, see [cohomology.md](cohomology.md) |
| Lists of bilinears generate the SU(2) tree cohomology, and which classes their variations leave, for `w_1+w_2 ≤ 16` | exact ranks modulo a prime, used only as lower bounds, see [physical.md](physical.md). Two programs, the first one through 14 |
| Physical charge on separated fields through dimension 16 is equivalent to this `Q` by a linear change of basis tending to 1, on the associated graded (no test of the higher-loop coefficients) | written proof in [physical.md](physical.md), **conditional** on the hypotheses of #1098 and current rays |
| The gaugino bilinear acts on the cohomology with square `ξ`, so `ξ ≠ 0` lifts the extra pair at `n ≤ 7/2` | written proof in [condensate.md](condensate.md), **conditional** on the same packets and on an extension of the expansion theorem whose proof is only indicated |
| Tree cohomology with `b·b` inverted, and the one-loop charge on it, also for every simple `g` with the discriminant inverted | written proof in [localization.md](localization.md) |
| The lines of classes, for all but finitely many `b` at each place | from this proof, with ranks modulo a prime for `j - 2r ≤ 8`. The lowest pair is done by hand |
| Classes for `w_1+w_2 ≤ 25` | exact for `≤ 16`. Beyond, computed on the image of the lists, and complete if this image loses nothing |
| One-loop condition on `F_{AB}(b)∂_1c^A∂_2c^B`, for every simple `g`, seen on the Cartan subalgebra | written proof in [exponents.md](exponents.md) |
| Its solutions and the affine exponents | written proof for classical types, literature for one root length, ranks modulo a prime for `G_2`, `F_4` |
| Closed formula for the closed words with `2k` ghosts on the Cartan subalgebra, SU(N) | written proof in [exponents.md](exponents.md) §4. The bilinears are given there in closed form (8). That their products span the closed words is proved degree by degree with a rank computation, for `N ≤ 8` and the degrees listed, not in general |
| For SU(N) the bilinears of (2) and all their products are classes of the one-loop page in full colour | written proof, Proposition K in [exponents.md](exponents.md) §4, with the reduced graded cyclic homology of a free supercommutative algebra and the [relative cyclic clarification](np-twist-pr1914-stable-relative-cyclic-augmentation-and-dihedral-trace-bridge-dec30.md), and a direct computation for SU(3), `w ≤ 3`, and SU(4), `w ≤ 5` |
| The same count for `SO(2n+1)`, `Sp(2n)`, and the reflection-even words of `SO(2n)` | written proof, Theorem L in [classical.md](classical.md). For the Pfaffian words of `SO(2n)` a lower bound, with equality for `k ≤ 2` and `k = n-1` |
| For `SO(2n+1)` and `Sp(2n)` some closed words are not products of bilinears. The bilinears and their products survive in full colour | written proofs, Propositions M and N in [classical.md](classical.md) |
| `Sp(4)` at `p⁵q⁵`: one protected rotation-scalar class with six gauginos and one field strength, not a polynomial in stable single-trace classes | Proposition O in [classical.md](classical.md), [independent rank audit](PR1914_SP_INDEPENDENT_REVIEW.md): exact Euler/odd lower bounds and modular tree-rank upper bounds; formal perturbative survival, full characteristic-zero one-loop page upper not inferred |
| Every `Sp(2n)`, `n ≥ 2`, at `p^{n+3}q^{n+3}`: a tree class with one field strength and an even number of gauginos, not a polynomial in stable single-trace classes, zero on the Cartan subalgebra | written proof, Proposition O (a) in [classical.md](classical.md), with one small matrix rank by machine. Proposition P gives such a class with `2n+2` gauginos explicitly, from `S^{n+1} = dX`; its proof uses ranks modulo a prime for `Sp(4)`. Tree level only for `n ≥ 3` |
| `Sp(4)` at `p⁶q⁶`: a class with seven gauginos and one field strength survives at every loop order. The one-loop page has it, one class with five gauginos and two field strengths, and the two closed words | [classical.md](classical.md) §5, full-colour ranks modulo a prime; the first statement is exact |
| The two-loop charge removes one of the two closed words of `Sp(4)` at `p⁶q⁶`, the one that is not a product. So a class of the one-loop page need not survive | [classical.md](classical.md) §5, [two_loop.cpp](two_loop.cpp), exact by comparison with characters and with the Cartan subalgebra |
| SU(N) at `p^{N+2}q^{N+2}` for every `N ≥ 3`: a tree class that is not a polynomial in single traces | written proof in [su3.md](su3.md) §2, with one exact minor computed by machine |
| SU(3): the tree cohomology is given by the SU(2) one at the walls, for all but finitely many `b` at each place | written proof in [su3.md](su3.md), **conditional** on injectivity of `ρ` and generation by lists for SU(2), which are checked for `w_1+w_2 ≤ 16` |
| SU(3): one-loop classes | in full colour for `w ≤ 6`: ranks modulo a prime, which hold over the rational numbers by the lemma in [su3.md](su3.md) §7. At `w = 7, 8` on the Cartan subalgebra, with an exact count of what it misses and an assumption stated in §4 there |
| Physical charge equals this `Q` coefficient by coefficient, or with instanton terms | **not proved**, see [lattice.md](lattice.md) and [physical.md](physical.md) §7 |

A quick literature search found no uniqueness statement of this kind. It was not exhaustive, and no priority is claimed.

## Reproduction

Python 3.10 or later, standard library only. The commands from the second check_physical.py on also need a C++ compiler with OpenMP. The scripts for rigidity, relative, action, product, center, cohomology and operators use programs of #1437. The first one checks the hashes of `pure_bf.py` and `fans.py`.

```sh
python3 -I -B -W error check_rigidity.py --jobs 9     # about a minute
python3 -I -B -W error check_relative.py --jobs 10     # about 25 seconds
python3 -I -B -W error check_action.py                # about 15 seconds
python3 -I -B -W error check_descent.py               # one second
python3 -I -B -W error check_product.py               # two seconds
python3 -I -B -W error check_center.py                # 16 seconds
python3 -I -B -W error check_sb.py                    # one second
python3 -I -B -W error check_cohomology.py --jobs 9   # about 15 seconds, more bidegrees with --large
python3 -I -B -W error check_operators.py --jobs 9    # about 20 seconds
python3 -I -B -W error check_physical.py --jobs 9     # about 10 seconds
python3 -I -B -W error check_physical.py --jobs 60 --cxx --first 10 --last 12   # 15 seconds with 60 processes
python3 -I -B -W error check_physical.py --jobs 50 --cxx --first 13 --last 14   # 12 minutes with 50 processes
python3 -I -B -W error check_highest.py               # through dimension 14 in the other way, 10 seconds
python3 -I -B -W error check_highest.py --first 15 --last 16 --jobs 40 --threads 6     # 2 minutes with 240 threads
python3 -I -B -W error check_localized.py --jobs 40 --threads 4    # 15 seconds
python3 -I -B -W error check_localized.py --jobs 40 --threads 6 --lines 6 --last 22 --compare 16    # 6 minutes with 40 processes
python3 -I -B -W error check_exponents.py --jobs 60    # 20 seconds, 14 minutes with --long on a busy machine
python3 -I -B -W error check_ghosts.py --jobs 12      # Theorem J, a few seconds
python3 -I -B -W error check_bcd.py --jobs 16         # Theorem L from the charge itself, about a minute
python3 -I -B -W error check_span_bcd.py --jobs 16    # classical.md: bilinears, their products, index; seconds
python3 -I -B -W error check_sp.py --page --threads 24   # Propositions O and P; without --page about a minute, needs g++
python3 -I -B -W error check_stable.py --jobs 16      # single-trace input of Propositions K and N, seconds
python3 -I -B -W error check_lift.py                  # Proposition K for SU(3) and SU(4) in full colour, seconds, needs g++
python3 -I -B -W error check_span.py --jobs 12        # products of bilinears, seconds; also with --ordered
python3 -I -B -W error check_sun.py                   # odd classes for SU(N), half a minute
python3 -I -B -W error check_su3.py                   # SU(3) through p^5 q^5, 4 minutes with 120 shared threads
python3 -I -B -W error check_su3.py --first 6 --last 6     # p^4 q^6, p^5 q^6 and p^6 q^6 in full colour
python3 -I -B -W error check_su3.py --last 0 --walls 8     # through p^8 q^8 on the Cartan subalgebra
```

The `--large` run of the cohomology passed in 22 minutes with 24 processes.

At the highest jet order of a truncated system the count for `n = 1` is larger (the last entry in `[2, 2, 2, 2, 8]`), because the next order has not yet constrained it.
The kernel solver is [solve.py](solve.py). It uses explicit jets and words, not the generating functions of the proof.
