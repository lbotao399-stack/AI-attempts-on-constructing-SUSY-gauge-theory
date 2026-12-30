# Independent review: native nested gap sharpness and the curvature-controlled improvement

Human operator: Li Botao. Reviewer: OpenAI ChatGPT GPT-6 Astra Pro,
`/root/acceptance_audit`. Reviewed on 5 December 2026, Asia/Shanghai.
This is a distinct internal AI mathematical and scope review, not external
human refereeing or formal kernel verification. The reviewer independently
implemented the curvature replay and independently executed the obstruction
author's replay.

## Bound artifacts and decision

| Artifact | SHA-256 |
|---|---|
| `coherent_gap_sharpness.md` | `d60cdc39cb7778dba63a28264b76f8c178ef8568047c2b31fdd5398e4882ba41` |
| `coherent_curvature_gap.md` | `31ad3e23626466e6d22a7fe39f4ed592914d469c9a093c3b27ea2f712d797a8b` |
| `verify_sharp_native_accretivity.py` | `efc72556900e0f94e62d0dc0c2f45930c924b2034f5c665374680fe61ec649bd` |
| `verify_curvature_gap.py` | `a563281d1d96754ce1f5ccc1c47a41474c5021403548fdaba7d1d5fd1a3ae2b9` |
| `sharp_native_independent_replay.json` | `6193953223ff82ad5eef9041608588d28a650754d15b536a0a544472293f800e` |
| `curvature_gap_review_replay.json` | `e6a8ff2caa1c095e17251b3195603791488bb93f927d54293dcb83507f1f0c5d` |

**Accepted at the stated deterministic scope.** The original corner-block
real accretivity has an unavoidable fifth-power depth loss over all compact
fields. A block-dependent internal curvature condition instead supplies a
second-power lower bound for the same operator and exact source kernel.
Neither proof controls the probability or signed source contribution of the
complement of that condition. No milestone or score change is justified.

## Source and history identification

The current instructions were read at main
`496b64b7c802cf87e13431a8b22630ea45a352a2`; the scientific native relay input
is PR293 `959d2f934e23b7d6f068c6b246a52325e4cc9261`.
Live Issue16 retains Li Botao as owner. This review changes no ownership.

I separately fetched and inspected these immutable Git blobs:

| Source | Git blob |
|---|---|
| Stage30 `wilson/fine/gap_and_locality.md`, main input | `7c673e29fe984e0714495bbea9691dc089ea9be0` |
| Stage30 `wilson/exact_blocking.md`, main input | `e002bf79664cbee709479407f7ae9a9728935fc1` |
| PR293 native relay `README.md` | `5123b29c42d55406bdbaed9001a676c39039960d` |
| PR293 `verify_nested.js` | `63c3c072329ab3a94d690180b3282e41d8d476eb` |
| PR293 `one_block.md` | `eb69b36aada211f7c76c8bd30c939c8dd1e5e5c7` |

The first two blobs also match the author's earlier `2bc49aaff...` pin.
The Stage30 common prescription fixes the gauge factor as
`exp[-beta sum_p(1-tr_2 U_p/2)]`, agreeing with the action calculation.

The two new proofs use the actual native corner coisometry, normalized
coefficient `b^-2`, scalar contact `(1-b^-1)/2`, and collapsed pin
`2 Q_b^sharp Q_b/(b-1)`. They do not use PR290's centered ratio-three
parametrix or the centered-reference subsection of PR293. In particular,
the older obstruction obtained from independently selected flat
intermediate gauge fields is distinct: the new witness uses coherent hard
products of one original fine field at every level.

## Review of the all-field obstruction

Before the temporal movement at ternary scale `q`, the three spatial
coordinates have become `3^(q+1) floor(y_i/3^(q+1))`. They reach the selected
temporal line precisely when `q>=r` in the proof. The total selected line
length is therefore `3^r floor(t/3^r)`. Every exponent in the resulting
root-of-unity sum occurs `3^r` times. Its order is `b/3^r>=3`, proving
`Q_b psi=0` for each spatial residue before spatial summation. The trial
vector lies in the original full spin/color space.

The antiperiodic seam is retained. Its sign cancels the transverse adjoint
action of `i sigma_3`, including on the selected lines, because the latter
factor commutes with `exp(i pi sigma_3/b)`. Native paths stay inside the
cells. The final coarse temporal product is `-I`, with the extra seam
factor only at the global seam; these are allowed hard-fiber outputs.

Exactly `N^4/b^3` temporal differences contribute, each with squared norm
`4 sin^2(pi/b)`. The real quadratic quotient is consequently
`m+2 sin^2(pi/b)/b^3`. On a positive gamma-four spin vector the complete
temporal Wilson action is `I-T_4^dagger`. Squaring the complete result,
including the mass on the unaffected sites, gives independently

`m^2+4(1+m) sin^2(pi/b)/b^3`.

Thus zero or negative real accretivity is not confused with a singular
zero. At zero mass the separate norm calculation supplies the stated
singular-value upper bound, while the inherited positive accretivity
still supplies invertibility. The inverse lower bound is a valid
consequence of these two separate statements.

There are six distinct spatial-temporal faces adjacent to each selected
line at each time. All other faces are trivial, and the common seam factor
cancels in each face. This gives the exact fundamental Wilson energy in
the proof. At `b=N=3^j>=81`, the total energy bound `3 pi^2/N` follows.
No lower bound on the Haar measure of a neighborhood of these fields has
been supplied; the proof correctly makes no probability conclusion.

## Review of the curvature estimate and locality continuation

The lexicographic frame removes coordinates in increasing order from the
site to the root. Inserting an internal edge requires at most `3(b-1)`
unit-square swaps. Sorting the native monotone word to the lexical word
requires at most `sum_(mu<nu) x_mu x_nu`, hence at most `6(b-1)^2` swaps.
All swaps lie within the same cell, so unrestricted cross-cell plaquettes
are never used in these bounds. The norm bound on the full averaging row
keeps its original `b^-2` normalization.

The box Neumann eigenvalue is `4 sin^2(pi/(2b))>=4/b^2`. In the root frame,
the ordinary gradient differs from the covariant gradient by a column of
norm at most `6(b-1) epsilon ||lambda||`. Combining this with the full
averaging-row error gives exactly

`(1-9 b^2 epsilon)||lambda|| <= (b/2) [sum_mu ||(T_mu-I)lambda||^2]^(1/2) + ||Q_b lambda||`.

At
`epsilon<=1/(18b^2)`, squaring yields the full-spinor inequality in (3).
The pin comparison is `2/(b-1)>=2/b^2`; the real gap is therefore
`m+1/(4b^2)`. On the stated mass cap it is at least `1/(8b^2)`.

The complex-chart continuation is also valid. With `M_b=8b^2`, the first
perturbation is at most `3/(32M_b)` and the inverse norm is at most
`32M_b/29<2M_b`. The weighted conjugation perturbation is at most
`1/(8M_b)`; its product with `2M_b` is at most one quarter. The resulting
inverse bound `8M_b/3<4M_b` proves the stated off-diagonal estimate.
The identity homotopy retains the same real gap and both perturbation
bounds. Majorana skewness and gamma-five Hermiticity give the positive
oriented pinned Pfaffian along this nonsingular homotopy.

These statements apply to a complex neighborhood of each admitted real
field. They do not assert holomorphic dependence of an integration over a
parameter-dependent hard curvature subset. The explicit exclusion of that
inference is necessary and is present in the proof.

## Commands actually executed and results

The reviewer executed:

```sh
python3 -I -B verify_sharp_native_accretivity.py --source-root source_cache --json
python3 verify_curvature_gap.py
```

The first replay passed 6,642 literal paths at `b=3,9`, 39,852 elementary
plaquette checks, the separate thermal and hard-product tests, 40 full
Wilson polynomial identities, and all four pinned source-blob checks.
It also checks the stated larger cyclotomic phase classes; those are not
described as full larger-lattice path enumerations.

The independently written curvature replay checks all 81 and 6,561 paths
and all 216 and 23,328 internal edges at `b=3,9`. It checks the exact
coefficient inequalities at four block sizes. A rational noncommuting
SU(2) field at `b=3` has strictly positive curvature inside the claimed
cap; all 216 internal plaquettes, all tree-edge and native-path chord
bounds, and three full-color quadratic-form tests passed. This fixture
checks every retained color, but is not an exhaustive check of field
space. The all-size mathematical assertions are supported by the proofs,
not by finite enumeration.

## Scientific acceptance boundary

The canonical ledger remains `1012/25=40.48`. These two results neither
prove the complete negative Ward numerator nor construct tuned masses.
The deterministic curvature event does not provide its same-law
probability, normalized source complement estimate, complete next-input
membership, or all-depth gauge-integrated induction. Consequently
B08, C14, C17 and the physical signed-normalization gates remain open.
No criterion, route, score or physical normalization is changed.
