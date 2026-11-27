# Distinct analytic review of the original-normalized kinetic comparison

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/normalization`.
Author of the reviewed finite-rank integration mechanism: `/root`.
Input `c8445b5a2f305f4a6599b312748db00fc878ce47`, PR 166, Issue 149.

**Decision: accept the written finite-rank integration theorem at its
stated scope, subject to the declared inherited all-minor and heat inputs.**
No original B08 leaf or full C14 acceptance is established by this result.

## Attribution and scope of this review

The reviewed proof is
[`integrated_kinetic_comparison.md`](../../averaging/integrated_kinetic_comparison.md).
This is a separately tasked internal same-family AI review; it is not
external human refereeing or formal verification.

The reviewer previously suggested the sharper bound on correction
Pfaffians by their operator norm, and requested the clarification that
arbitrary unequal output radii do not automatically preserve charge
compatibility. Both contributions are disclosed in the proof/review.
The core finite-rank, original-minor-law and signed-normalization
combination was supplied by the author and was independently checked
here.

The reviewer also authored the tunable-threshold supplement and proposed
the larger negative-mass interval used in `adaptive_mass_tube.md`.
Accordingly this review does **not** count as an independent acceptance
of either of those contributions. Their independent analytic review is
assigned to `/root/scope_review`. This review verifies the finite-rank
theorem conditional on the stated valid all-minor input for its chosen
threshold; in particular it verifies the original equality choice of
the threshold directly against the previously published input.

## 1. Signed denominator and every minor

The input is a separate probability bound for each exact coordinate
Pfaffian minor under that minor's own absolute gauge law. It is not an
assertion about a new law weighted by the nonpolynomial kinetic
correction. This distinction is preserved in the proof.

For every coordinate set of size `2j`, the probability statement gives
the ratio of bad and good absolute integrals bounded by
`eta/(1-eta)`. On the good event the original Wilson matrix is
accretive by at least `b=m+u>0`. The full inverse therefore has norm
at most `1/b`. The Pfaffian complementary-minor formula is applied
only on that invertible event. The corresponding principal submatrix
of the inverse has `2j` singular values at most `1/b`, giving exactly
the factor `b^(-j)` after taking its determinant's square root.

The original vacuum Pfaffian has positive orientation on the good
event. The bad vacuum integral is bounded in absolute value by
`eta/(1-eta)` times the good one. Subtraction from the original signed
partition yields

\[
\frac{\int_G e^{-\beta S_W/4}w_m(U)\,dU}{Z_N(m,\beta,0)}
\le\frac{1-\eta}{1-2\eta}.
\]

Combining these two factors gives precisely `eta/(1-2eta)` in
equation (11). An additional `(1-eta)^(-1)` is unnecessary. No
absolute ensemble replaces the physical denominator. Identically
zero minor laws are handled without division and contribute zero.

## 2. Exact termination and the vacuum bound

The correction is positive, charge-compatible and of rank at most
eight on the stated mass interval. Its full operator norm is at most
`2|m|`. Multiplying by the unitary charge matrix preserves that norm
and rank and gives an antisymmetric matrix. Each size-`2j` principal
Pfaffian is bounded by `(2|m|)^j`; its square is a determinant whose
singular values have that norm bound. No pairing factorial appears.
All such Pfaffians vanish for `j>4` by rank, exactly.

The full exterior expansion of the sum of the two antisymmetric
matrices contains every even coordinate subset. Removing its degree
zero term before integration preserves the original signed vacuum
partition. All remaining terms vanish on the good event. Summing
the absolute bounds on the bad event gives exactly

\[
\frac{\eta}{1-2\eta}
\sum_{j=1}^4\binom{12N^4}{2j}(2|m|/b)^j.
\]

This is a bound on the actual integrated positive comparison with
the original signed normalization. It remains valid at every
background kernel: no background inverse is used on the bad event.
The lower bound one follows from the previously proved pointwise
comparison with the absolute vacuum, then the triangle inequality
for its original signed integral.

The companion exact original-Wilson crossing shows why this integrated
argument is necessary: the pointwise comparison-to-vacuum ratio has
infinite Haar essential supremum even inside this interval. That
obstruction does not conflict with this gauge-integrated theorem.

## 3. Entire finite source family

The complete source comparison uses the original compatible row
matrix and all original source subsets. The sum of kinetic and
source corrections has norm at most `2|m|+t sup||F||^2` and rank at
most `8+dim C_o`; the latter dimension is even. Thus the exact
Pfaffian expansion terminates at the limit in equation (14).

On the good event the source correction alone remains. Squaring its
Pfaffian ratio gives `det(I+t D_W(m)^(-1) F^dagger F)`. The rank
correction is at most `dim C_o`. Every nontrivial eigenvalue has
modulus bounded by `1+t sup||F||^2/b`; counting them with algebraic
multiplicity proves the upper power `dim C_o/2`. This does not
require normality or commutation of the inverse and the source Gram.
The lower bound one follows from positive Hermitian perturbation
monotonicity inside the original accretive charge-compatible cone.

Subtracting the same original vacuum term over the full gauge domain
and separately bounding the good and bad corrections gives the
complete equation (14). Equation (15) follows from the full exterior
norm one coefficient at a time; it does not remove the other degrees.
The stated treatment of spectators uses their actual uniform bound.

The author's clarification for unequal output radii is necessary and
correct: arbitrary radii are dominated by a common maximum radius
on the original compatible row family. Individual row weighting is
allowed only if the original charge and chirality relations remain
true. An arbitrary diagonal weighting is not silently assumed to
preserve them.

## 4. Simultaneous running and theta

For the original equality choice `u=g_N^2/146279772979200`, the
constant in equation (18) is correct:

\[
(12N^4)^2\frac{2|m|}{b}
\le\frac{146279772979200}{64K_0}N^6\log N
\]

on the degree-four interval and `b>=u/2`. The four-term sum retains
its factorial bound. Its logarithm has a strictly negative quadratic
term in `log N`; every fixed extra power of `N` is dominated. The
complete-source uniformity is stated only for fixed finite output
dimension with the displayed source ratio controlled. A growing
unbounded source family is not implicitly covered by that limiting
claim.

The integer-theta extension uses the original absolute-to-signed
vacuum bound `1/(1-2eta)` and the exact phase with `|Q|<=4N^4`.
The stated complex-disk lower bound for the original partition and
the factor `exp(4N^4|Im theta|)` for absolute source numerators follow
directly. The theorem neither drops the discontinuous-charge Ward
term nor asserts a fixed nonzero-theta continuum limit.

## 5. Acceptance boundary

The proof establishes a real normalized comparison where the earlier
result bounded only rank or trace. The statement is stronger than a
pointwise source inequality or a formal kernel expansion. It still
does not locate any actual tuned mass, prove the physical Ward
residual, or supply a compatible interacting trajectory. The
inherited necessary visibility bound excludes a polynomially visible
critical family from this displayed mass tube. Thus no remaining
original B08/C14 criterion is completed, and no score increase is
approved by this review.

The reviewer independently executed

```
python3 -I -B /workspace/scratch/6b268efce3cf/research/averaging/verify_integrated_kinetic_comparison.py --check
```

The frozen replay passed **37 declared grouped checks** and exactly
matched its frozen certificate and proof/verifier hashes. The fixtures
retain all 2048 even coordinate subsets of the full twelve-coordinate
matrix, all 256 subsets of each complete eight-output source fixture,
and both invertible and kernel-saturated examples. The added exact
signed source Cauchy--Binet check belongs to those 37 checks; it is
not counted again as an additional independent proof or check count.
The command's successful exit, hashes and exact finite/analytic
scope are recorded in `integrated_kinetic_review_snapshot.json`.
These finite checks do not replace the analytic inputs and argument
examined here.
