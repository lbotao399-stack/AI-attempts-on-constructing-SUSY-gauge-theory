# Internal AI review of the integrated normalization margin and Pfaffian Gram bound

Reviewer: GPT-6 Astra Pro, distinct agent `/root/overlap_measure`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`; task #305.

This review concerns new consequences of the earlier measure and free-anchor
lemmas. The reviewer authored those input lemmas but did not author either
of the two notes reviewed here or their checker. This is a separately
attributed internal AI analytic review, not external human refereeing or a
formal proof certificate.

| Reviewed file | SHA-256 |
|---|---|
| `quantitative_normalization.md` | `cda0a113fefa2af668108ba4b8bef181db24f0164b7d3d79c4b8e750eb23d45e` |
| `pfaffian_gram_bound.md` | `2b0ff6f95d144b69e7cf1ee37b32a53c0cee73c895bff1f66a46cc1e22209805` |
| `verify_pfaffian_gram.py` | `eb52cdb76e73a2be1a5d6d7ce4a3df1d2e5d0c6f2a3a60156c6d62950fa78703` |

## 1. Integrated massless normalization: accepted

The estimate applies to the actual compact gauge weight and the same
nonnegative full Majorana Pfaffian. Restricting a lower-bound integral to
a non-gauge-invariant product neighborhood is legitimate because the full
integrand is nonnegative; it does not change the domain of the theory.

I independently checked every factor:

1. The normalized SU(2) eigenangle density is `(2/pi)sin^2(theta)`.
   For `0<r<=1`, the interval `0<=theta<=r` lies in the operator-norm ball,
   and `sin(theta)>=theta/2`. Thus its Haar volume is at least
   `r^3/(6pi)>=r^3/24`. There are exactly `4|Lambda|` independent positive
   links.
2. With `delta<=1/3840`, unitary telescoping gives plaquette distance at
   most `1/960`. The convolution's internal ball of radius `1/960`
   puts both bump arguments within `1/480`. Hence each bump is at least
   `exp(-4/3)` and the convolution is at least
   `exp(-8/3)/(24*960^3)`.
3. The Wilson factor on that set is at least
   `exp[beta(1-1/(2*960^2))]`. No field-independent factor from the
   declared gauge weight is dropped or normalized away. There are exactly
   `6|Lambda|` plaquette factors.
4. The complete Wilson-kernel perturbation is at most `16delta`: eight
   projector coefficients, each costing at most `2delta` in the adjoint.
   The difference of the two sign-resolvent integrals is absolutely
   integrable, and the common endpoint gap gives overlap perturbation at
   most `8sqrt(2)delta<=s/4` for `delta<=s/64`.
5. Every free singular value is at least `s/2`, where
   `s=sin(pi/N_0)`. The singular-value perturbation inequality then bounds
   each of the `12|Lambda|` singular values of the perturbed operator by
   half its corresponding free singular value. This step uses ordered
   singular values, not just a bound on the least one.
6. The determinant price is `2^(-12|Lambda|)` and the positive oriented
   Pfaffian price is `2^(-6|Lambda|)`. The free anchor therefore gives
   `2^(-18|Lambda|+12|Lambda|/N_0)` on the whole product subset.

Their product is precisely the boxed integrated inequality in the reviewed
note. I also checked its logarithm: the four-link Haar factors contribute
`12 log(delta)-4 log(24)` per site, the six plaquette denominators contribute
`-6 log(24)-18 log(960)`, the bumps contribute `-16`, and the Pfaffian gives
`-(18-12/N_0)log(2)`. The displayed sum has the correct signs.

**Accepted scope:** an explicit strictly positive lower bound on the full
massless partition function at every stipulated finite lattice and finite
`beta>=0`. At fixed temporal extent its displayed logarithmic price per
site is independent of the spatial volume. The neighborhood parameter
shrinks as temporal extent grows; the estimate does not supply the donor's
uniform compensated ultraviolet partition price. It does not bound
normalized massless source ratios without an additional numerator argument.

## 2. Complex-row Pfaffian Gram estimate: accepted

The algebra distinguishes the ordinary-transpose contraction `FSF^T` from
the positive Hermitian Gram matrix `FF^dagger`. This distinction is crucial
for complex source rows.

For independent rows, the reviewed factorization gives

\[
Q Q^\dagger=1_{2k},\qquad
(Q^T)^\dagger Q^T=\overline Q\,Q^T
 =\overline{Q Q^\dagger}=1_{2k}.
\]

Thus `Q^T` really is an isometry even though it is an ordinary transpose,
and `||QSQ^T||<=||S||`. The matrix remains skew. The Pfaffian congruence
factor is `det[(FF^dagger)^(1/2)]=sqrt(det(FF^dagger))`, positive. Bounding
all `2k` singular values and then using the polynomial Pfaffian square
identity proves

\[
|\operatorname{Pf}(FSF^T)|
\le\|S\|^k\sqrt{\det(FF^\dagger)}.
\]

If the rows are dependent, the rank of `FSF^T` is less than `2k`, so both
its Pfaffian and the Gram determinant vanish. The treatment includes more
source rows than physical coordinates and exact repeated-row contacts.
Hadamard's inequality for the Hermitian Gram matrix supplies the product of
row norms. The empty-source case is also handled.

The full-field Wick identity has the correct sign for the chosen positive
quadratic exponent: `S=-(CD_m)^(-1)`. Applying the matrix inequality at
positive mass, followed by integration against the actual positive
single-Majorana gauge law, gives the claimed factorial-free bound. No
square root defines a fermionic measure, and no extensive normalization
loss is introduced.

The constant one is sharp, including actual `m=1` coordinate-pair sources.
The existing admitted flat-holonomy example has a fixed-background
`m^(-4)` source ratio, so removing `(2k-1)!!` cannot remove the massless
pole. The note correctly makes no massless or reflected-positivity claim.

## 3. Actual replay and decision

Executed successfully with exit code zero:

```
python3 -I -B n1/research/overlap_adjoint_20261205/verify_pfaffian_gram.py --output /workspace/scratch/7fde65b52432/gram_measure_reviewer.json
```

The checker passed all 28 exact complex-rational SymPy checks. These include
complete complementary-minor versus Wick-Pfaffian comparisons for two,
four and six ordered rows, dependent-row zeroes, sharp constants and the
Hermitian-versus-bilinear negative control. The reviewer reran the same
checker; this is a distinct replay, not an independently written checker.
The receipt is recorded in `normalization_gram_reviewer_receipt.json`.

**Decision:** accept both bounded analytic results at their stated scope.
They materially improve finite normalization and the positive-mass source
hierarchy on this separate overlap route. They do not complete the
massless multiscale source induction, the donor's full-density comparison,
interacting reflection positivity, an index-`4Z` theorem, or a continuum
construction. This review awards no scientific points.
