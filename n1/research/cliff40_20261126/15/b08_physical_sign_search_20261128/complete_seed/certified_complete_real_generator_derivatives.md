# Certified real signs of the complete original flat-field generator derivatives

28 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
coordinating agent `/root`. Task: Issue149, `cliff40-15`, original Wilson–Majorana
B08.3. Scientific input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

**Exact finite result.** At `N=36`, both original cap endpoints have strictly
positive fourth weighted-Haar-generator derivatives of the complete original
two-history numerator and determinant at the identity fields. Every one of the
`20,155,392` original Wilson fermion coordinates and every spatial sink site
is retained. The full original interacting gauge integral is not evaluated.
The two real positive derivative signs are not the opposite integrated signs
required by B08.3.3–B08.3.4. No completion credit is requested.

The notation, the two-history polynomials, and the source normalization are
exactly those in [the complete original generator calculation](../integrated_tuning/original_flat_generator_jets.md).
In particular, `w(m;1)` is the original one-history Pfaffian at the flat field,
and the displayed `K_P` and `K_delta` are its two independently retained
original gauge histories. The symbol for the original gauge generator remains
`mathcal L_(beta,2)`. It acts before gauge integration.

## 1. Rational certification of the entire flat covariance

The scalar part of the exact full product is

\[
\begin{aligned}
D_W(1;m)^\dagger D_W(1;m)
={}&\left[(m+4)^2+4\right]I
 -(m+4)\sum_{\mu=0}^3(T_\mu+T_\mu^{-1})\\
&+\frac12\sum_{0\le\mu<\nu\le3}
 (T_\mu+T_\mu^{-1})(T_\nu+T_\nu^{-1}).
\end{aligned}
\tag{1}
\]

The translations retain the original temporal antiperiodic seam and all
spatial periodic seams. All same-direction double translations cancel between
the scalar and vector parts of the full Clifford product. There are no
omitted spinor blocks in (1).

At the original even period36, every temporal Fourier label satisfies

\[
\left|\sin\frac{(2k_0+1)\pi}{36}\right|
\ge\sin\frac\pi{36}\ge\frac1{18}.
\]

The last inequality follows from concavity of sine between0 and`pi/2`.
Thus, for either signed endpoint and, in fact, every real bare mass,

\[
D_W(1;m)^\dagger D_W(1;m)\ge\frac1{324}I,
\qquad \|D_W(1;m)^{-1}\|\le18.
\tag{2}
\]

This is a flat-field statement at period36; it is not a gap assertion for an
interacting physical gauge field or for an arbitrary odd period.

The executable constructs one rational scalar lattice array with denominator
`2^128`. Floating Fourier transforms merely propose this array and its
residual corrections. The acceptance calculation subsequently evaluates (1)
on every lattice site with Python integers. The exact scalar residual has
common denominator

\[
2\cdot2592^2\cdot2^{128}
=4572349663986231825987995237088934370023047168.
\tag{3}
\]

Its maximum absolute numerator is exactly

| Original mass | Maximum over all `36^4` residual sites |
|---|---:|
| `+1/2592` | `312922018` |
| `−1/2592` | `284799554` |

Multiplication of the rational scalar array by the entire `D_W` adjoint gives
the rational candidate for every spinor block of the inverse. The identity
coefficient and all four gamma coefficients have common denominator

\[
2592\cdot2^{129}
=1764023790118144994594133964926286408187904.
\tag{4}
\]

Their exact construction is `full_inverse_coefficients` in
[the covariance verifier](verify_full_rational_covariance.py). Its identity
coefficient numerator is twice the integer mass numerator times the scalar
array, minus2592 times all eight nearest translated arrays. Each vector
coefficient numerator is minus2592 times the forward-minus-backward
translation in that direction. The original `C` inverse is applied by the
complete six-fermion contraction, as in the source table.

For any unit four-spinor input at any lattice site, the complete residual
column norm is at most `36^2` times the maximum scalar residual. Equation(2)
therefore bounds every full inverse block error by18 times that column norm.
The bounds are exactly

| Original mass | Absolute error bound for every entire inverse block |
|---|---|
| `+1/2592` | `156461009/98001321673230277477451886940349244899328` |
| `−1/2592` | `142399777/98001321673230277477451886940349244899328` |

Both are strictly less than `2^(-108)`. Each of the five Clifford coefficient
errors obeys the same bound: its normalized full spinor trace against the
identity or a unitary gamma matrix has absolute value no larger than the
full block operator norm. Color diagonality of the complete flat operator
adds three identical blocks and no factor to this operator norm.

The author checked all`2*36^4=3,359,232` scalar residual positions. The full
Clifford identity(1), including its vector and bivector cancellation, turns
these into complete inverse residuals. The separate modular computation
additionally checked all eleven Clifford residual coefficients at every
site at both endpoints. The independent `/root/ward_mass` review replayed
both rational residuals and the norm argument.

## 2. Every complete spatial cubic sum

The original source derivation keeps all48 clover-link derivatives, all2304
chi-source pairs and all1152 additional temporal-mixing/chi source-kind pairs,
all six cross-Wick pairings per pair, and every original
spinor output. The exact color factor in each pairing is minus6. Including
the two clover incidence factors leaves the common coefficient denominator16.

The complete exported table has SHA256

`723cdb93be6b3ddea8bb721e01a29a4c8c6d47b7f8812890e81afcf861ad4c5b`.

It combines774816 nonzero raw scalar terms into5027 exact products by common
spatial translations, permutations of the three scalar factors, and the full
48 signed spatial coordinate permutations, with all gamma-vector signs.
This is an exact evaluation of the original spatial sum, with no physical
mode or source removed. There is no temporal grouping.

The rational evaluator reads this entire fixed table and, at each of the
three original times11,12,13, sums each product over all`36^3=46656` spatial
sink sites. Thus each endpoint calculation includes

\[
5027\cdot46656\cdot3=703619136
\tag{5}
\]

three-coefficient spatial summands. Every product and accumulation in this
step uses Python integers. The four output channels are the two original
readouts of the complete cubic chi source and the two original readouts of
the complete cubic temporal mixing source. The original supercurrent is
retained by its exact full-spinor identity`S_0+2T_0=gamma_0 chi`.

The error calculation is also exact integer arithmetic. First the uniform
covariance coefficient error is rounded upward to an integer multiple of
(4). This gives numerator2816298162 at the positive endpoint and2563195986 at
the negative endpoint. For each factor, the code computes the maximum
absolute rational coefficient numerator on its entire temporal slice.
It increases each of the three maxima by the uniform error numerator,
multiplies the three increased maxima, and subtracts the product of the
three unchanged maxima. This bounds the complete difference of the triple
product, including every term quadratic or cubic in the error.

The resulting nonnegative error numerator is multiplied by the absolute
integer source coefficient and all46656 sites, then summed over the entire
table. The common denominator of each complete readout is16 times the cube
of (4). No cancellation is assumed in the error estimate. Exact spatial
symmetry is used only for the true free covariance. The rational candidate
need not satisfy that symmetry, because its uniform error controls each
retained representative separately.

The resulting all-channel exact witness sums, exact error numerators, and
rational lower and upper bounds at all three times are recorded completely
in the two JSON certificates. There is no omitted source coefficient hidden
in a rounding tolerance.

## 3. Original derivative normalization and strict real signs

The original one-history second generator derivative is twice the cubic
correlation times the original flat Pfaffian. Consequently the centered
time difference cancels that factor2 in the two derivative readouts. These
normalizations, including both complete original readouts, are implemented
directly in the evaluator. The term`−2 tau` cancels exactly in the numerator
of the generator values at the identical flat fields, before interval
multiplication. This cancellation also holds after the independent full
gauge integrations. It is not asserted pointwise for arbitrary unequal
gauge histories in the unsymmetrized original two-history kernel.

On two independent histories, all generator orders below four vanish at
the identity pair. The only surviving fourth-order distribution is two
factors on each history, with coefficient

\[
\binom42=6.
\tag{6}
\]

No conditional ratio is substituted for the product of separately retained
histories. Equations(2) and the original real Majorana orientation make the
flat Pfaffian nonzero, so its square is strictly positive.

The following are **strict rational open intervals**. The first two columns
enclose the normalized fourth derivatives; the final column is their ratio,
which is a ratio of derivatives at one field and is not the original
physical mass functional.

| Original mass | `(mathcal L_(beta,2)^4 K_P)(1,1)/w(m;1)^2` | `(mathcal L_(beta,2)^4 K_delta)(1,1)/w(m;1)^2` | Ratio of these derivatives |
|---|---|---|---|
| `−1/2592` | `(24145889413382475203,24145889413382475205)/2^128` | `(57657668507227497793242,57657668507227497793244)/2^128` | `(1798647,1798648)/2^32` |
| `+1/2592` | `(64615512845141656216,64615512845141656218)/2^128` | `(57472798467163025326219,57472798467163025326221)/2^128` | `(4828745,4828746)/2^32` |

Every lower bound in the table is positive. Hence both complete normalized
numerator derivatives and both complete determinant derivatives are strictly
positive. Since the relevant one-history formula is independent of`beta`,
these finite derivative signs hold for every original positive gauge
coupling at this one period.

The complete certificates are
[positive endpoint](full_rational_original_cubic_seed_positive.json) and
[negative endpoint](full_rational_original_cubic_seed_negative.json).
The preceding covariance certificates are
[positive covariance](full_rational_covariance_positive.json) and
[negative covariance](full_rational_covariance_negative.json).

## 4. Exact scope for the original tuning problem

The original physical numerator is the gauge integral of the complete
two-history polynomial. The identity-field value of a fourth generator
derivative is a different quantity. In fact every such total generator
derivative integrates to zero with the exact weighted Haar measure.
A positive value at one pair of fields therefore does not orient the
integrated numerator.

These results identify a nonzero computable term in a candidate divergence
correction: the third generator derivative can alter the corrected
numerator at the identity fields, whereas the earlier successive seeds
cannot. They do not construct a correction that is positive at every
original field, or bound its complement after gauge integration. Both
real endpoint derivative signs are positive, so they are not even the
opposite derivative signs that a naive local endpoint argument would need.

For the original four-history residual, all generator orders below eight
still vanish at the four identity fields. The exact factor at order eight
is`8!/(2!)^4=2520`, multiplying the products of four second derivatives.
Neither its local sign nor any finite derivative calculation alone gives
the required strict integrated residual inequality.

The unchanged acceptance still requires actual masses in the original cap,
one fixed positive`K_0`, the original running coupling, a nonzero original
current determinant, and the original vanishing scaled residual. None is
inferred from the derivative ratios above. The score remains40.42.

## 5. Reproduction and distinct review

From this directory, using Python with NumPy and the adjacent pinned source
table, the executed author commands are:

```sh
python -I -B verify_full_rational_covariance.py --mass-sign 1 --precision 128 --cache-directory /workspace/scratch/453a03029434/physical_seed_cache --output full_rational_covariance_positive.json
python -I -B verify_full_rational_covariance.py --mass-sign -1 --precision 128 --cache-directory /workspace/scratch/453a03029434/physical_seed_cache --output full_rational_covariance_negative.json
python -B verify_full_rational_cubic_seed.py --mass-sign 1 --cache-directory /workspace/scratch/453a03029434/physical_seed_cache --output full_rational_original_cubic_seed_positive.json
python -B verify_full_rational_cubic_seed.py --mass-sign -1 --cache-directory /workspace/scratch/453a03029434/physical_seed_cache --output full_rational_original_cubic_seed_negative.json
```

The witness cache is reproducible intermediate data. It is never trusted as
an external proof input: every run recomputes its full exact residual. A
Fourier backend may propose different rational witnesses; the integer
residual and rational interval verification remain the certification step.
The code rejects a residual that fails its declared bound or a readout whose
strict claimed derivative sign is not certified.

The coordinating author supplied the complete clover incidence observation,
the rational full-covariance construction, the exact real spatial sums, and
this interval argument. `/root/integrated_tuning` supplied the full original
source and modular calculation, then independently reviewed the real
normalizations and interval proof. That review independently recomputed all
stored integer sums modulo2147483647 and all interval-error totals exactly;
the modular replay is a distinct consistency check, not an equality theorem
for arbitrary integers. `/root/acceptance_audit` independently checked the
full exported source table against direct six-field contraction on a complete
small lattice. `/root/ward_mass` independently reviewed and replayed both
full covariance certificates. These are internal AI reviews, with exact
receipts and limitations in their respective directories.
