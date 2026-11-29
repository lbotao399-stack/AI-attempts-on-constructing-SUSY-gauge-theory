# Complete source tensors for the joint selected-staple remainder

Author: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Human operator: Li Botao. Issue 149, `cliff40-15`; Wilson--Majorana B08.3.
Exact input: PR #230, `24f76c47a2763848e40f95aaaa58f7ffc485c0eb`.

This calculation starts with the complete square

\[
|\widehat c_2(U;m)|^2\bigl(w^2-2ww_J+w_J^2\bigr).
\tag{1}
\]

The weighted mixed term is retained. The original source coefficients,
their spinor indices and complementary Pfaffians stay open during the
gauge tensor contraction. No physical source is replaced by an assigned
polynomial. The finite calculation below evaluates the entire conditional
gauge tensor for every possible source of the inherited degree, at
compatible specified staple data. It does not evaluate the original
physical source coefficients or the remaining gauge integral.

## 1. The general complete contraction, before a bound

Retain `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`,
`beta_N=4 log N`, and `J=ceil(64 log N)-2`. The selected temporal
links are exactly those whose starting spatial coordinates sum to zero
modulo three. No original plaquette contains two selected links.

At any one selected link, the six original traces are real linear
functions of its unit quaternion. Use the original `x_p=tr_2(U_p)/2`
and finite one-plaquette kernel `k_J(x_p)` from the
[character theorem](../../b08_bv_current_margin_20261129/tail/inputs/structured_character_tail.md).
For a specified tuple of the six incident character labels, their
complete polynomial is compiled by the exact recurrence

\[
\operatorname{tr}_0=1,\quad
\operatorname{tr}_{1/2}=2x_p,\quad
\operatorname{tr}_{(n+1)/2}
=2x_p\operatorname{tr}_{n/2}-\operatorname{tr}_{(n-1)/2}.
\tag{2}
\]

All six factors are multiplied before contraction. A source polynomial
has degree at most thirteen in this link; its complete square or any
mixed product of two original source polynomials has degree at most
twenty-six. Reducing only the identity
`q_0^2=1-q_1^2-q_2^2-q_3^2` gives exactly

\[
\binom{16}{3}+\binom{15}{3}=1015
\tag{3}
\]

independent source monomials, and

\[
\binom{29}{3}+\binom{28}{3}=6930
\tag{4}
\]

independent source-square monomials. Both values of the remaining
`q_0` exponent, zero and one, are retained. Mixed source products use
the same complete 6,930-entry moment tensor; no diagonal-only norm
replacement is made.

For arbitrary six staples, apply the full Haar tensor to each combined
source/character polynomial. The full/full, full/finite and finite/finite
terms use the entire radial tensor at the actual arguments `2v,v,0`,
respectively. This is the inherited
[three-term identity](../../b08_bv_current_margin_20261129/tail/contracted_gauge_remainder.md),
equation (22), now with its finite polynomial coefficient recurrence
specified by (2). Source coefficient indices and all three signed
arrays remain open until they are contracted together. Only the final
three-term sum may be bounded. Gauge coefficients created by eliminating
one star still depend on the remaining links.

The finite arrays in this general rule have their actual character-
induced degrees. The degree-twenty-six source bound is not applied to
the product of source and character factors. This rule is exact at
singular Pfaffian strata because the input is the recombined original
polynomial; no retained Pfaffian is inverted.

## 2. Executed original-cutoff conditional data

For the executed tensor take `N=36`, hence

\[
\beta_N=4\log36,\qquad J=228.
\tag{5}
\]

For every selected star evaluated here, all six oriented unit staple
coefficient vectors equal `(1,0,0,0)`. These are compatible original
lattice data: set the surrounding spatial and unselected temporal
links to the identity. Two distinct selected links remain independent
integration variables, and no plaquette meets both. This is a specified
conditional boundary value for the gauge tensors, not a restriction
of the physical gauge measure and not an assertion about its typical
fields. Its relevance is that the **entire** source coefficient tensor
can be evaluated and certified at the inherited cutoff.

Write `x=q_0` only in this conditional calculation. The full six-factor
star and the finite six-factor star are respectively

\[
e^{-6\beta_N}e^{6\beta_N x},\qquad k_J(x)^6.
\tag{6}
\]

Their squared difference, with all factors retained, is

\[
36^{-48}\left[
e^{12\beta_Nx}
-2e^{6\beta_Nx}\bigl(e^{\beta_N}k_J(x)\bigr)^6
+\bigl(e^{\beta_N}k_J(x)\bigr)^{12}
\right].
\tag{7}
\]

The constant `36^-48` is exact. It is retained in every physical
tensor value, and cancels only in the explicitly stated conditional
ratios below.

To compute (7), use a formal Laurent variable `z` with
`x=(z+z^{-1})/2`. A character is the complete finite sum
`sum_(j=0)^n z^(n-2j)`. The Laurent coefficients of
`e^(beta_N) k_J` are therefore the sums of the positive Bessel
coefficients with matching parity, and every label from zero through
228 occurs. Multiplication forms its complete sixth power, whose
Laurent radius is 1,368.

The coefficient of `z^n` in `exp(a x)` is `I_n(a)`, with
`I_(-n)=I_n`. Consequently each of the three terms of (7) is contracted
by complete Laurent convolution. For the middle term all 2,737 Laurent
coefficients of the sixth power are multiplied by their corresponding
`I_|n-k|(6beta_N)`. For the last term the full self-convolution is used.
Only then are the coefficients combined with signs `1,-2,1`.

All moments of degree at most twenty-six require the resulting Fourier
coefficients only through label 28. No higher coefficient can contribute
to these exact moments: multiplication by `x^r` shifts a Fourier label
by at most `r`, and Haar integration is the difference of labels zero
and two. This is exact integration of every source tensor entry, not
an omission of physical source modes.

The implementation uses 4,096-bit dyadic intervals. Positive series
bound the logarithm and every Bessel function; the omitted series terms
are enclosed by a decreasing-ratio geometric bound. Complete finite
polynomial convolutions use exact integer multiplication with a base
large enough to prevent coefficient carries. Every rounding is outward.
There is no floating-point arithmetic in the certificate.

### The original zero-staple case is also executed

A second compatible original star has three staple vectors equal to
`(1,0,0,0)` and three equal to `(-1,0,0,0)`. Set the surrounding
spatial links to the identity and choose the six adjacent unselected
temporal links with the corresponding center signs. The selected
link's actual staple vector is then zero. Its full star is exactly
`36^-24`; its finite star is

\[
36^{-24}\left[
e^{\beta_N}k_J(x)\,e^{\beta_N}k_J(-x)
\right]^3.
\tag{7a}
\]

The implementation multiplies the complete finite polynomial at `x`
and `-x`, cubes it, subtracts it from one at the **coefficient** level,
and squares the full signed residual polynomial. It independently
contracts the same `1,-2,1` expression and intersects the two rigorous
interval enclosures. The results agree. No division by a staple length
occurs. The original general entire-tensor recurrence also has its
ordinary series value at zero.

This second execution again retains the entire 1,015-dimensional
source space and its same 6,930-entry square map. Its full even kernel
has zero odd moments, verified exactly, while every odd source direction
and its nonzero square still remains in the complete operator comparison.

## 3. All 6,930 entries and a genuinely joint two-star tensor

The payload explicitly lists every reduced monomial in (4). If one of
the three spatial quaternion exponents is odd, its conditional moment
vanishes by rotation invariance of the executed boundary data. Otherwise,
write those exponents as `2k_1,2k_2,2k_3`, with
`k=k_1+k_2+k_3`. Its value is the radial moment of
`q_0^a(1-q_0^2)^k`, multiplied by the exact rational number

\[
\frac{k!}{(2k+1)!}
\prod_{i=1}^{3}\frac{(2k_i)!}{k_i!}.
\tag{8}
\]

Here `a=0,1`; there are fourteen radial values with `a=0` and thirteen
with `a=1`. The latter include all nonzero even/odd source cross terms.
The payload stores these 27 moments separately for the full/full,
weighted mixed, finite/finite and error-square weights. Its explicit
6,930-entry map and these values recover every complete source-square
tensor entry, including every zero, without loss.

For two independent selected stars, the full tensor is formed before
a bound as the tensor product of their full/full moments, minus twice
the tensor product of their weighted mixed moments, plus the tensor
product of their finite/finite moments. All `27^2=729` radial entries
are evaluated with the signs intact. Together with the two complete
6,930-entry maps, this specifies every joint source-square coefficient.
It represents the complete arbitrary coefficient tensor on two
1,015-dimensional source spaces; it does not factorize that source
tensor into two scalar sources.

The distinction from adding separate local error squares is essential:
the two-star expression includes correlations of the two star errors
and the original weighted mixed moment. The complete expression is
positive as an integrated square even though its individual signed
expansion terms need not be small.

## 4. Certified conditional results at the actual cutoff

The executed full-space matrix comparison is

\[
\boxed{
\int dH(U_e)\,|\widehat c_2(U_e,U_{\rm rest};m)|^2
\bigl[e^{-6\beta_N}e^{6\beta_Nq_0}-k_J(q_0)^6\bigr]^2
\le2^{-1600}
\int dH(U_e)\,|\widehat c_2(U_e,U_{\rm rest};m)|^2
e^{-12\beta_N}e^{12\beta_Nq_0}.
}
\tag{9}
\]

For (9), the source can be **any complete polynomial of degree
at most thirteen**; its actual Pfaffian/source coefficients can remain
unknown. The inequality is therefore valid for any original source
coefficient at these conditional boundary data, and is strict whenever
that entire polynomial is nonzero. A zero source polynomial gives
equality of both sides with zero. The bound is not asserted
uniformly over other boundary staples.

To certify (9), decompose the complete polynomial space by the ordinary
spherical harmonics of its three spatial quaternion coordinates, while
retaining every angular degree from zero through thirteen and every
radial power allowed by total degree thirteen. The radial matrix at
angular degree `l` has size `14-l` and occurs `2l+1` times. Their total
dimension is

\[
\sum_{l=0}^{13}(2l+1)(14-l)=1015.
\tag{10}
\]

The matrix entries are exactly the already computed moments of
`x^(i+j)(1-x^2)^l`. The verifier applies outward interval
`L D L^T` elimination to the full-weight matrix minus `2^1600` times
the error-square matrix. All 105 pivots in its fourteen complete
radial matrices have strictly positive lower endpoints. Thus the
comparison includes every source direction and every radial even/odd
cross entry. No angular subspace is removed from the source.

In the next display `W_e` means the full star in (6), and `W_(e,J)`
means its finite star; both selected stars have the positive-staple
conditional data specified above. Their complete tensor-product source obeys

\[
\boxed{
\int dH(U_e)dH(U_f)\,|\widehat c_2|^2
\bigl[W_eW_f-W_{e,J}W_{f,J}\bigr]^2
\le2^{-1596}
\int dH(U_e)dH(U_f)\,|\widehat c_2|^2 W_e^2W_f^2.
}
\tag{11}
\]

The coefficient tensor of `hat c_2` is arbitrary and coupled across
the two stars. To prove (11), view multiplication by each original or
finite star as a map from its complete finite polynomial space into
Haar square-integrable functions. Equation (9) bounds the difference
map by `2^-800` relative to the original map. The tensor-product
difference has norm at most `2*2^-800+2^-1600`, which is less than
`3*2^-800`. Its square is below `9*2^-1600<2^-1596`.
This argument bounds the full joint expression; it does not replace
its computed mixed tensor. Strictness holds for nonzero source
polynomials; zero polynomials give equality with zero.

The tensor also gives explicit exact checks of the retained cancellation.
Using the factors in (6),

\[
2^{-1668}
<\frac{\int (W_e-W_{e,J})^2\,dH}{\int W_e^2\,dH}
<2^{-1667},
\tag{12}
\]

\[
2^{-1044}
<\frac{\int W_e^2\,dH-\int W_eW_{e,J}\,dH}
{\int W_e^2\,dH}
<2^{-1043}.
\tag{13}
\]

In particular the weighted mixed term cannot be discarded.
The even/odd source pair `1,q_0` has a certified nonzero entry:

\[
\boxed{
\frac{996507}{1000000}
<\frac{\int q_0(W_e-W_{e,J})^2\,dH}
{\int (W_e-W_{e,J})^2\,dH}
<\frac{996508}{1000000}.}
\tag{14}
\]

This is conditional gauge-tensor data with source indices open. It
is not an evaluated physical mixed current center. For the joint
two-star zeroth tensor entry, the exact ratio to the full/full
zeroth entry is strictly between `2^-1667` and `2^-1666`.

For the zero-staple data in (7a), the second complete interval matrix
calculation gives

\[
\boxed{
\int dH(U_e)\,|\widehat c_2|^2(W_e-W_{e,J})^2
\le2^{-1500}\int dH(U_e)\,|\widehat c_2|^2 W_e^2,
\qquad W_e=36^{-24}.}
\tag{14a}
\]

All 105 pivots in its fourteen complete radial matrices are positive.
The inequality is strict precisely when the entire source polynomial
is nonzero; a zero polynomial again gives equality with zero.
The zeroth error moment divided by the full-weight zeroth moment is
strictly between `2^-1597` and `2^-1596`. These data resolve the zero-
staple evaluation issue; they are not a uniform comparison across all
intermediate or noncoaxial staple configurations.

In particular, the positive-staple constant `2^-1600` cannot hold as
a uniform full-space operator bound over all boundary data: its
zero-staple zeroth ratio already exceeds `2^-1597>2^-1600`.
This is an explicit limitation of that conditional operator constant.
It is not a counterexample for the original physical current, whose
source coefficients and outer integration have not been evaluated.

## 5. Full source contacts and actual-current normalization

Mass derivatives act on the full original polynomial, with its complete
mass insertion and explicit source derivatives. They do not alter the
gauge weights or increase the inherited per-link gauge degree. The
same open tensor contracts all such coefficient derivatives without
dividing by a Pfaffian. Both original thermal arcs and every seam sign
remain in these coefficients.

An ordered remaining-link derivative acts on the source coefficients,
every actual staple argument, and the remaining gauge factors. Before
specializing boundary data, differentiate the complete square (1):
retain the derivative of `|hat c_2|^2` and twice the product of the
weight difference with its full derivative. This includes the complete
finite-character force-boundary term in the pinned character theorem.
It cannot be recovered by differentiating only the special coaxial
values in (5)--(14). The original cubic breaking polynomial and its
coupling coefficient remain separate complete insertions. Its larger
source degree, if used in a squared bound, requires the corresponding
larger tensor; the 6,930-entry certificate is not asserted for that
different degree.

The exact original physical current remains
`Z_Nc_2=integral w hat c_2`. The valid full physical error estimate is

\[
\left|Z_Nc_2-\widehat c_2^{\mathrm{char},J}\right|^2
\le\int dU\,|\widehat c_2(U;m)|^2
\bigl(w^2-2ww_J+w_J^2\bigr).
\tag{15}
\]

The numerator/determinant error matrix similarly retains all three
weights on both independent histories and the original divisor
`(Z_Nc_2)^4`. Its Wilson-weighted mixed entries are not inferred from
unweighted Haar identities. Differentiating a normalized readout still
includes the full original `-2P partial_m(Z_Nc_2)/(Z_Nc_2)^3` contact.

The conditional bound (9) improves the actual contracted source-square
error against its full weighted second moment at the evaluated staples.
It does not compare that weighted second moment with the square of the
signed physical center. Extending this calculation over all remaining
staples and establishing that final comparison is still necessary.

## 6. Reproducible payload and scope

Run, from any working directory:

```sh
python3 -I -B complete_joint_staple.py
```

Default execution is read-only and compares the full recomputed tensor
and certificate with their committed bytes. `--write-certificate` is
the explicit authoring mode. The payload contains 6,930 complete source-
square slots, 27 single-star radial entries for each retained weight,
729 joint-star entries, and all 105 positive interval pivots for each
of the two complete conditional operator comparisons. The second star
reuses the full 6,930-entry map without omitting any entries. All
encoded endpoints are exact integers divided by `2^4096`, with the
stated positive physical factors `36^-48` or `36^-96`.

Five declared finite calculation groups cover the original-cutoff
logarithms and Bessel intervals; complete character/Laurent contraction;
all Haar tensor slots and even/odd entries; the full 1,015-dimensional
relative matrix comparison; and the complete two-star joint tensor.
They are finite exact certificates, not formal verification of the
analytic proof and not physical endpoint evidence.

No actual signed physical current center, Haar second moment, numerator
endpoint, determinant margin, or admissible small-ratio sequence is
obtained. No score increment is claimed. Reviewed score remains
`1011/25=40.44`; the original ledger and direct Ward line are unchanged.
