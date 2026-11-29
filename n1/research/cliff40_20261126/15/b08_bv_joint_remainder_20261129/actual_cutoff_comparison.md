# Exact actual-cutoff comparisons without changing the physical normalization

Authors: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`
(tail and zero-staple consequences) and `/root` (independent positive-tail
calculation and full-source derivation). Human operator: Li Botao.
Input: PR #230, `24f76c47a2763848e40f95aaaa58f7ffc485c0eb`.

These are fixed-period comparisons at the original `N=36`,
`beta_N=4 log36`, `J=228`. The cutoff is unchanged. The exact joint
source-square tensors are computed separately in `staple/`; the global
relative-weight estimate below is a reference bound, not a replacement
for those contractions or a physical-current normalization certificate.

## 1. Independent positive-series bound for the actual omitted tail

The original positive one-plaquette coefficient mass is exactly

\[
q_{36,228}=\frac{2}{36^4\beta_{36}}
\sum_{n=229}^{\infty}(n+1)^2I_{n+1}(\beta_{36}).
\tag{1}
\]

The factor `exp(-beta_36)=36^-4` is exact. Comparing each positive
term in the Bessel series at consecutive orders gives, for `n>=229`,

\[
\frac{(n+2)^2I_{n+2}(\beta_{36})}
{(n+1)^2I_{n+1}(\beta_{36})}
\le\frac{\beta_{36}(n+2)}{2(n+1)^2}
<\frac{15\cdot231}{2\cdot230^2}
<\frac1{30}.
\tag{2}
\]

Indeed, the ratio of the order-`n+2` and order-`n+1` summands with
the same nonnegative series index is
`beta_36/[2(k+n+2)]`; its weighted mean is at most
`beta_36/[2(n+2)]`. The remaining rational factor decreases with `n`.

The independent verifier uses 64 positive logarithm terms for each
of `log2` and `log(3/2)`, with geometric tails, followed by 33 positive
terms for `I_230(beta_36)/beta_36`, with its decreasing-ratio tail.
It does not subtract a retained coefficient sum from one. All numbers
are exact fractions. It certifies

\[
\begin{aligned}
\frac{1083269}{10^6}\,2^{-832}
&<\frac{2\cdot230^2I_{230}(\beta_{36})}{36^4\beta_{36}}
<q_{36,228}\\
&<\frac{30}{29}
\frac{2\cdot230^2I_{230}(\beta_{36})}{36^4\beta_{36}}
<\frac{1120624}{10^6}\,2^{-832}
<2^{-831}.
\end{aligned}
\tag{3}
\]

In particular `2^-832<q_(36,228)<2^-831`. This independently confirms
the staple author's retained-coefficient-complement calculation.

## 2. Full-gauge-domain source-weighted comparisons at N=36

Every original plaquette weight is at least `36^-8`. Since

\[
36^8<2^{42},\qquad 6\cdot36^4=10077696<2^{24},
\tag{4}
\]

the relative one-plaquette error is strictly less than `2^-789`.
Multiplying the complete intervals for all original factors, and
using the positive binomial bound, gives

\[
\begin{aligned}
\frac{|w-w_J|}{w}
&\le (1+36^8q_{36,228})^{6\cdot36^4}-1\\
&\le\frac{6\cdot36^4\,36^8q_{36,228}}
{1-6\cdot36^4\,36^8q_{36,228}}
<2^{-764}.
\end{aligned}
\tag{5}
\]

Thus every complete original source, at every mass in the prescribed
window, has

\[
\int dU\,|\widehat c_2(U,m)|^2(w-w_J)^2
\le 2^{-1528}
\int dU\,|\widehat c_2(U,m)|^2w^2.
\tag{6}
\]

The inequality is strict for a nonzero source polynomial. The right
side is the actual gauge-weighted source second moment. It has not
been replaced by the square of the integrated current.

For the two independent physical histories there are `12*36^4`
factors, strictly fewer than `2^25`. The same calculation gives

\[
\left|w(U_1)w(U_2)-w_J(U_1)w_J(U_2)\right|
<2^{-763}w(U_1)w(U_2).
\tag{7}
\]

Apply (7) to every real linear combination of the complete original
paired numerator and determinant kernels. Its source-weighted error
Gram is bounded, in positive-semidefinite order, by `2^-1526` times
the full paired Gram with weight `w(U_1)^2w(U_2)^2`, divided by the
unchanged actual `(Z_N c_2)^4`. All signed mixed entries remain in
both matrices. The physical errors retain `(Z_N c_2)^2` as their
divisor. No two histories are identified.

The remaining physical estimate is the comparison of that weighted
source moment or Gram with the same actual integrated current.
Equations (5)--(7) do not provide it and do not locate a physical mass.

## 3. Stronger complete-source consequence at the executed zero staple

At the compatible three-positive/three-negative identity staple,
the full star is the constant `36^-24`. The executed complete
tensor in `staple/complete_joint_staple_tensor.json` proves

\[
2^{-1597}<
\frac{\int dH(U_e)\,(W_e-W_{e,J})^2}{36^{-48}}
<2^{-1596}.
\tag{8}
\]

Here `W_e,W_(e,J)` have exactly the meanings in the staple proof.
The entire degree-at-most-thirteen polynomial space has the exact
point-evaluation bound

\[
|\widehat c_2(U_e,U_{\rm rest};m)|^2
\le1015\int dH(V_e)\,
|\widehat c_2(V_e,U_{\rm rest};m)|^2.
\tag{9}
\]

To prove it, use all matrix coefficients of every representation
with labels zero through thirteen, normalized by Haar orthogonality.
Unitarity of each complete representation makes the sum of their
pointwise squared norms equal to

\[
\sum_{n=0}^{13}(n+1)\operatorname{Tr}(I_{n+1})
=\sum_{n=1}^{14}n^2
=1015.
\tag{10}
\]

Cauchy--Schwarz on this whole coefficient array proves (9).
Every source direction, even and odd, occurs; the argument removes
none of the original coefficients or spinor outputs.

Multiply (9) by the nonnegative squared star remainder and integrate.
Using the exact constant full weight and (8) gives

\[
\begin{aligned}
&\int dH(U_e)\,|\widehat c_2|^2(W_e-W_{e,J})^2\\
&\quad\le 2^{-1586}
\int dH(U_e)\,|\widehat c_2|^2W_e^2,
\end{aligned}
\tag{11}
\]

strictly for a nonzero complete source, because `1015<2^10`.
This improves the separate `2^-1500` interval-matrix certificate
using its already evaluated zeroth tensor entry and the complete
point-evaluation norm. No new matrix elimination is claimed at
exponent 1586. Equation (11) applies only to this specified zero-staple
boundary; (6) has the stated entire-gauge-domain scope at `N=36`.

All results in this note are at the original fixed cutoff. None is
an all-period actual-current margin or an admissible small-ratio
sequence. Complete mass and source contacts remain inside the
polynomial. Force/cubic sources of larger link degree require their
corresponding complete tensors. Direct Ward and the ledger remain
unchanged; new completion credit is zero.
