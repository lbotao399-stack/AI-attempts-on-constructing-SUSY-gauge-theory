# Independent review of the full flat thermal covariance certificate

28 November 2026. Human operator: Li Botao. Independent internal AI
reviewer: ChatGPT, GPT-6 Astra Pro, `/root/ward_mass`.
Author reviewed: `/root`. Scientific input:
`db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

Reviewed checker:
`../complete_seed/verify_full_rational_covariance.py`, SHA-256
`472c13651f746d340b78a8662ac145e8f5406f34c1212973516a28e970327438`.
The separate replay receipt is
`full_rational_covariance_review_replay.json`.

## Exact full-matrix algebra

At the actual identity link configuration, the original complete
thermal shifts commute, including their temporal seam signs. Direct
Clifford multiplication gives

\[
\begin{aligned}
D_W(m)^\dagger D_W(m)
={}&\left[(m+4)^2+4\right]I
 -(m+4)\sum_{\mu=0}^3(T_\mu+T_\mu^\dagger)\\
&+\frac12\sum_{\mu<\nu}
(T_\mu+T_\mu^\dagger)(T_\nu+T_\nu^\dagger).
\end{aligned}
\]

Every same-direction second shift cancels between the scalar Wilson
part and the Clifford part. All six mixed direction pairs, with their
four sign choices each, remain. The author's exact residual implements
this formula with denominator
\(2\cdot2592^2\cdot2^{128}\). Its `numpy` arrays have Python-integer
entries, so these residual operations have no fixed-integer overflow.

The scalar rational column H has denominator \(2^{128}\). Its proposed
complete inverse column is exactly \(D_W^\dagger H\), whose identity
coefficient and all four Clifford coefficients are

\[
\left[m+4-\frac12\sum_\mu(T_\mu+T_\mu^\dagger)\right]H,
\qquad
-\frac12(T_\mu-T_\mu^\dagger)H.
\]

These are precisely the five integer arrays returned by
`full_inverse_coefficients`, with their common denominator
\(2592\cdot2^{129}\). The full four-spinor matrix is assembled by the
complete identity and gamma matrices. The adjoint-color factor is the
full three-dimensional identity; it contributes no norm multiplier.

The code's forward temporal shift negates the final time slice after
rolling by minus one; the backward temporal shift negates the initial
slice after rolling by plus one. Those are exactly the two original
antiperiodic seam crossings. Mixed-direction shifts preserve them.

## Uniform error for every full block and every Clifford coefficient

For every original antiperiodic temporal momentum at N=36,

\[
p_0=\frac{(2k+1)\pi}{36},\qquad
|\sin p_0|\ge\sin(\pi/36)\ge\frac1{18}.
\]

The last inequality is the concavity bound
\(\sin x\ge2x/\pi\) on \([0,\pi/2]\). Consequently every complete
momentum matrix satisfies

\[
\sigma_{\min}(D_W(m))^2
=\left[m+\sum_\mu(1-\cos p_\mu)\right]^2
 +\sum_\mu\sin^2p_\mu
\ge\frac1{18^2}.
\]

All \(36^4\) momentum labels are included. The conclusion is valid
for both signed endpoints without a mass-sign assumption.

If the largest absolute scalar residual coordinate is r, then the
residual applied to a unit spinor/color source at the origin has norm
at most \(36^2r\), because \(\sqrt{36^4}=36^2\). Multiplication by
the exact inverse gives a full column error at most \(18\cdot36^2r\).
Restricting its output to any site gives the same bound on that site's
entire spinor/color block. This is a block-operator bound for arbitrary
unit source spinors, not a selected spinor entry.

For each of the five complete Clifford coefficients, unitarity of the
identity/gamma matrix gives

\[
\left|\frac14\operatorname{tr}_4(\gamma_\mu\,\mathrm{error})\right|
\le\|\mathrm{error}\|,
\qquad
\left|\frac14\operatorname{tr}_4(\mathrm{error})\right|
\le\|\mathrm{error}\|.
\]

There is no missing factor of four in the individual coefficient
error. A subsequent sum of several coefficient terms still needs its
own full coefficient budget. Multiplication by the original unitary
charge-conjugation inverse preserves the full block norm and its odd
source ordering must remain in the actual Wick contraction.

## Independent execution and accepted scope

I imported the pinned checker and independently ran `verify` for both
mass signs with the existing exact rational witness caches. Both outputs
equaled the author's corresponding JSON exactly. This replay checked
\(2\cdot36^4=3,359,232\) exact residual coordinates.

\[
\begin{array}{c|c|c}
m&\text{largest integer residual}&\text{full block error bound}\\\hline
1/2592&312922018&
156461009/98001321673230277477451886940349244899328\\
-1/2592&284799554&
142399777/98001321673230277477451886940349244899328
\end{array}
\]

Both rational error bounds are strictly smaller than \(2^{-88}\).
The floating Fourier solve only proposes H; the exact complete residual
and the proved thermal gap certify these results. The witness is for
the complete original flat-field N=36 matrix with 20,155,392
site-spin-color coordinates. It is not the interacting gauge integral
and proves no physical Ward numerator sign, admissible tuned mass, or
score increment. At that exact scope, the certificate is accepted by
this independent internal AI review.
