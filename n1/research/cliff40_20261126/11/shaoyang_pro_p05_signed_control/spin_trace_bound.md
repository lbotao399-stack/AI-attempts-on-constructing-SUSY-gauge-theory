# A four-spin trace bound for the actual negative Wilson sector

Task #145 / C14, Wilson–Majorana; input main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Human operator: Guo Shaoyang. Author: ChatGPT GPT-6 Astra Pro, `/root/review_and_new_bound`.
This note improves the pointwise low-four factor in the existing
`n1/research/shaoyang-verified-evidence-20261126/C14/c14_finite_first_order_sign_cancellation.md`
and `c14_truncated_spectral_negative_sector.md`. It does not re-claim their crossing gate,
positive thermal denominator, mass-reflection theorem, or negative-sector integration.

## 1. Statement, with the high determinant retained

Use exactly the original finite compact adjoint Wilson operator, Wilson parameter one,
periodic fundamental gauge links, and the original antiperiodic temporal fermion seam.
Write `D_m = D_0 + m I`, with `D_0 = W + A`, `W = sum_mu w_mu >= 0`,
`w_mu = I - (T_mu + T_mu^*)/2`, and
`A = sum_mu gamma_mu a_mu`, `a_mu = (T_mu - T_mu^*)/2`.
The unitary shifts `T_mu` act on site-color space and include the thermal signs;
they commute with the original four-spin gamma matrices. Keep the original unitary
charge matrix `C`, so `C D_m` is skew and the real Pfaffian `p_m` has its
positive-mass orientation. Let `n=12V`, and order all singular values of `D_{-delta}`
increasingly as `sigma_1,...,sigma_n`.

For `0 < delta < 1`, suppose the oriented Pfaffian is negative. The inherited
crossing theorem supplies an interior mass crossing `D_0 v = t v`, with
`0 < t < delta`, after the exact common-shift-fixed space is treated as in that theorem.
Define

\[
 L_\delta(t)=\delta^2+(4-2\delta)t+\tfrac12 t^2,
 \qquad B_\delta^{\rm tr}(t)=(\delta-t)\sqrt{L_\delta(t)},
 \qquad T_{\delta,4}=\left(\prod_{j=5}^{n}\sigma_j\right)^{1/2}.
\]

Then on the entire negative sector,

\[
 |p_{-\delta}|\le B_\delta^{\rm tr}(t)T_{\delta,4}
                 \le B_\delta^{\rm tr,*}T_{\delta,4},                 \tag{1}
\]

where the exact maximum is at

\[
 t_* = \frac{\sqrt{144-136\delta+17\delta^2}-12+7\delta}{4},
 \qquad B_\delta^{\rm tr,*}=B_\delta^{\rm tr}(t_*).
                                                               \tag{2}
\]

A simpler upper bound without the optimizing root is

\[
 B_\delta^{\rm tr,*}\le \overline B_\delta
       :=\frac{(4\delta+\delta^2)^{3/2}}{6\sqrt3}.
                                                               \tag{3}
\]

In particular `B_tr,* = (4 sqrt(3)/9) delta^(3/2) (1+O(delta))`.
The previously proved factor was
`B_old = (4 sqrt(6)/9) delta^(3/2) + delta^2`.
On the original window `0<delta<=1/2592`, the new simple factor satisfies
`B_bar / B_old < 70721/100000` (a proved bound on the constants, not a measured
negative-sector probability). The exponent remains `3/2`.

## 2. Proof of the trace improvement

At an interior crossing the even-dimensional skew matrix `C(D_0-tI)` has even
nullity, at least two. On its kernel, `D_{-delta}` is the scalar `t-delta`.
Consequently its first two singular values are at most `delta-t`, by min–max.
The crossing vector has Wilson energy `t`, since `A` is anti-Hermitian.
Thus the least scalar eigenvalue of `W` is some `kappa<=t`. Choose a normalized
scalar eigenvector `f`, retaining all four vectors in `f tensor C^4`.

For every direction, unitarity gives the exact operator identity

\[
 a_\mu^*a_\mu=2w_\mu-w_\mu^2.
\]

The original Clifford trace identities `Tr gamma_mu=0` and
`Tr gamma_mu gamma_nu=4 delta_mu,nu` now give the full four-spin trace,

\[
 \operatorname{Tr}_{f\otimes\mathbb C^4}(D_{-\delta}^*D_{-\delta})
 =4\left[(\kappa-\delta)^2+
        \sum_\mu\langle f,(2w_\mu-w_\mu^2)f\rangle\right].       \tag{4}
\]

This is a trace of the compression, not a claim that the four-spin trial space
is invariant. It keeps all directional mixed terms before their exact Clifford
trace cancels them. Moreover

\[
 4\sum_\mu w_\mu^2-W^2
       =\sum_{\mu<\nu}(w_\mu-w_\nu)^2\succeq0.
\]

Hence the trace in (4) is at most `4 F_delta(kappa)`, where

\[
 F_\delta(x)=\delta^2+(2-2\delta)x+\tfrac34 x^2.
\]

Since `0<delta<1`, this function is increasing on nonnegative `x`; it is
therefore at most `4 F_delta(t)`. Ky Fan's minimum principle bounds the sum
of the four lowest eigenvalues of `D_{-delta}^*D_{-delta}` by this trace.

Every singular value of an even complex skew matrix occurs in a pair, including
zero values (unitary skew congruence). Multiplication by the unitary `C` preserves
singular values. Write the first four as `a,a,b,b`, with `a<=b`. We have proved

\[
 a^2\le(\delta-t)^2,\qquad a^2+b^2\le2F_\delta(t).
\]

The exact difference
`F_delta(t)-(delta-t)^2 = 2t-t^2/4` is positive for `0<t<delta<1`.
For `0<=x<=F_delta(t)`, the function `x(2F_delta(t)-x)` is increasing. Therefore

\[
 (ab)^2\le a^2(2F_\delta(t)-a^2)
 \le (\delta-t)^2[2F_\delta(t)-(\delta-t)^2]
 =(\delta-t)^2 L_\delta(t).
\]

The Pfaffian modulus is `(product_j sigma_j)^(1/2)`; its first-four factor is
exactly `ab`. This proves (1), without inverse matrices or division by `p`.
Additional zero modes and arbitrary high multiplicities remain in the product.

For (2), differentiating the square of the bound gives the sign of
`4 delta(1-delta)+(7 delta-12)t-2t^2` for `0<t<delta`.
This polynomial decreases strictly on that interval, is positive at zero and
negative at `delta`, so its displayed positive root is the unique maximum.
For (3), use `L_delta(t)<=delta^2+4t`. The latter bound is maximized at
`t=delta/3-delta^2/6`, giving the exact square `(4delta+delta^2)^3/108`.
The asymptotic coefficient follows by `t_*/delta -> 1/3`.
Finally

\[
 \frac{\overline B_\delta^2}{B_{\rm old}^2}
 \le\frac{(4+\delta)^3}{128}
 \le\frac{(4+1/2592)^3}{128}
 <\frac{500145}{10^6}<\left(\frac{70721}{10^5}\right)^2.
\]

## 3. Exact integration and the missing quantity

Write `w(U)` for the unchanged original Wilson gauge weight, and
`Z_- = integral w p_{-delta}` for its original signed thermal partition.
In the original allowed window the inherited positive transfer representation
has `Z_->0`. With `E_-={p_{-delta}<0}`, (1) gives

\[
 0\le\frac{Z_{\rm abs,-}}{Z_-}-1
 \le 2B_\delta^{\rm tr,*}
       \frac{\int_{E_-}w(U)T_{\delta,4}(U)\,dU}{Z_-}.             \tag{5}
\]

The negative event, every high singular factor, and the same signed denominator
are retained. The new estimate improves the prefactor of the already declared
supplier. It does not estimate that supplier. For an unblocked positive reflected
reference `p_c=p_{+delta}`, `d nu_c=w p_c/Z_c`, the `b` variable in PR #246 obeys
`b <= 2 B_tr,* E_c[1_(E_-) T_delta,4/p_c]`. This insertion is legitimate only
when PR #246 is used with this same unblocked matrix and gauge law. It cannot be
inserted into a different pinned-history internal matrix without a proved
comparison of those matrices and measures.

If the high spectrum is discarded, the original directional projectors combine
unitary forward/backward shifts and give `||D_{-delta}||<=8-delta` for `delta<4`.
Thus a valid but extensive fallback is
`T_delta,4 <= (8-delta)^(6V-2)`. This improves the older `8+delta` norm budget,
but still supplies no thermodynamic or cutoff-uniform estimate. Neither (5) nor
the original `N=432` negative certificate establishes a nonzero average-sign
limit, a physical tuned Ward root, or full C14 membership at the original source
radius. Saturated source coefficients are not bounded by the sign prefactor;
they require the separate zero-safe source inequality in this packet.

## 4. Exact CPU replay

`verify_spin_trace.py` uses rational quaternion links and every Fourier block of
a `2 x 4 x 4 x 4` thermal torus. The fundamental links are noncommuting; adjoint
rotations, Fourier phases, original Clifford matrices, and all arithmetic are
exact Gaussian rationals. It checks compactness, the charge transpose relation
between the actual opposite momentum blocks, the full four-spin trace (4),
the directional quadratic identity, mass reflection, and the matrix sum-of-squares
identity. The verifier also checks rational optimization inequalities and two
negative controls for invalid spectral simplifications. This is a finite
stencil/algebra replay, not a gauge integration or a negative-Pfaffian realization.
The original `N=432` certificate is replayed separately by the packet coordinator.

Independent review must be attributed separately; this author's replay is not
independent review. No Lean declaration or formal verification is claimed.
