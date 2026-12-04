# Intensive imaginary mass windows on the same native signed history

Use the strict real profiles and retained-zero depth calendar of [the extensive source theorem](RG_EXTENSIVE_NATIVE_SCALAR_HISTORY.md), and the [signed contact Hessian](RG_NATIVE_SCALAR_CONTACT_HESSIAN.md). Fix a deterministic real source direction \(v\) and a real segment of allowed profiles \(q_s=q_0+sv\), \(s\in I=[s_0,s_1]\) of length \(\ell>0\). The original signed normalizer is \(Z(q)\). At a real center, the positive angular precision is \(A_q=D_q+\delta P_E\), with the original gauge-dependent angular flags \(E\); none of the gauge weights, AP data, tags, noise, terminal contact or lift are changed. Write
\[
 B=\sum_x v_xP_x,\qquad
 g=\tfrac12\operatorname{Tr}(A_q^{-1}B)\in\mathbb R,\qquad
 \sigma_q^2=\operatorname{Var}_{+,q}(g),
 \qquad L_\beta=1+\log(1+\beta)+\beta^2/N^4 .
\]
Reality of the trace here follows from the real scalar oriented Pfaffian derivative; do not insert a real-part operation in the holomorphic continuation.

## Low-variance centers in the actual real profile segment

The same-history Hessian gives \(\sigma_{q_s}^2\le (d^2/ds^2)\log Z(q_s)+C L_\beta\|v\|_2^2\), and the native sitewise pressure slopes give \(|(d/ds)\log Z(q_s)|\le C\|v\|_1\). Therefore
\[
 \ell^{-1}\int_I\sigma_{q_s}^2\,ds
 \le C[\ell^{-1}\|v\|_1+L_\beta\|v\|_2^2].
\]
At least half the real segment has variance bounded by twice the right side. This integrated result does not bound the variance at any prescribed center, nor assert spatial clustering of the covariance.

## Signed imaginary window at each such center

At an arbitrary allowed real \(q\), put \(A_t=A_q+itB\) for real \(t\). Its Hermitian part still dominates the original \(H=\theta W_U+c_*/\beta\). In particular \(A_t\) is invertible for the whole imaginary line, and the possible signed zeros of \(D_q+itB\) are not used as inverse charts. Denote the angular oriented Pfaffian by \(p(A_t)\), with its holomorphic source extension. Its ratio to the original positive \(p(A_q)\) on each history has a continuous logarithm starting at zero; the determinant derivative identity, continued algebraically in the scalar source, gives
\[
 \frac{d}{dt}\log p(A_t)=\frac{i}{2}\operatorname{Tr}(A_t^{-1}B),\qquad
 \frac{d^2}{dt^2}\log p(A_t)=\frac12\operatorname{Tr}(A_t^{-1}B A_t^{-1}B).
\]
The normalized inverse \(H^{1/2}A_t^{-1}H^{1/2}\) is a contraction even for this nonnormal complex precision. The same Hilbert–Schmidt trace estimate and four-dimensional heat diagonal as in the real Hessian give a pointwise bound \(C L_\beta\|v\|_2^2\) for the second derivative. It follows for \(D_t=C t^2 L_\beta\|v\|_2^2\) that
\[
 p(A_t)/p(A_q)=e^{it g+\mathcal R_t},\qquad |\mathcal R_t|\le D_t .
\]

Now restore the **original signed** \(p(D_q+itB)\). At every history expand \(p(A_t-\delta P_E)\) in the removed angular scalar pairs. All cofactors of \(A_t\), divided solely by \(p(A_t)\) for this auxiliary estimate, have the same charge-compatible Gram bounds: \(H^{-1/2}\) row norms at original local site components are uniformly bounded by the heat diagonal; the sandwiched inverse is a contraction, over the complex Hilbert space as well. Absolute Pfaffians of compressed skew matrices are controlled by their determinant Gram bound; charge rows are the same unitary charge transports as for the real donor. Thus the undivided absolute expansion error is at most \(|p(A_t)|[(1+C\delta)^{6|E|}-1]\) with the same uniform constants. Since \(|p(A_t)|\le p(A_q)e^{D_t}\), the real angular flag-tail theorem at the **same** \(q\) applies directly:
\[
 \left|Z(q+itv)/Z_+(q)-\mathbb E_{+,q}e^{it g+\mathcal R_t}\right|
 \le C e^{D_t-c\beta^2}.
\]
No tilted complex probability law or imaginary-source \(\ell^1\) cost is used. This is a comparison in the real reference units at the same profile, not at a different mass.

Let \(\bar g=\mathbb E_{+,q}g\). By \(|e^{ix}-1-ix|\le x^2/2\) for real \(x\), followed by the positive reference expansion,
\[
 \left| e^{-it\bar g}\frac{Z(q+itv)}{Z_+(q)}-1\right|
 \le \tfrac12t^2\sigma_q^2+(e^{D_t}-1)+C e^{D_t-c\beta^2}.
\]
At sufficiently large \(N\), an absolute small constant times \((\sigma_q^2+L_\beta\|v\|_2^2)^{-1/2}\) is therefore a zero-free radius along the imaginary **line**. The original normalization can equivalently use \(Z(q)\), since their ratio is \(1+O(e^{-c\beta^2})\). For at least half the real path centers this includes
\[
 |t|\le c [\ell^{-1}\|v\|_1+L_\beta\|v\|_2^2]^{-1/2}.
\]
For a uniform increment on an arbitrary block of \(M\) fine sites and a real segment of length \(c_0/\beta\) within the strict strip, this is \(|t|\le c'/\sqrt{\beta M}\) at those centers. In particular for \(M\gg\beta\) it improves the old \(O(M^{-1})\) local-source bound in that imaginary direction. The actual connected pressure and determinant contact are evaluated on one native real profile family. Neither a disk about every center, clustering at one mass, nor continuation through the pole follows. There is no score or critical trajectory claim.

[Exact algebra replay](check_rg_native_imaginary_mass_window.mjs).