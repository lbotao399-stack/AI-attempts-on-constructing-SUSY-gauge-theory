# Kinetic annulus controls a genuine signed local source difference

Use the native adjoint covariant heat annulus, strict-strip mass window and same original gauge history as RG_NATIVE_MARKED_RESOLVENT_HESSIAN. Let the original absolute mark be \(\nu\) with mass \(\nu(1)\le C_M\); it is not a replacement gauge law. For \(T\ge2,\ h>0\) write \(F_U=\int_T^{2T}e^{-ht}e^{-tL_U}\,dt\), \(f(z)=\int_T^{2T}e^{-ht}k_t(z)\,dt\), and \(J=\int_T^{2T}e^{-ht}\,dt\). Define
\[
 E_T=B_\beta T^2\log^2(3+T)+T^2e^{-cT}+T^2e^{-cN^2/(N+T)},\qquad B_\beta=\log(2+\beta)/\beta.
\]
Take \(r\ge1\) a fixed integer, \(N\ge C\sqrt T\), and a nonzero integer \(z\) with \(r|z|\le\min(\epsilon\sqrt T,N/4)\) in the cover. On distinct sites \(x+jz,\ 0\le j\le r\), let \(a_{x+jz}=(-1)^j\binom rj\); it vanishes elsewhere. With \(A=\operatorname{diag}(a_x I_3)\), define the scalar comparison
\[
 D_r=\sum_{u,v}a_u a_v f(v-u)^2 .
\]
This is strictly positive despite the exact zero-average source. In fact
\[
 f(0)\asymp J T^{-2},\qquad
 D_r\ge c_r f(0)^2 (|z|^2/T)^r. \tag{1}
\]
For \(r=1\), \(D_1=2(f(0)^2-f(z)^2)\), and the reverse bound also holds uniformly. All constants are independent of \(h,N\); the requested physical mark mass is not absorbed into \(c_r\).

## Native exact signed source and outward error

Use the original antiperiodic covariant \(F_U\), even if some stencil crosses the seam. Define
\(G_U(A)=\operatorname{Tr}(F_U A F_U A)=\sum_{u,v}a_u a_v\|F_U(u,v)\|_F^2\).
Every pair in this sum lies in the proven near-diffusive window. The prior same-history two-site estimate, the bound \(f(v-u)\le f(0)\) from positive scalar Fourier coefficients, and \(\|a\|_1=2^r\) give
\[
 \left|\int G_U(A)\,d\nu -3\nu(1)D_r\right|
 \le C\,4^r C_M f(0)^2 E_T. \tag{2}
\]
The same absolute error holds with any original signed mark \(\mu\) satisfying \(|\mu|\le\nu\), replacing \(3\nu(1)\) by \(3\mu(1)\) on the left. We have not replaced any signed profile by its absolute profile inside the comparator. At every fixed field the full scalar contact \(\operatorname{Tr}[(h+L_U)^{-1} A (h+L_U)^{-1} A]\) dominates \(G_U(A)\) by the prior positive-operator decomposition, also when \(A\) changes sign. This inequality can be integrated against \(\nu\) but not generally against \(\mu\). Combining with (1) gives, for the absolute-marked full scalar contact, the lower bound
\[
 D_r\left[3\nu(1)-C_r C_M (T/|z|^2)^r E_T\right].
\]
This is nontrivial when the displayed correction is smaller than the actual native mark mass. For an adjacent dipole on \(N\to\infty,\beta=4\log N\), \(T=\beta^\gamma\) with \(0<\gamma<1/3\) makes the correction \(o(C_M)\). A uniform relative inference still needs a uniform lower bound for \(\nu(1)/C_M\). Higher \(r\) admits \(\gamma<1/(r+2)\). Without a comparable native source normalization, nothing transfers to signed Pfaffian/Ward response.

## Proof of the scalar normalization, keeping the zero mode cancellation

Let \(\Lambda_N=(2\pi/N)\mathbb Z_N^4\) be the centered momentum grid, with Fourier inverse weight \(N^{-4}\). The positive scalar heat eigenvalues use a nearest-neighbor symbol \(\lambda(p)\asymp|p|^2\) on the centered cube. Thus \(\widehat f(p)=\int_T^{2T}e^{-ht}e^{-t\lambda(p)}dt\) lies in \([0,J]\); it is at least \(cJ\) on a fixed sufficiently small cube \(|p_i|\le b/\sqrt T\). Summing \(J e^{-cT|p|^2}\) and counting the small cube for the lower bound gives \(f(0)\asymp JT^{-2}\), using \(N\ge C\sqrt T\). Let \(g=f^2\) pointwise. Its Fourier coefficient is the torus convolution \(N^{-4}\sum_q\widehat f(q)\widehat f(p-q)\), nonnegative everywhere. For \(|p_i|\le b/(4\sqrt T)\), restrict the sum to \(|q_i|\le b/(4\sqrt T)\), so both terms are at least \(cJ\). This gives \(\widehat g(p)\ge cJ^2T^{-2}\) on the smaller cube.

Now \(D_r=N^{-4}\sum_p\widehat g(p)\,|1-e^{ip\cdot z}|^{2r}\). On the smaller cube \(|p\cdot z|\le\pi\) by the allowed stencil diameter and fixed choice of constants; \(|1-e^{ip\cdot z}|\ge(2/\pi)|p\cdot z|\). The uniformly weighted symmetric discrete cube has exactly zero cross second moments and diagonal second moments bounded below by \(c/T\). Therefore its expectation of \(|p\cdot z|^{2r}\) is at least \(c_r (|z|^2/T)^r\) by Jensen on the square (or equality at \(r=1\)). The cube has \(N^{-4}\)-weighted count at least \(c T^{-2}\). Multiplying these factors proves (1), including non-axis-aligned displacement without discarding any site signs. For the reverse when \(r=1\), Fourier inversion and \(1-\cos(p\cdot z)\le |p|^2|z|^2/2\) give \(f(0)-f(z)\le C J T^{-3}|z|^2\) from the Gaussian momentum moment; then use \(f(0)+f(z)\le2f(0)\).

## Scope

This isolates a true sign-changing response in the scalar kinetic lower form, rather than bounding the absolute response of an unsigned profile. It is not the physical Wilson–Majorana source Hessian, a signed determinant margin, a critical mass claim, a completed RG step, or score credit. At a simple structural level, changing a full scalar source by addition of an independent scalar second-order term leaves its propagator/annulus unchanged at zero source while changing the full logarithmic Hessian: for \(H(\lambda)=H+\lambda A+\lambda^2 C/2\), \(-\partial_\lambda^2\operatorname{Tr}\log H(\lambda)|_0=\operatorname{Tr}(RAR A)-\operatorname{Tr}(RC)\). This finite-matrix example is not proposed as a modified Wilson source; it demonstrates why an unmarked kinetic estimate cannot replace actual source contacts. The replay tests exact discrete momentum moments and their higher-power lower bound, finite-difference binomial cancellation, and this missing-contact negative control.
