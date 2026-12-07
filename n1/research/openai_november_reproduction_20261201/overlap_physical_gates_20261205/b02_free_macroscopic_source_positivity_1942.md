# B02: fixed-physical coherent clock sources have strictly positive *free center-pinned* continuum Hessian

This is a complementary limitation of the proven native cutoff-scale negative two-bump example. It concerns a smooth fixed positive-half clock profile in the zero-background pinned-center free gauge calculation, not the gauge-integrated interacting continuum law.

## Statement and normalizations

Take unit spatial and time 4-torus, native massless free overlap at size N (even), temporal AP, fixed reflections at physical times 0 and 1/2. Choose real \(f\in C_c^\infty((0,\tfrac12))\), spatially homogeneous Cartan perturbation of spatial links U₁ with angle \(a f(j/N)/N\) on the positive half, and use its literal reflected pulse with amplitude b on the negative half (link clock −j−1). Center seam and zero gauge background are kept fixed. For the full log Pf Hessian (not per lattice spatial site), the limit exists and is
\[
 \lim_{N\to\infty}\partial_{ab}\log p_{\mathrm{free},N}
 =
 \sum_{\mathbf n\in\mathbb Z^3}\sum_{\lambda,\mu\in\operatorname{spec} H_{\mathbf n}}
 \frac{e^{-\mu}\operatorname{Tr}(P_\lambda J P_\mu J)}
 {(1+e^{-\lambda})(1+e^{-\mu})}
 \left[\int_0^{1/2} f(t)e^{-(\lambda-\mu)t}\,dt\right]^2,
\]
where \(H_{\mathbf n}=i\gamma_4\sum_i\gamma_i\,2\pi n_i\), \(J=i\gamma_4\gamma_1\), and \(P_\lambda\) are orthogonal spectral projections. The expression is nonnegative and strictly positive for every nonzero f. Charged adjoint sectors +/− contribute equally and cancel the physical Majorana coefficient 1/2; neutral has no source dependence. AP wraps are retained exactly, including in the continuum thermal denominators.

## Uniform lattice Fourier estimates and continuum limit

Use the same free Wilson sign derivative as in the certified massless Hessian. Per fixed raw spatial k, \(W(k,p)=\tfrac12 D_f^{-1}(k,p)=\tfrac12[I-i\gamma\cdot s/(h+c)]\). Let \(W_r=T^{-1}\sum_{p\ {\rm AP}}e^{ipr}W(k,p)\); extend \(W_{r+T}=-W_r\). There are fixed \(C,c>0\) such that
\[
 \|W_r(k)\|\le C e^{-a(k)d_T(r)},\qquad
 a(k)=c\min(|k|_{\rm torus},1),\quad d_T(r)=d(r,T\mathbb Z).
\]
At small spatial k this follows by exact free AP pole subtraction: \(r_{\rm sp}=|\sin k|,\ u=\operatorname{arsinh}r_{\rm sp},\,z_0=\cosh u,\ w_k=\sum(1-\cos k_i)\).
\[
 (h+c)^{-1}=(z_0-w_k)/[z_0(z_0-\cos p)]+R(k,p).
\]
The remainder comes from linear interpolation of \(h-c\) at \(z=\cos p=\pm z_0\), where the numerator takes values \(2(z_0-w_k),0\). It is analytic and uniformly bounded in a fixed p-strip: for small enough k, \(h=\sqrt{z_0^2+w_k^2-2w_k z}\) is analytic and bounded for z in a slightly enlarged disk containing \(\cos p\) in that strip and ±z₀, and Cauchy controls the divided difference. The pole's AP time coefficient is \([e^{-ur}-e^{-u(T-r)}]/[\sinh u(1+e^{-uT})]\) for \(0\le r\le T\). Multiplying by spatial sin k or taking the sine temporal first difference cancels \(1/\sinh u\); at u=0 take the exact AP limit. Contact values at r=0 are harmless. For spatial k outside a fixed neighborhood of zero, the massless D_f symbol has no zero on real p, giving uniform temporal strip and exponential AP alias bound by compactness. All constants are independent of spatial k and N.

For each fixed real k, all Sylvester coefficient tensors involving \(X,E,h^{-1}\), \(Y,U,V\) and powers of \(h_j+h_l\) extend jointly to a fixed p,q product strip with uniform bounds: h is real ≥1 on the real torus and its analytic branch has positive real part in uniform strips. These tensors without W therefore have absolutely summable double Fourier coefficients bounded by \(Ce^{-\sigma(|i|+|j|)}\) uniformly k. The \(Z_1(p,q)+Z_1(q,p)\) pieces of the raw log Hessian involve W in only one of the two clocks. Their AP transform at \((r,-r)\) is \(O(e^{-\sigma' d_T(r)})\): the other clock Fourier coefficient imposes nonzero macroscopic frequency modulo T with only analytic tails, and the W clock coefficients are uniformly bounded. The mixed Wilson source derivative vanishes because the two pulses use disjoint clock sets.

For \(Z_2=\operatorname{Tr}(W_p V_{pq}W_q V_{qp})\), use the absolutely summable coefficients of the analytic tensor of V and contract against \(W_{r-i}W_{-r-j}\) (choice of sign of r is immaterial by symmetry). This is exact convolution with the anti-periodic extension of both W's; periodization phases are included. Using \(d_T(r-i)\ge d_T(r)-|i|\) and choosing constant c in a(k) below σ/2 bounds the result by \(C e^{-2a(k)d_T(r)}\). With \(r=j+l+1,\ j/N,l/N\in\operatorname{supp}f\), \(d_T(r)\ge\delta N\) for a fixed \(\delta>0\) at large N. Thus the sum over spatial n with k=2πn/N is uniformly dominated by a summable \(C e^{-c_\delta|\mathbf n|}\), with high spatial modes \(O(N^3e^{-c_\delta N})\). The Z1 total also vanishes.

For each fixed \(\mathbf n\) and \(r/N\to \tau\in(0,1)\), exact AP pole coefficients give
\[
 W_{r}(2\pi\mathbf n/N)\longrightarrow G_{H_{\mathbf n}}(\tau)\gamma_4,
 \qquad
 G_H(\tau)=e^{-H\tau}(1+e^{-H})^{-1},\quad 0<\tau<1,
\]
uniformly for τ in compact subsets. To check normalization, direct time difference yields temporal \(\gamma_4[e^{-u r}+e^{-u(T-r)}]/[2(1+e^{-uT})]\); spatial piece is \(-i\gamma\cdot\sin k\,[e^{-u r}-e^{-u(T-r)}]/[2r_{\rm sp}(1+e^{-uT})]\), multiplied by \((z_0-w_k)/z_0\to1\). Their sum is exactly the stated continuum spectral limit with \(P_\pm\gamma_4=(\gamma_4\mp i\gamma\cdot\widehat{\mathbf n})/2\); at n=0 the kernel is \(\gamma_4/2\). The analytic impulse terms vanish exponentially at macroscopic r. Negative r uses AP sign \(G_H(-\tau)=-G_H(1-\tau)\).

In the analytic V convolution an index shift i,j of fixed size does not change the limit, and \(V_{00}\) at \((k,p,q)=(0,0,0)\) equals \(i\gamma_1\) because \(Y=0\), \(h=1\). Uniform summability lets the analytic Fourier coefficients be summed to that value after the limit. The remaining free bubble is \(-\operatorname{Tr}[G_H(\tau)\gamma_4 i\gamma_1 G_H(-\tau)\gamma_4 i\gamma_1]\) with its original log sign. The two gauge angles \(1/N\) produce the time Riemann weights; spatial sum remains over the continuum torus integer momenta. Uniform time convergence away from the AP seam and spatial exponential domination justify each exchange. Insert spectral projections and \(\tau=t+u\) to get the displayed split square.

Each coefficient \(\operatorname{Tr}(P_\lambda J P_\mu J)=\|P_\lambda J P_\mu\|_{\rm HS}^2\) is nonnegative. For \(\mathbf n=(0,n,0)\), \(n>0\), H anticommutes with the Hermitian involution J, so the \(\lambda=+2\pi n,\mu=-2\pi n\) coefficient is 2. If the Hessian vanished, then all \(\int f(t)e^{-4\pi nt}dt\) for n≥1 would vanish. Push forward \(f(t)dt\) by \(x=e^{-4\pi t}\) on a compact interval away from 0. Positive polynomial powers are dense there (approximate 1/x to approximate the constant by polynomials with no constant term), so the signed measure, hence f, is zero.

## Scope

The result shows that replacing the near-seam five-slot source by a fixed physical separated homogeneous clock source does not carry the negative sign at the free center. It is analytically independent of the previously proved extraordinary ordinary-L² suppression of the sharp gauge-orbit bump witnesses. It does not establish interacting continuum reflection positivity, a finite-amplitude gauge-integrated sign, or a score change.

## Spatially inhomogeneous extension (still center-pinned free)

Take any real smooth Cartan vector \(A_i(t,\mathbf x)\), i=1,2,3, on the same physical torus, supported away from both cuts in the positive half. Gauge angle on spatial links is \(aA_i/N\) and analogously reflected b on the other half. Fourier in space changes k to l with actual Wilson vertex
\[
 E_i(k,l)=e^{i(l_i-k_i)/2}\left[\sin((k_i+l_i)/2)I+i\gamma_i\cos((k_i+l_i)/2)\right].
\]
This follows by linearizing forward and backward link hops \(-i[(I-\gamma_i)e^{il_i}-(I+\gamma_i)e^{-ik_i}]/2\); optional midpoint sampling cancels the displayed phase to leading order. At fixed continuum integer n,m, this vertex tends iγ_i. Temporal support still makes mixed Wilson derivative zero. In the free polar Sylvester formula h_p is now associated with k and h_q with l, etc.; all analytic tensor estimates remain uniform in the two spatial momenta. At fixed n,m and small p,q,k,l, the Y numerator cancels at zero as before, so V tends iγ_i. Uniform spatial summability follows from the product of clock Green bounds \(e^{-a(k)d_T(r)-a(l)d_T(r)}\). It dominates the double integer-mode sum by \(Ce^{-c_\delta(|\mathbf n|+|\mathbf m|)}\) and the total one-W Z1 sum by \(O(N^6e^{-c_\delta N})\). Spatial source Fourier coefficients of the sampled smooth A are uniformly bounded and converge to the continuous ones, uniformly in t, for each fixed transfer. Therefore the same rigorously dominated lattice limit gives
\[
 \sum_{\mathbf n,\mathbf m}\sum_{\lambda,\mu}
 \frac{e^{-\mu}}{(1+e^{-\lambda})(1+e^{-\mu})}
 \left\|\int_0^{1/2}e^{-(\lambda-\mu)t}
 P_\lambda(\mathbf n)J_A(t;\mathbf n,\mathbf m)P_\mu(\mathbf m)\,dt\right\|_{\rm HS}^2,
 \quad
 J_A(t;\mathbf n,\mathbf m)=i\gamma_4\sum_i\gamma_i\,\widehat A_i(t,\mathbf n-\mathbf m).
\]
Reality and spatial Fourier conjugation give \(J_A(t;\mathbf m,\mathbf n)=J_A(t;\mathbf n,\mathbf m)^\dagger\). This is what turns the reflection pairing into the stated squares, including complex Fourier profiles. Both AP complementary arcs are already in the thermal numerator/denominator.

Strictness for every nonzero smooth A can be proved transfer-by-transfer. At transfer d=0, choose momenta along each coordinate axis: \(P_+ J_{A_\perp}P_-\) is injective on vectors transverse to the momentum (its Hilbert–Schmidt squared is \(2|A_\perp|^2\), by the Clifford trace), and the time weights run through the same arithmetic exponents \(4\pi n\) as above. At d≠0 choose first \(\mathbf m=nd,\mathbf n_{\mathrm{mode}}=(n+1)d\) for integer \(n>0\); projectors share the d direction. All transverse source components would have zero exponential moments for arithmetic exponents \(2\pi(2n+1)|d|\), forcing them to vanish by the same polynomial-density argument (the fixed shift is an invertible positive weight on the compact time support). It remains to test \(A_d\parallel d\). Choose a nonzero integer \(v\perp d\), and modes \(\mathbf m=nv,\mathbf n_{\mathrm{mode}}=nv+d\). Longitudinal spin matrix is nonzero: \(\operatorname{Tr}(P_+(\mathbf n_{\rm mode})J_{\hat d}P_-(\mathbf m)J_{\hat d})=1-\widehat{\mathbf n}_{\rm mode}\cdot(2\hat d\hat d^T-I)\widehat{\mathbf m}>1\), since the involution sends \(\widehat{\mathbf m}\) to its negative. Here \(\lambda-\mu=2\pi(|nv+d|+|nv|)\asymp n\) are distinct positive numbers. If the longitudinal component had all these Laplace zeros, its bounded analytic Laplace function on \(\Re z>0\) would vanish identically: transform to unit disk, where a nonzero bounded analytic function has a Blaschke zero sum \(\sum(1-|z_n|)<\infty\) by Jensen; these positive half-plane zeros map to a sequence with \(1-|z_n|\asymp1/n\). Thus the component is zero. This yields strict positive Hessian for any nonzero fixed smooth separated spatial Cartan source, not just any homogeneous clock profile. It remains a free center result, not the arbitrary native gauge-Haar measure.

## Same integer pulse at a mesoscopic clock distance: explicit positive asymptotic

There is also a scale comparison without smoothing the pulse. Shift the original fixed integer shape \(v=(-2,5,-1,-1,-1)\) to times \(L_N+j\), \(j=1,\ldots,5\), with its true reflection on the negative half. Let \(L_N\to\infty\), \(L_N/N\to0\). Use angle a v_j directly (no continuum 1/N factor for this statement). The center-pinned free Hessian per spatial site satisfies
\[
 N^{-3}\partial_{ab}\log p_{\mathrm{free},N}
 =\frac{1}{\pi^2 L_N^5}+o(L_N^{-5}) .
\]
In particular the negative five-slot sign is not carried by moving the very same shape even a mesoscopically diverging number of lattice clocks away from the reflection cut.

For \(r=2L_N+j+\ell+1\), the mixed formula is a finite sum \(v_jv_\ell\) against the AP Fourier kernel from the preceding sections. Uniform analytic tails let one drop Z1 and all high spatial momenta with error \(O(e^{-cL_N})\). For small nonzero spatial k, the two W Fourier coefficients inside the Z2 analytic convolution have exact pole parts
\[
 W_r =
 \frac{A_+(k)e^{-u r}+A_-(k)e^{-u(N-r)}}{1+e^{-uN}}
 +O(e^{-c d_N(r)}),\quad 
 A_\pm(k)=\frac{z_0-w_k}{2z_0}\big(\gamma_4\mp i\gamma\cdot\sin k/|\sin k|\big),
\]
and \(W_{-r}=-W_{N-r}\). The AP coefficient and temporal difference establish this for interior r, including uniform remainder. At k=0 take the bounded constant AP pole limit \(\gamma_4/2\). As before u=asinh|sin k|. Truncate the analytic convolution to \(|i|+|j|<L_N\) with exponentially small error; all effective times retain their sign, so both exact pole formulas apply. Each pole product has r-dependence \(e^{-2ur}\), \(e^{-2u(N-r)}\), or constant in r; the pulse eliminates the constant terms exactly by \(\sum_j v_j=0\). The complementary wrapping square is \(O(N^{-5})\) after the spatial momentum average, because \(N-r\asymp N\) and \(|\sum_j v_j e^{+2u j}|^2\le C u^2\). The k=0 pulse cancels as well.

In the direct pole-square term the analytic convolution gives an amplitude \(B(k)\) with \(B(k)=2(1-\hat k_1^2)+O(|k|)\) uniformly in spatial direction, from \(A_\pm\to P_\pm\gamma_4,\ V\to i\gamma_1\) and the negative clock/sign in \(-Z_2\). More explicitly after removing the Fourier truncation (error exponential also after weights \(e^{\pm u i\pm u j}\) as u small), the analytic tensors are evaluated at the two small opposite imaginary pole frequencies. Their analytic boundedness makes the correction O(|k|). The direct scalar factor is
\[
 \frac{e^{-2u(2L_N+1)}}{(1+e^{-uN})^2}
 \left[\sum_jv_j e^{-2u j}\right]^2,
 \qquad \sum_j jv_j=-4,\quad
 \left[\sum_j v_j e^{-2u j}\right]^2=64u^2+O(u^3).
\]
Taking \(\kappa=L_N k\) gives an integrable dominating radial exponential with quadratic prefactor; the grid spacing \(2\pi L_N/N\to0\), and for \(\kappa\ne0\) the AP denominator tends to 1. The Riemann sum at \(\kappa=0\) is harmless by the vanishing quadratic. Therefore \(L_N^5\) times the leading Hessian is
\[
 \frac{128}{(2\pi)^3}\int_{\mathbb R^3}|\kappa|^2(1-\widehat\kappa_1^2)e^{-4|\kappa|}\,d^3\kappa
 =\frac1{\pi^2},
\]
using angular factor \(8\pi/3\) and radial integral \(24/4^5\). This is again a free center-pinned result, independent of the ordinary-L² bound for the actual physical two-bump construction.
