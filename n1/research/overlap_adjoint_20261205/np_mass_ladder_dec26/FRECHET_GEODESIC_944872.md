# Native overlap centered first Fréchet derivative at the actual flat toron

Scope: same seed944872 geodesic and source order as GEODESIC_944872.md. Evaluate the exact analytic derivative formula in floating arithmetic at the four-dimensional finite cutoff, not a derivative obtained from fitting data. The parameter s is link displacement, not Yang–Mills coupling or RG scale.

## Direction and native Fourier convention

Regenerate original SU(2) site scramble Q in site order from seed944872, undo both archived endpoints by (U_{0,1}(x,\mu)\mapsto Q_x^\dagger U_{0,1}(x,\mu)Q_{x+\hat\mu}). The initial links agree with constant toron (\exp(ih_\mu\sigma_3/L_\mu)) to below (2\cdot10^{-15}). With principal relative log as in the geodesic, (A_{x\mu}=\log(U_0^\dagger U_1)=i\theta_{x\mu}\hat n\cdot\sigma), (U'_0=U_0 A). Native adjoint matrix (r_{ab}=\frac12\mathrm{tr}(\sigma_a U\sigma_b U^\dagger)), hence
[
r'_{ab}=\frac12\mathrm{tr}(\sigma_a U'\sigma_b U^\dagger+\sigma_a U\sigma_b U'^\dagger).
]
No finite difference needed for this derivative; sparse centered difference at ε=1e−4 only cross-checks it.

Let p be AP momentum p_mu=(2n_mu+1)π/L_mu, Fourier basis exp(ipx)/sqrt(V). Native adjoint charges c=(-2,0,2) use color unitary E with columns (1,-i,0)/sqrt2, (0,0,1), (1,i,0)/sqrt2. In each (p,c) block set shifted momentum (k_{p,c}=p+c h/L), (W=3-\sum_\mu\cos k_\mu), (\omega=\sqrt{W^2+\sum\sin^2 k_\mu}). Then Wilson hermitian kernel
[
H_0(p,c)=\Gamma\left(W+i\sum_\mu\gamma_\mu\sin k_\mu\right),\quad H_0^2=\omega^2I,\quad K_\pm(p,c)=\tfrac12(I\pm H_0/\omega).
]
The sign-positive projection K=K_+ corresponds to the repository native (D=\Gamma K+(I-\Gamma)/2). Note K is not the centered propagator P.

Define periodic Fourier coefficient of real 3x3 (r'_{\mu}(x)) by (\widehat{r'}_\mu(p-q)=V^{-1}\sum_x e^{-i(p-q)x}r'_\mu(x)). Right/left AP boundary signs agree with shifted plane waves. The exact first variation of Wilson kernel, after E, is
[
H'_{p a,q b}=\sum_\mu\left[
 \Gamma\frac{\gamma_\mu-I}{2}e^{iq_\mu}(E^\dagger\widehat{r'}_\mu E)_{ab}
+\Gamma\frac{-\gamma_\mu-I}{2}e^{-ip_\mu}(E^\dagger\widehat{(r')^T}_\mu E)_{ab}
\right].
]
Here the transpose on the second term is on native color indices at x, before Fourier transform. This follows from the backward hop starting at (x+\hat\mu), not an additional conjugation of the Fourier coefficient. Cross-check one flat Fourier eigenspace against original sparse Wilson operator, then random-vector assembled H' Fourier action against independent literal sparse link derivative.

## Exact Fréchet sign and centered derivative

Differentiate the identities (K^2=K), ([H,K]=0). Diagonal positive-positive and negative-negative corner derivatives vanish because the first identity gives (K K'+K'K=K'). In mixed corners ([H_0,K']=[K,H']), spectral eigenvalues are ±ω. Hence the unique derivative
[
K'_{p a,q b}=\frac{K_+(p,a)H'_{p a,q b}K_-(q,b)+K_-(p,a)H'_{p a,q b}K_+(q,b)}{\omega_{p,a}+\omega_{q,b}}.
]
The denominator is strictly positive, so nothing requires near-degenerate divided differences or actual matrix eigendecomposition at nonzero s. This implements the exact analytic Fréchet derivative of the sign projection on the whole finite spectrum at s=0. Direct numerical verification checks the tangent equation and differentiated commutator at **all p,q,a,b**, not only selected probe sources.

Native centered Majorana block (P=-(D^{-1}-I) C^{-1}) therefore has
[
P'=D_0^{-1}\Gamma K' D_0^{-1}C^{-1}.
]
Each source column is Fourier transformed with the AP phase at its actual site; blockwise inverse D0 is exact algebraic inverse of the 4x4 free matrix. Compute K' acting on source columns one input momentum at a time: no dense 4608x4608 eigensolve and no finite-difference artifact in output. Transform back with Fourier phase and E. Return to original gauge frame via (O(Q_x)P'_{xy}O(Q_y)^T), with O native real adjoint. Original unscrambled flat reader agrees with saved analytic flat formula up to 7.38e−17; scrambled w(0) and axial singleton(0) zero to <1e−14. All 12 origins and their source columns retained in compressed NPZ.

## Numerical result and validation

For the prescribed ten profiles, exact algebra gives (F_\mathrm{cross}(s)=8\sum w(s)^2) and (F_\mathrm{full}=F_\mathrm{cross}+\sum_\mu\langle A_\mu(x)\rangle\langle A_\mu(y)\rangle). Because flat w and singleton vanish, their s² coefficients use first derivatives only:
[
[F_\mathrm{cross}]_{s^2}=8\sum w'(0)^2=1.389434574596656\cdot10^{-10},\quad
[F_\mathrm{local}]_{s^2}=1.247201512110303\cdot10^{-12},\quad
[F_\mathrm{full}]_{s^2}=1.401906589777637\cdot10^{-10}.
]
Direct determinant \,2Σdet(q'−r'^T)=1.3894345745966573e−10; raw Wick difference 1.3894345746441974e−10. Imaginary parts below 1.9e−22.

Previous actual finite geodesic 4-point linear/quadratic intercepts were 1.3935726746e−10 / 1.3915438848e−10; these exceed directly calculated connected Taylor coefficient by 0.298% / 0.152%. Relative norm of actual w(s)/s − w'(0) over norm of w'(0) at .25,.50,.75,1: .0387192,.0773153,.1157834,.1540617. The growth is consistent with smooth higher analytic corrections to w(s) along this finite displacement, confirming that the raw nonflat signal is not in itself evidence of nonperturbative quantum correction.

Audit maxima: derivative sparse FD 1.20e−12; flat symbol sparse action 5.78e−16; random-vector Fourier H' vs independent sparse H' relative2.25e−15; all-corner projection tangent1.43e−17, differentiated commutator5.56e−17, flat reader7.37e−17. Elapsed8.30s at two threads; full archive includes exact endpoint-aligned U0,U1, Uprime, Rprime, scramble Q, angles, all Pprime/Pflat source blocks.

Command `python -B frechet_geodesic_944872.py >frechet_geodesic_944872.jsonl`. Script SHA91df357219858b95ffd672b90c28b60ee3ca5d0f88addb0b597d22266149035f; raw JSONL cb6fa37e5cf72d5f311bcb154aecc22465b18129d42cd8be2e05638e54c643af; NPZ1bc68b09bde70cea1736f452f518e98c9faceb75122ea986a05ed1a9c9be29ee. Input actual larger_944872.npz a35c354aff8d476a4c2d1d6070e8781955267ade842eccb7b691274bafbdaec4. No physical current matching, continuum, expectation, equilibrium, beyond-all-orders, or grade claim.
