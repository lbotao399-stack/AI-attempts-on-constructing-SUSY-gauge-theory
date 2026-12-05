# Cofinal scaling of the full-angular native two-mark witness

This extends the exact all-axes compact two-link conditional measurement, keeping the same original two marked bond copies, clocks \(0,N/2\), literal \(S_2\) clover–gluino polarization, both AP arcs, full joint real Pfaffian/Haar law with identity exterior, and prescribed \(\beta_N=4\log N\). Use even \(3\mid N\) and any fixed \(b,\kappa>0\), actual \(\mu=b/\beta_N,\ m=-\mu\), \(\eta_N=\kappa\sqrt{\log N}/N\) for the spectral reader at the **same real mass**. No Ward tuning or ambient extrapolation follows. This result gives a cofinal positive actual full-angle signed signal, but also a qualified rigorous explanation for why this sparse witness does not produce a nonzero normalized continuum current.

The same exact prior angular expansion with reference radial law \(e^{6\beta\cos\theta}\sin^2\theta\,\Delta_0^2d\theta\) remains valid. Let \(k_y,g_{A,y},g_{B,y}\) denote exact midpoint reader scalars at \(y=\eta^2\) for displacements \(0,e_2,e_1-e_2\), and \(b_y=\mathbb E_{\mathrm{rad}}[\sin\theta\,\sin(2\theta)/\Delta_{i\sqrt y}]\). The exact leading signed numerator was
\[
 \mathcal L_y=\frac1{16}\left[
      \frac43 k_yk_0^2b_0^2+
      \frac13 k_y(g_{A,y}^2+g_{B,y}^2)b_y^2\right].
\]
The actual real normalization independent of the probe is \(1+O(k_0^2)\) in this expression, and its signed numerator differs by \(O(k_0^5)\), uniformly on \(0\le y\le\eta_N^2\). To see uniformity even without the N36 sharper local norm, the prior actual unweighted one-bond compression at \(y=0\) has norm below \(249/500\). The original free Hermitian \(H\) has gap at least \(\mu\), so its exact resolvent identity gives \(\|(H-i\sqrt y)^{-1}-H^{-1}\|\le\sqrt y/\mu^2\le\eta_N/\mu^2=o(1)\) on the entire cofinal interval. The original endpoint contraction maps give the same upper bound for the change of the compressed shifted reader. The true unshifted strict margin therefore persists uniformly at sufficiently large \(N\), giving a bounded local dressed inverse at every angle. There is no claim that the compressed norm is monotone under an imaginary shift. Since \(k_0\to0\) and \(k_y\le k_0\), the full actual cross-time Pf and Woodbury expansions have exactly the same orders with uniform, possibly larger constants. No discarded signed complement is invoked within this exact two-link conditional model.

## Actual Fourier scale and the effect of the regulator

Put \(\omega=-\log(1-\mu)\). The exact free original midpoint term at spatial momentum \(p\) is \(F_y(p)=[2B_p\cosh(N\xi_y(p)/2)]^{-1}\) with \(B_p=1-\mu+\sum_{i=1}^3(1-\cos p_i)\) and
\[
 \cosh \xi_y(p)=(B_p^2+1+\sum_i\sin^2p_i+y)/(2B_p).
\]
In particular \(\xi_0(0)=\omega\); the exponent must use this exact bare-gap function rather than replacing \(\omega\) by \(\mu\) in an \(N\)-scale exponential. For \(p=\sqrt{\mu/N}\,\zeta\) with bounded \(\zeta\),
\(\xi_0(p)-\omega=|p|^2(1+o(1))/(2\mu)\) uniformly. This follows by expanding the displayed cosh: its positive \(|p|^2\) coefficient tends to \(1/2\) while \(\sinh\omega\sim\mu\). The approximation is dominated on the whole physical torus. Write \(H_p=\sum_i(1-\cos p_i)\). For \(H_p\le1\), \(\sum_i\sin^2p_i\ge H_p\), and \([B_p+B_p^{-1}-(1-\mu)-(1-\mu)^{-1}]/2\ge-O(\mu H_p)\). Thus \(\cosh\xi_0-\cosh\omega\ge cH_p\); the matching upper bound is \(CH_p\), and cosh subtraction implies \(\xi_0-\omega\ge cH_p/\sqrt{\mu^2+H_p}\). If \(H_p\ge1\), \(B_p\ge2-\mu\) already gives a fixed gap above \(\omega\). The region \(|p|>\mu\) is exponentially down by at least \(e^{-cN\mu}\), and the region \(|p|\le\mu\) has a Gaussian bound in \(\zeta\). The mesh in \(\zeta\) is \(2\pi/\sqrt{N\mu}\to0\). Hence exact Riemann/Laplace comparison gives
\[
 k_0\sim(\mu/(\pi N))^{3/2}e^{-N\omega/2},\qquad
 g_{A,0}\sim k_0,\quad g_{B,0}\sim k_0 .
\]
The two fixed spatial Fourier multipliers tend uniformly to one on the dominant scale. The normalization is the actual discrete spatial \(N^{-3}\) normalization.

The exact reader derivative is \(\partial_y\log F_y(p)=-N\tanh(N\xi_y(p)/2)/(4B_p\sinh\xi_y(p))\). For \(y\le\eta_N^2=o(\mu^2)\), on the same dominant spatial scale \(B_p\sinh\xi_y(p)=\mu(1+o(1))\) and \(N\xi_y\to\infty\), uniformly. Globally \(B_p\sinh\xi_y(p)\ge c\mu\) and \(0<F_y\le F_0\), so the limiting derivative under all three Fourier sums is justified by precisely the same dominated region estimate. Define \(\delta_N=N\eta_N^2/(4\mu)=O((\log N)^2/N)\). All three real readers have the same relative first change: \(k_y/k_0,\ g_{A,y}/g_{A,0},\ g_{B,y}/g_{B,0}\) are \(1-\delta_N(1+o(1))\) at \(y=\eta_N^2\).

## Full Haar radial scale, positive sign, and physical vanishing

In the true one-link radial reference, \(\theta=O(\beta^{-1/2})\) by the positive endpoint \(e^{6\beta\cos\theta}\) saddle and \(\sin^2\theta\) Haar Jacobian; \(\Delta_0^2\to1\) on the localized scale, with the complete factor retained before asymptotics. The normalized variable \(\sqrt\beta\,\theta\) has limiting radial law proportional to \(t^2e^{-3t^2}\), and second moment \(1/2\). Since \(\sin\theta\sin2\theta\sim2\theta^2\), this gives \(b_0\sim1/\beta_N\). Uniformly over the reader range, \(\Delta_{i\sqrt y}\) is uniformly positive by the same one-link inverse margin, and its \(y\)-derivative is \(O(\mu^{-4})\) directly from the actual AP sums for \(h,q\) and \(\eta_N^2=o(\mu^2)\). For the relative \(b_y\) bound, pair \(\theta\) and \(\pi-\theta\) in the signed \(\sin2\theta\) insertion: on \(0\le\theta\le\pi/2\), the resulting factor \(\sinh(6\beta\cos\theta)\sin\theta\sin2\theta\,\Delta_0^2/\Delta_{i\sqrt y}\) is nonnegative. Thus \(|\partial_y\log b_y|\le C\mu^{-4}\) without assuming a cancellation-prone denominator. Consequently \(b_{\eta_N^2}/b_0=1+O(\eta_N^2\mu^{-4})=1+o(\delta_N)\).

The leading true signed angular current and its residual now have the cofinal asymptotics
\[
 J_0\sim\frac{k_0^3}{8\beta_N^2}>0,\qquad
 \frac{J_0-J_{\eta_N}}{J_0}\sim\frac53\,\delta_N .
\]
Indeed the direct actual Pf-bias term loses one factor with relative change \(\delta_N\), while the three-cross scattering term loses three. At zero probe their leading weights are \(4:2\). Both strict signs survive the \(O(k_0^5)\) joint-law expansion error because \(k_0\) is exponentially small and \(\beta_N^{-2}\delta_N\) only polynomially small. Therefore exact full orientation makes this positive raw signal of **three-cross** order \(e^{-3N\omega/2}\), not the one-cross order of the aligned-polarization conditional disintegration. The sample is an actual nonzero signed physical finite-cutoff witness under its full joint Haar law but cannot supply a nonzero current after any fixed polynomial normalization in the prescribed log-pole limit. Nothing in this asymptotic estimates the actual mass-bracket intersection, ambient probability of this very sparse model, or the signed complementary contribution in the unrestricted theory.
Scope: positive sparse full-angle witness with exact conditional spectral response, but screened after every fixed polynomial normalization. The small imaginary shift uses a resolvent-continuity margin rather than an assumption of monotone compression.