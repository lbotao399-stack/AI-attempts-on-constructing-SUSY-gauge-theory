# Cofinal signs of the original overlap Ward rows in the central weak Gaussian coefficient

This is the actual central **quadratic gauge fluctuation** coefficient for the literal clover with periodic gauge and the original antiperiodic free overlap spinor. It is not, by itself, the full compact field integral: using it as the leading ambient fixed-cutoff \(\beta\to\infty\) coefficient requires a separate real flat-toron/constant-mode saddle proof with the original collar and Pfaffian. It does not give a bound at the prescribed finite \(\beta_N\) or a canonical score.

Use time separation \(r=N/3\), centered original \(\tau_1\), and normalized spatial sink sum. The common positive gauge Hessian/color factor is irrelevant for the sign. Let \(\Gamma_{\mu\nu}=\gamma_\mu\gamma_\nu\), including the original electric orientation \(\Gamma_{4i}\). With the fixed positively oriented \(\ell_2\) sign convention in the replay, the spin trace is
\(-\operatorname{tr}(\gamma_4\Gamma_a\gamma_\rho\Gamma_b)\) times the free scalar fermion coefficient. A simultaneous overall convention flip of both original rows does not change their product nonvanishing. Spatial sum forces the fermion momentum to be the opposite of the gauge momentum. The exact linear clover at fine momentum \(p\) in midpoint link coordinates has the factor
\[
 i \cos(p_\mu/2)\cos(p_\nu/2)
       \bigl[\widehat p_\mu A_\nu-\widehat p_\nu A_\mu\bigr],
 \qquad \widehat p_\ell=2\sin(p_\ell/2).
\]
It is gauge invariant at this linear order, so the ordinary scalar lattice gauge Hessian inverse \(\delta_{\mu\nu}/\widehat p^2\) can be used after excluding the Fourier zero gauge potential. The actual normalized free AP overlap covariance away from the coincident contact is
\(-i\sum_\rho\gamma_\rho\sin p_\rho/(E+B_f)\), \(B_f=\sum_\nu(1-\cos p_\nu)-1\), \(E^2=B_f^2+\sum_\nu\sin^2 p_\nu\). The spin trace and derivative are evaluated **before** substituting any continuum asymptotic. A finite direct Fourier diagnostic at \(N=6,12,\ldots,72\) is reproducible; it is not the proof below.

## Genuine continuum coefficient of the free Gaussian scaling

Take \(0<t<1/2\), fixed continuum spatial momentum \(\mathbf k=2\pi \mathbf n\) with \(k=|\mathbf k|>0\), and the scalar physical kernels
\[
 B(t;k)=\frac{\cosh(k(1/2-t))}{2k\sinh(k/2)},\qquad
 A(t;k)=\frac{\sinh(k(1/2-t))}{2k\cosh(k/2)}.
\]
Here \(B\) is the genuine periodic scalar gauge inverse and \(A\) the antiperiodic scalar inverse entering the free overlap fermion; its temporal vector is \(G_4=-2A'\) and its opposite spatial vector \(2i\mathbf k A\). Both discrete thermal arcs are encoded, as opposed to treating time as an infinite line.

On this mode the \(E_iE_j\) gauge tensor is \(-\delta_{ij} B''+k_i k_j B\); its trace sum is \(-2k^2B\). The sum of the diagonal magnetic plane components is \(+2k^2B\). Their time spin multipliers are respectively \(-4G_4\) and \(+4G_4\). The mixed \(E_i,M_{jk}\) tensor is \(-iB'(k_j\delta_{ik}-k_k\delta_{ij})\). Its spatial spin multiplier is \(4(\delta_{ij}\delta_{\ell k}-\delta_{ik}\delta_{\ell j})\,2i k_\ell A\). Their ordered contraction gives \(-16k^2 A B'\) and the reversed pair gives the same result. All other contracted terms vanish by the Clifford trace (this does not assume the mixed source is zero). Consequently the time-resolved sector coefficients are
\[
 C_{\chi,\chi}(t;\mathbf k)=-32 k^2(AB)'(t),\qquad
 C_{E,\chi}(t;\mathbf k)=-16 k^2(AB)'(t).
\]
Since \(A,B>0,\ A',B'<0\) for \(t<1/2\), the first is strictly positive. Since \(A''=k^2 A,\ B''=k^2 B\), \((AB)''>0\), so the genuine centered \(\tau_1\) scaling limit for this mode is \(-16k^2(AB)''<0\). At exactly zero spatial momentum, missing zero bosonic temporal convention gives the constant electric term at separated time, positive \(\chi,\chi\) contribution and zero slope. One may compute it directly from the original finite centered clover (the derivative-square coboundary is a temporal contact plus the uniform removed zero term) and the exact constant separated free neutral AP propagator. It must not be substituted by the \(k\downarrow0\) formula for nonzero spatial modes.

## Control of the full lattice sum in the scaling to these signs

For small fixed spatial Brillouin momentum write \(W=\sum_{j<4}(1-\cos p_j)\), \(s_\perp^2=\sum_{j<4}\sin^2p_j\), \(\lambda=\sqrt{1+s_\perp^2}=\cosh\epsilon\), \(u=\cos p_4\). The exact original overlap, with \(B_f=W-u\), has \(E^2=\lambda^2+W^2-2Wu\). Factor the actual potential doubler denominator:
\[
 (E+B_f)^{-1}
 =\frac{1-W/\lambda}{\lambda-u}
 +\frac{2W^2}{\lambda(E+\lambda+W)(E+\lambda-W)} .
\]
Indeed rationalize using \((\lambda-u)(\lambda+u)\) and \(E-(\lambda+W)=-2W(u+\lambda)/(E+\lambda+W)\). This shows explicitly that the apparent temporal doubler pole cancels. For \(W\) in a sufficiently small fixed neighborhood of zero the second term is analytic in a fixed complex time strip, uniformly bounded, and gives an exponentially small separated lattice-time contribution. The first term gives the actual discrete AP scalar Green sum for gap \(\epsilon=\operatorname{arsinh}\sqrt{s_\perp^2}\), with exact \(1-W/\lambda\); spatial \(\sin\) and temporal centered difference act on its exact periodic images with the correct AP signs. For spatial momenta outside the small ball, the free overlap has a uniform nonzero denominator on the real time circle (the only real zero requires \(p=0\)), and a uniform complex strip by compactness and the free Wilson gap; those lattice-time contributions are exponentially small in \(N\).

The free gauge scalar denominator gives exactly the usual periodic nearest-time Green kernel with \(\cosh\omega=1+\tfrac12\sum_{j<4}\widehat p_j^2\). Original trigonometric clover factors shift its actual clock only a bounded number of sites and contribute one lattice difference per gauge leg. For \(t\) in any compact subinterval of \((0,1/2)\), these explicit AP/periodic geometric sums put the absolute values of the \(N^4\)-scaled nonzero spatial \(\chi,\chi\) terms, and \(N^5\)-scaled derivatives, under a common summable \(C(1+|\mathbf n|)^C e^{-c|\mathbf n|}\) bound. For instance the clover–clover free gauge coefficient at fixed \(\mathbf p\ne0\) is \(O(|\mathbf p|e^{-cN|\mathbf p|})\) away from the finitely many contact clocks, with a time difference gaining \(|\mathbf p|\); the free fermion coefficient is \(O(e^{-cN|\mathbf p|})\) there after one original numerator factor cancels scalar \(1/\sinh\epsilon\), its clock difference likewise gains \(|\mathbf p|\). Periodic denominators are uniformly bounded in the nonzero spatial rescaled modes since \(N|\mathbf p|\ge 2\pi\); the isolated gauge spatial zero term is handled exactly as above. For \(\mathbf p=2\pi\mathbf n/N\) fixed rescaled, the exact scalar Green/averaging multipliers converge to the displayed \(A,B\) and derivatives; hence dominated convergence proves the strict limiting signs of the two central weak coefficients at \(t=1/3\). They are thus nonzero for every sufficiently large admitted \(N\) in this central Gaussian coefficient, not just at sampled cutoffs.

A proof connecting this coefficient to the **full compact fixed-\(N\)** overlap Pfaffian+covalent collar saddle, including the central toron logarithm and nonzero source-specific remainder, would feed the separate generic common-\(K_0\) lemma. Neither this Gaussian calculation nor any restricted conditional signs provide that ambient comparison without its actual hypotheses. No B08 denominator or score is claimed.
