# Exact temporal toron Schur phase and conditional Haar integral

Scope: spatial links identity, flat temporal connection with a single retained covariant whole-volume root; temporal AP is kept in the fermion symbol. One may gauge to a cut with all internal transports identity and the temporal phase in the wrap. This is a conditional family, not the Wilson ensemble. Let the SU(2) temporal holonomy have eigenangles ±alpha, \(0≤\alpha≤\pi\), and let \(\theta=\pi+2\alpha\) mod \(2\pi\) on one charged line and its opposite on the conjugate charged line. The positive pure Wilson conditional holonomy factor on this precisely flat family is Haar, with class density \(2\sin^2\alpha/\pi\); it is not the terminal-Pf-tilted holonomy measure.

The orthonormally normalized rooted whole-volume constant block lies in spatial momentum zero. For one charged color its exact overlap Cayley compression is \(-\gamma_0 j_N(\theta)\), with
\[
 q_n=(2\pi n+\theta)/N,\qquad
 w_n(\theta)=\frac{\sin^2(\theta/2)}{N^2\sin^2(q_n/2)},\qquad
 j_N(\theta)=\sum_n w_n(\theta)
 \frac{\sqrt{(r_W(1-\cos q_n)-M)^2+\sin^2 q_n}-(r_W(1-\cos q_n)-M)}{\sin q_n}.
\]
The expression at the doubler q=pi is interpreted continuously; the physical branch q=0 is the pole. The weighting is the exact squared inner product of a normalized covariant constant block with the Fourier modes, not a one-mode assumption. The neutral color is \(\theta=\pi\), so it cancels exactly by oddness. The two charged weights have opposite j_N, with identical magnitudes. For the eight charged complex components and half-normalized massless D the exact pointwise retained Pf ratio is
\[
 R_N(\alpha)=|\operatorname{Pf}(CD)|/T_b=(1+j_N(\pi+2\alpha)^2)^{-2}.
\]
At alpha=pi/2 replace the divergent Cayley formula by its continuous zero value for the ratio. No absolute vs signed substitution is made when this ratio is identified as an absolute pointwise comparison; a separate real global sign orientation would be needed for signed comparisons.

The odd symbol in the sum is \(M\cot(q/2)+h(q)\), where h is periodic analytic near the real circle and \(h=O(q)\) at q=0, because \(0<M<2r_W\). The exact trigonometric summation \(\sum_n\csc^2(q_n/2)=N^2\csc^2(\theta/2)\), differentiated in theta, gives
\[
 \sum_n w_n\cot(q_n/2)=N\cot(\theta/2).
\]
The bounded h weighted sum is uniformly \(O(\log N/N)\), including limits as theta→0: take the q_n modulo 2pi nearest zero; split that nearest node, where h=O(1/N), and sum the rest using \(|w_n h(q_n)|\le C/(N^2 |q_n|_{\rm torus})\), with \(|q_n|\) comparable to \(|n|/N\) thereafter. Hence
\[
 j_N(\pi+2\alpha)=-MN\tan\alpha+O(\log N/N)
\]
uniformly off the singular point, even approaching it. At each fixed generic phase the absolute Pf ratio is asymptotic to \(M^{-4}N^{-4}\tan^{-4}\alpha\). At the center holonomies alpha=0,pi it is exactly 1, since the effective AP twist is pi and the trace of the odd symbol vanishes. These physical holonomy directions remain invisible to local plaquettes.

Under the **unweighted true Haar angular law** the unrescaled pointwise ratio has exact asymptotic
\[
 \lim_{N\to\infty} N^3 \frac2\pi\int_0^\pi
 R_N(\alpha)\sin^2\alpha\,d\alpha=\frac1{M^3}.
\]
Indeed use x=N alpha near 0 and x=N(pi-alpha) near pi; each center gives \(x^2(1+M^2x^2)^{-2}\). Domination follows from \(|j_N|\ge MN|\tan\alpha|-o(1)\) and \(|\tan\alpha|\ge \min(\alpha,\pi-\alpha)\); the majorant \(C x^2/(1+x^2)^2\) is integrable. The limiting one-end integral is \(\pi/(4M^3)\) and both center neighborhoods contribute equally. This supplies upper and lower constants after the correct \(N^3\) rescaling for conditional Haar. It disproves an unrescaled Haar-integrated positive lower even on exactly flat whole-volume retained data, beyond the isolated critical toron obstruction. It does not yet estimate the terminal-Pf-tilted average \(\int |\operatorname{Pf}CD|dH/\int T_b dH\), whose weighting includes the genuine terminal pressure, nor multiple roots or stationary nonflat spatial histories.

## Actual matched-terminal tilted Haar partition: sharp \(N^{-4}\) bound

Let \(W_N(\alpha)=|\operatorname{Pf}(CD(U_\alpha))|/|\operatorname{Pf}(CD(U_0))|\). With half-normalized free overlap on physical branch let
\[
 g(q)=\log |D(q)|^2-\log\!\left[2\sum_{\mu=0}^3(1-\cos q_\mu)\right].
\]
Here \(|D(q)|^2\) means the scalar spin eigenvalue of \(D^\dagger D\). Away from q=0, g is analytic on the real torus, including doubler corners. At q=0 use \(|D|^2=\sum_\mu\sin^2q_\mu/[2R(R-b)]\), where R is the norm of the Wilson symbol and b its scalar Wilson term, valid in a neighborhood with b<0. Thus \(g(q)=g(0)+O(|q|^2)\) with derivative estimates \(|\partial^\gamma(g-g(0))|\le C_\gamma |q|^{2-|\gamma|}\) through order five, from the sine and lattice-Laplacian Taylor expansions and strictly nonzero smooth 2R(R-b). The fifth derivatives are integrable in four dimensions; lower-order boundary terms vanish in distributional integration by parts. Therefore \(|\widehat g(k)|\le C(1+|k|)^{-5}\) by taking five derivatives in a largest component of k; the Fourier series is absolutely summable. The difference between temporal-twisted and AP sums over the same N^4 grid has absolute bound \(2N^4\sum_{m\ne0}|\widehat g(Nm)|=O(N^{-1})\), uniformly in alpha. Notably this is a holonomy-dependent bound on the same history, not an absolute pressure estimate.

For each spatial lattice momentum k, let \(\kappa_k=\operatorname{arcosh}(1+\sum_{i=1}^3(1-\cos k_i))\). The product over the N temporal lattice Laplacian eigenvalues at twist theta is exactly \(2(\cosh N\kappa_k-\cos\theta)\), by factoring the two reciprocal roots or the Chebyshev formula. At k=0 its ratio to the AP value is \((1-\cos\theta)/2=\cos^2\alpha\). Spin multiplicity four cancels the Pf exponent \(1/4\) for each charged line, and the two charged lines have equal phase factors, so
\[
 W_N(\alpha)=\cos^4\alpha\,G_N(\alpha),\qquad
 G_N(\alpha)=e^{O(N^{-1})}\!\prod_{k\ne0}
 \left(\frac{\cosh N\kappa_k+\cos 2\alpha}{\cosh N\kappa_k+1}\right)^2 .
\]
Interpret the product-side continuous factor at the critical angle even where the full Pf vanishes. Set \(k=2\pi n/N\) in the standard centered spatial lattice grid. Uniform \(N\kappa_k\ge c|n|\) follows from \(\kappa_k\ge c|k|\) on the real Brillouin cube. Consequently the nonzero-momentum factor logs are dominated by \(C e^{-c|n|}\), uniformly in alpha and N, using the uniform lower bound from n≠0. At fixed n, \(N\kappa_{2\pi n/N}\to2\pi|n|\). The product thus converges uniformly to the bounded strictly positive continuous function
\[
 G(\alpha)=\prod_{n\in\mathbb Z^3\setminus\{0\}}
 \left(\frac{\cosh(2\pi|n|)+\cos2\alpha}{\cosh(2\pi|n|)+1}\right)^2 .
\]

The actual terminal weight now follows from the exact Pf/Schur ratio:
\[
 \frac{T_b(U_\alpha)}{|\operatorname{Pf}(CD(U_0))|}
  = \cos^4\alpha\,G_N(\alpha)(1+j_N(\pi+2\alpha)^2)^2 .
\]
Use continuous extension at the critical angle. Divided by \(N^4\), this tends uniformly to \(M^4\sin^4\alpha\,G(\alpha)\): multiply the inner bracket by \(\cos^2\alpha/N^2\), use the uniform bounded remainder to \(j_N=-MN\tan\alpha+\mathrm{error}\), and cancel the critical tangent singularity before taking limits. Therefore the **actual matched terminal–weighted Haar ratio**, both signed numerator and denominator kept as separate original integrals, satisfies the sharp absolute-Pf result
\[
 N^4\frac{\int |\operatorname{Pf}CD|\,dH}{\int T_b\,dH}
 \longrightarrow
 \frac{\int_0^\pi \cos^4\alpha\,G(\alpha)\sin^2\alpha\,d\alpha}
 {M^4\int_0^\pi\sin^4\alpha\,G(\alpha)\sin^2\alpha\,d\alpha}\in(0,\infty).
\]
This is a true two-sided lower/upper bound after rescaling, not a constant lower for the unrescaled ratio. If a real Majorana Pf orientation is chosen positive at alpha=0, it remains positive away from the critical angle on this one-parameter flat family: no other zero exists and the unique zero in the interval has even order four. Under that orientation the same result holds for the signed flat-family numerator. This neither yields positivity on nonflat fields nor a lower bound on their gauge-integrated signed partition. All statements use one whole-volume normalized root and keep its exact Pf normalization.

## Repository finite Gaussian contact and fixed physical terminal resolution (canonical correction)

**The preceding \(N^{-4}\) result is about the raw matched compression \(\widetilde T_b=|\operatorname{Pf}(CD_{KK})|\), not the repository's canonical positive top coefficient.** The latter is prescribed in \`terminal_normalization_equivalence.md\` at f5a70c8095f2c7d8b055e1ace2926872500021e4 and in commit 6244f61a48359051c7a33ddff466a8a517b60713:
\[
 B=b^{-1/2}Q_b,\quad Q_bQ_b^\dagger=I,\quad
 c_b=(1-b^{-1})/2,\quad t=(bc_b)^{-1},\quad
 T_b=c_b^{r/2}\operatorname{Pf}(C[D+tP]),\quad P=Q_b^\dagger Q_b .
\]
Each spin-color root coefficient on a flat 4D cube of side b has modulus \(b^{-2}\) and the actual adjoint transport. No additional basis determinant occurs after this orthonormal choice; \(B\)'s scale is separate from the Gaussian Pf prefactor \(c_b^{r/2}\). The repository's \`terminal_spectral_probability.md\` at the same pinned revision gives the exact covariance
\[
 D_b^{-1}=a_b I+i b^{-1}J_H,\quad a_b=c_b+b^{-1}=(1+b^{-1})/2,
 \quad T_b\operatorname{Pf}(CD_b)=\operatorname{Pf}(CD).
\]
Indeed the raw Schur S has \(S^{-1}=I+iJ_H\); on the same matching orientation \(D_b^{-1}=c_b I+b^{-1}S^{-1}\). The extra positive contact is therefore essential, not an optional dimensional rescaling.

**Single whole-volume root.** Here \(b=N\) (compatible \(N=3^j\) when applying the ratio-three definition), \(r=3\times4=12\) real Majorana coordinate labels represented on the complexified spin-color Hilbert space, and the exact canonical ratio on generic angles is
\[
 T_b/|\operatorname{Pf}CD|
 =c_b^6(1+t)^2[(1+t)^2+t^2j_N^2]^2
 =a_b^2(a_b^2+j_N^2/b^2)^2 .
\]
The neutral color has four spin coordinates and contributes the power two of \(a_b\); on the two charged colors there are eight coordinates and the conjugate two-eigenvalue orbit contributes \((a_b^2+j_N^2/b^2)^2\). This uses Pf modulus exponent \(1/2\) for the determinant of a skew Dirac matrix (equivalently \(1/4\) for determinant of \(D^\dagger D\)). The momentum grid is \(2\pi n_i/N\) spatial, \(q_0=(2\pi n+\pi+2\alpha)/N\) on positive charged line, conjugate on negative charged line, and AP \((2\pi n+\pi)/N\) on neutral. The temporal fundamental holonomy eigenvalues are \(e^{\pm i\alpha}\), with Haar Weyl density \(2\sin^2\alpha/\pi\), not the adjoint-angle uniform law.

With \(W_N=\cos^4\alpha G_N\), the exact canonical positive density ratio to \(|\operatorname{Pf}CD(U_0)|\) therefore converges uniformly to
\[
 2^{-6}G(\alpha)(\cos^2\alpha+4M^2\sin^2\alpha)^2 .
\]
The actual original **canonical finite-contact** flat-holonomy integral ratio has strictly positive finite limit
\[
 \frac{\int \operatorname{Pf}(CD)\,dH}{\int T_b\,dH}
 \longrightarrow
 64\frac{\int_0^\pi\cos^4\alpha\,G(\alpha)\sin^2\alpha\,d\alpha}
 {\int_0^\pi(\cos^2\alpha+4M^2\sin^2\alpha)^2G(\alpha)\sin^2\alpha\,d\alpha}.
\]
The real flat-family sign orientation is positive at trivial holonomy and unchanged through the only fourth-order zero. The flat toron retained spectral event follows as well: canonical \(s_{\min}(D_b)=[a_b^2+(j_N/b)^2]^{-1/2}\) on generic angles, so any fixed nonempty interval away from \(\pi/2\) has a uniform strictly positive spectral threshold and canonical top probability. In particular the raw \(N^{-4}\) decay is dimensional for the bare Schur and is **not** an obstruction to the repository's canonical normalized ratio.

**Every fixed compatible terminal resolution in the same flat family.** Let \(M_{\rm t}\) be fixed cells per direction, \(b=N/M_{\rm t}=3^j\), \(r=12M_{\rm t}^4\). This extension requires no alias formula for Q_b. On the free toron momentum grid, the original \(b^{-1}J\) has a bounded-norm part \(O(M_{\rm t})\) plus a rank-8 part of norm \(O(M_{\rm t}/|\delta|)\) near \(\delta=2\alpha-\pi=0\): only the two charged spin-four branches have covariant momentum ±delta/N with spatial zero. All other momentum branches have periodic distance ≥c/N from the physical zero, and the Cayley symbol is O(1/dist) uniformly at all other branches; physical \(0<M<2r_W\) excludes a second pole. Globally one may select those same two fixed branches and keep the bounded part uniformly on \(\alpha\in[0,\pi]\). Compression by arbitrary actual coisometric rooted Q_b preserves these norm and rank bounds. Thus all but at most eight singular values of \(a_b I+i b^{-1}J_H\) are bounded by \(C_{M_{\rm t}}\); its largest eight are at most \(C_{M_{\rm t}}(1+|\delta|^{-1})\). Taking square-root determinant gives
\[
 T_b/|\operatorname{Pf}CD|\le C_{M_{\rm t}}(1+|\delta|^{-4}).
\]
The fourth-order zero in \(W_N(\alpha)\) cancels this bound uniformly, so \(T_b/|\operatorname{Pf}CD(U_0)|\le C_{M_{\rm t}}\), including the critical angle by continuity. Conversely \(a_b I+i b^{-1}J_H\) is normal with real part \(a_b I\), so \(T_b/|\operatorname{Pf}CD|\ge a_b^{r/2}\) wherever nonzero, and the angular integral of \(W_N\) has a positive uniform lower. This gives a cutoff-uniform positive lower for the canonical full-Pf/top partition ratio on the flat Haar family at **every fixed compatible terminal resolution**. On a compact phase interval separated from the critical angle, the full canonical inverse is uniformly bounded by the same norm argument, giving the original C14-type spectral event there with positive probability under the actual conditional canonical top density. Constants may depend on \(M_{\rm t}\); no resolution-uniform result is asserted.

**Sources and scope.** The factorization uses the full original Gaussian, not a replacement of the terminal source. Completing its square on \(T_b>0\) gives \(T_b\exp(\chi_b^T C D_b\chi_b/2)\); every ordered terminal insertion remains the actual complementary minor of \(CD_b\), with the actual ordering, Gaussian contraction noise and deterministic \(B\) scales. Thus the canonical partition comparison on this flat family also bounds the entire fixed-resolution terminal source algebra in original (conditional) vacuum units, using the repository's exact source bound, without discarding the vacuum-null critical-angle source. The physical ambient C14 event remains unproved: flat stationary torons form only a specially conditioned harmonic family; its conditional Haar law does not equal the compact Wilson ensemble or a proved approximation of it. No claim for general nonflat stationary histories or score change.
