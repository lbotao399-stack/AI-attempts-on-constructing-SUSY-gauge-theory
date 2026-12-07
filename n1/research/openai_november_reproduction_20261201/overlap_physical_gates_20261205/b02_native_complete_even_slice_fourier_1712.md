# B02: complete leading Fourier sign and the full spatial-slice even primitive chart

This extends the [previous fixed-spacing packing calculation](b02_positive_packed_primitive_chart_1712.md) for the actual alternately layered coherent pole. The determinant-interference term in the four-form quadratic kernel cancels the spatial-spin part at **every** offset, so its complete Fourier symbol has a positive gap. A separate explicit free Wilson spectral formula supplies the needed Fourier sign of the neutral squared crossing for degrees two and six. Together they prove a signed conditional Gram on the **whole spatial slice** for the six original pure-Weyl even onsite primitive marks, plus the constant, in the same [reflection-symmetrized full-Haar chart](b02_thickened_packed_chart_and_probability_1712.md). The cutoff probability of such a chart remains exponentially tiny, and no ambient B02 gate or score is inferred.

## Literal nearest-clock free kernel

In the normalized free overlap at Wilson kernel mass one, with spatial momentum \(k\) and fine time momentum \(p\), write
\[
w(k)=\sum_{i=1}^3(1-\cos k_i),\quad s(k)=|\sin k|,\quad c=\cos p,\quad
a_W=w-c,\quad h_W=\sqrt{1+s^2+w^2-2wc}.
\]
The exact free centered inverse symbol is
\[
 D^{-1}-I=-\,i\,\frac{\sum_i\gamma_i\sin k_i+\gamma_4\sin p}{h_W+a_W}.
\]
The elementary nearest-separated time crossing uses the actual Fourier \(e^{ip}\) (reverse convention only flips the overall temporal sign). Let \(\Gamma=\Pi_-\gamma_4\Pi_+\). Its spin block, after identification by \(\Gamma\), is
\[
 U(k)=\Gamma^\dagger H_{\rm f}(k)= a(k)I-i\,b(k)\sum_i \sin k_i J_i,
 \quad
 a(k)=\int\frac{\sin^2p}{h_W+a_W}\,\frac{dp}{2\pi},\quad
 b(k)=\int\frac{\cos p}{h_W+a_W}\,\frac{dp}{2\pi},
\]
where \(J_i=\Pi_+\gamma_4\gamma_i\Pi_+|_+\) are anti-Hermitian, traceless Pauli quaternion units (their squares are \(-I\) and distinct ones anticommute). The same formulas with the genuine **AP** time Fourier grid give the finite thermal free crossing. The spin-neutral line in the coherent problem uses exactly this AP grid; the charged line with combined periodic phase is not falsely assigned AP time momenta. The limiting \(U\) above is the stabilized infinite-volume comparator.

At each spatial offset the operator has the quaternion-scalar form
\[
 U(r)=A(r)I+\sum_i B_i(r)J_i,\qquad A(r),B_i(r)\in\mathbb R,
\]
because \(a,b\) are real even in spatial momentum and the extra \(-i\) multiplies the Fourier transform of each real odd \(\sin k_i b(k)\). Thus
\[
 U(r)^\dagger U(r)=\left(A(r)^2+\sum_iB_i(r)^2\right)I,
 \qquad \det U(r)=A(r)^2+\sum_iB_i(r)^2 .
\]
Here \(A(r)=\widehat a(r)\). If one uses the reversed temporal orientation, the same scalar squares and Fourier conclusions result.

## Exact four-form interference cancellation at every offset

For the standard onsite centered \(F_2\) of degree four the native Cartan mixed cross formula is
\[
 p_0^{-1}\mathcal M=|\det A_+|^2+|A_0|^2\|A_+\|_{\rm HS}^2 ,
\]
as in the previous proof. On the coherent detuning line \(A_+=\ell e^{ik_*r_1}B_t+H_\eta(r)\), \(\ell=1/(Vp)\), and as small fixed coherent \(t\to0\) its residue is \(B_{\rm f}=-ib_0\Gamma\) with \(b_0=2\). The exact quadratic coefficient limiting kernel is
\[
 Q_{2,{\rm f}}(r)=
 |\operatorname{tr}(\operatorname{adj}B_{\rm f}\,H_{\rm f}(r))|^2
 +2\operatorname{Re}(\det B_{\rm f}\;\overline{\det H_{\rm f}(r)})
 +\|B_{\rm f}\|^2_{\rm HS}|A_0(r)|^2 .
\]
The neutral quaternionic squared norm is \(A^2+\sum B_i^2\). Because both spin matrices share the same \(\Gamma\) on the left, their determinant phase cancels. The three *signed* terms are respectively
\[
 4b_0^2 A^2,\qquad -2b_0^2(A^2+\textstyle\sum B_i^2),\qquad
 +2b_0^2(A^2+\textstyle\sum B_i^2).
\]
Thus the spatial-spin terms cancel **exactly for every offset**:
\[
 \boxed{Q_{2,{\rm f}}(r)=4b_0^2 A(r)^2,\qquad
        \widehat Q_{2,{\rm f}}(q)=4b_0^2(a*a)(q)\ge c_2>0.}
\]
The gap is uniform in spatial \(q\): \(a(k)\) is bounded below by a fixed positive constant directly from its \(\sin^2p\) numerator and the uniform finite upper bound for \(h_W+a_W\). The origin singularity is integrable, and at the vanishing numerator point it does not reduce this lower bound. This conclusion does not assume coefficientwise positivity of the general unintegrated subleading Pf formula.

## Positive Fourier sign of the free squared crossing

For the degree-two/degree-six terms the relevant kernel is \(R_{\rm f}(r)=\tfrac12\|U(r)\|_{\rm HS}^2=A(r)^2+\sum B_i(r)^2\). We need positivity of its full symbol, not just a large diagonal. The following exact temporal spectral representation establishes it. Put \(\lambda_*=\sqrt{1+s^2}\). For real \(c\in(-1,1)\),
\[
 f(c)=\frac1{\sqrt{\lambda_*^2+w^2-2wc}+w-c}
     =\int_{[\lambda_*,\infty)}\frac{d\nu_k(\lambda)}{\lambda-c},
 \qquad \nu_k\ge0 .
\]
For \(w=0\) this is a unit point mass at \(\lambda_*\). For \(w>0\), the continuum begins at \(\lambda_b=(\lambda_*^2+w^2)/(2w)\ge\lambda_*\), and explicitly
\[
 d\nu_{\rm cont}(\lambda)=
 \frac{\sqrt{2w\lambda-\lambda_*^2-w^2}}{\pi(\lambda^2-\lambda_*^2)}
 \mathbf1_{\lambda>\lambda_b}\,d\lambda .
\]
There is an additional atom of weight \(1-w/\lambda_*\) at \(\lambda_*\) iff \(w<\lambda_*\). To verify, choose the square-root branch positive below \(\lambda_b\). On the upper edge of the cut, the denominator has imaginary part \(-\sqrt{2w\lambda-\lambda_*^2-w^2}\), yielding the displayed positive spectral discontinuity. A real pole occurs only at the positive \(\lambda_*\) and only when the square-root term cancels \(\lambda_*-w\); its residue in \(1/(\lambda_*-c)\) has the displayed positive weight by differentiation. The function decays like \(-1/c\) at infinity, so the contour representation has no constant term. At \(w=\lambda_*\) the cut endpoint has its integrable inverse-square-root threshold, not a separate pole.

For \(\lambda=\cosh E\) the exact infinite time Fourier integrals of \(\sin^2p/(\lambda-\cos p)\) and \(\cos p/(\lambda-\cos p)\) are \(e^{-E}\) and \(e^{-E}/\sinh E\), respectively. The support obeys \(\sinh E\ge s\). Hence \(a(k)\ge s\,b(k)\ge0\), with strict first inequality for \(k\ne0\) because \(w>0\) there and the continuum has positive weight beyond threshold. At \(k=0\) the spatial term is zero identically and the scalar integral is positive; no multiplication of a divergent scalar \(b\) by an undefined vector is used. Thus \(U(k)\) is Hermitian positive semidefinite everywhere, and strictly positive definite on compact sets excluding the origin.

The finite time **AP** formula is compatible with the same sign. For the kernel \((\lambda-\cos p)^{-1}\), its AP-grid scalar mean is
\[
 G_N(\lambda)=\frac{\tanh(NE/2)}{\sinh E}
\]
by the alternating time-image sum. Consequently \(a_N=\lambda-(\lambda^2-1)G_N\ge e^{-E}\) and \(b_N=\lambda G_N-1\le e^{-E}/\sinh E\) for this single kernel. Also \(b_N\ge0\), since the AP-grid cosine has zero mean and \(1/(\lambda-c)\) increases with \(c\); this is the elementary nonnegative covariance inequality of two increasing functions of the same variable. Integrate these identities against the same positive \(\nu_k\). The threshold case is by its finite-grid limit (no AP zero momentum). This argument is for the neutral/free AP comparator; positivity of a finite **charged-periodic** comparator is neither used nor claimed.

It follows by Parseval that
\[
 \widehat R_{\rm f}(q)=\frac12\int_{\mathbb T^3}\operatorname{tr}(U(k)U(k-q))\,\frac{dk}{(2\pi)^3}
 \ge c_R>0
\]
uniformly for \(q\). The trace of a product of two PSD matrices is nonnegative. Choose a compact set of measure greater than one half avoiding a small origin neighborhood; \(U\) has a fixed strictly positive lower bound there, and its intersection with every translate has positive measure bounded uniformly away from zero. This gives the displayed strict Fourier gap without claiming a uniform pointwise spectral lower at the origin.

## Transfer to the complete spatial slice, and to the other even degrees

Use the previous coherent spatial row \(\ell^2\) comparison of the hard crossing kernels (folded physical gap, temporal average, integrable three-dimensional logarithmic singularity). It is valid on nearest spatial torus representatives over the whole slice, not only a subcube. Products converge strongly in \(\ell^1\) to the infinite kernels above. To apply the Fourier lower bound on the finite torus, **periodize** the infinite \(\ell^1\) limiting kernel. Its symbol is exactly the sample \(\widehat Q_{\rm f}(q)\) or \(\widehat R_{\rm f}(q)\) on finite spatial grid momenta. The \(\ell^1\) difference from simply restricting to nearest torus representatives is at most the summable tail outside those reps. Thus all spatial eigenvalues of the corresponding Hermitian part are bounded below for sufficiently small fixed commensurate \(t\) and sufficiently large \(N\). No packing omission is used to enforce diagonal dominance.

The exact literal onsite chiral \(F_j\) generators, \(j=1,2,3\) paired rows, use the original deterministic contact subtraction as before. On the regular coherent Cartan line their reflected diagonal-degree blocks are \(p_0 e_j(\mu_1,\mu_2,\mu_0)\), the original Pf multiplied by the elementary symmetric polynomial of the two charged complex squared singulars and neutral quaternionic one.

* \(F_1\) (degree two): \(e_1=\|A_+\|_{\rm HS}^2+|A_0|^2\). Its \(\ell_\eta^2\) term is positive rank one; its linear-\(\ell_\eta\) term frozen at \(\eta=0\) cancels on the exact symmetric coherent angle integral. The remaining odd error is small in slice norm by \(|\ell_\eta|\,C_tN|\eta|=O(N^2/V)\). The regular kernel converges to \(3R_{\rm f}\), so its full spatial Gram has a uniformly positive regular floor in coherent angular units, including the zero-sum part.
* \(F_2\) (degree four): its positive quartic rank-one term, exact signed cubic cancellation, and now strictly positive complete Fourier quadratic coefficient give the whole-slice lower. The first/zeroth-order terms are bounded by fixed row \(\ell^1\) norms and are absorbed by small \(\inf|\ell_\eta|^{-1}=O(c_t)\) on the widened arc \(r=c_tN^{-3}\).
* \(F_3\) (degree six): \(e_3=|\det A_+|^2|A_0|^2\), whose order-\(\ell_\eta^4\) kernel is exactly \(|\det B_t|^2\,|A_0(r)|^2\). The neutral sector is the unchanged true free AP kernel. Its full Fourier gap follows by the preceding neutral squared-crossing comparison to \(R_{\rm f}\). All lower coefficients involve at least this same squared neutral factor and bounded additional hard crossed kernels. Their row \(\ell^1\) norms are bounded by the uniform row \(\ell^2\) bounds and entry bounds, so on the small fixed \(c_t\) arc they are dominated by the positive leading term even without an odd-angle cancellation.

At \(a=r/N=c_t/V\), the minima for these blocks after coherent angle integration are fixed positive scales (constants can depend on the chosen fixed \(c_t,t\)); e.g. relative \(F_2\) quadratic scale \((Va)^{-2}\), \(F_3\) quartic scale \((Va)^{-4}\). The same fixed-eight-space raw Pf completion controls the transfer to the genuine independent transverse Haar balls of radius \(b=N^{-9}\). Each of these fixed site degrees uses at most four low pairs; degree six simply leaves additional **hard local** contractions, bounded uniformly from the coherent four-dimensional inverse-square spectral count. Each per-entry raw perturbation is bounded by \(C_t p_{\rm red}V^{-4}N^5 b\) as before. The maximum number of sites is still \(N^3\), so the \(N^8 b=o(1)\) relative operator comparison already pays for the **whole** spatial slice, including both chiralities. The actual gauge weight, conditional vacuum normalization and exact reflection-symmetric union are as in the enlarged chart; no density substitution or source filtering is needed.

Different Weyl chiralities and degrees, and the constant, are exactly orthogonal for these pure onsite primitive marks on the chart. At regular fields this is direct: same-side contact normal order removes all internal contractions, and the centered cross covariance is chiral odd before applying \(\Theta\), so reflected cross contractions exist only at matching degree and original chirality. Zero-point overlap with the constant vanishes for positive degree. At singular histories use the same raw-polynomial continuation: invertible fields are dense in the local connected real analytic chart by the explicit coherent detuned configurations. Thus the conditional full Gram of the six even onsite primitive blocks and the constant is positive semidefinite with a strict nonconstant slice floor; this statement does not include the primitive odd cubic or arbitrary positive-time gauge functions.

The angular and transverse conditioning is unchanged from the enlarged chart of native probability \(\exp[-\Theta(V\log N)]\). The result adds full signed spatial resolution, not ambient coverage or an improvement of the canonical score.
