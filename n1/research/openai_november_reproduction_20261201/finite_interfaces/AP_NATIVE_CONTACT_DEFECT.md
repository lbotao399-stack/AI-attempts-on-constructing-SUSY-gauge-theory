# X4: separate the native AP contact defect from positive-time reflection

Fix a selected cutoff/subsequence at positive physical AP circumference \(\mathcal T_N=Na_N\to \mathcal T>0\). Keep the original physical spin seam, Gauss projection, positive transfer \(T_N\), and original signed vacuum. For a finite list of actual completed slice marks \(A_{i,N}\), include their adjoints in the list and assume only a uniform bound on their *native contact* Gram, not uniform operator norms over the cutoffs. A mark may be multiplied by a deterministic field renormalization. Define physical transfer energies \(E=-a_N^{-1}\log(T_N/\|T_N\|)\) on its support, and \(\rho_N=T_N^N/\operatorname{Tr}_{\rm phys}T_N^N\). Define the positive matrix-valued gap measure by
\[
 dM_{N,ij}(\lambda)=\sum_{\alpha,\gamma}\rho_{N,\gamma}\,
 \overline{(A_{i,N})_{\alpha\gamma}}(A_{j,N})_{\alpha\gamma}\,
 \delta_{E_\alpha-E_\gamma}(d\lambda).
\]
Use the Hilbert–Schmidt spectral projection instead of the sum when convenient. Rows \(\alpha\) in the kernel of \(T_N\), with \(\gamma\) in its support, contribute a mass at \(+\infty\) representing precisely the native zero-power cut. For an integer clock \(k\), the full reflected cross read at \(s=k a_N\), \(0<k<N\), is \(\int e^{-s\lambda}dM_{N,ij}\) with the kernel mass set to zero; the literal completed contact Gram is \(M_N([-\infty,+\infty])\). These equalities follow directly by inserting both thermal powers in the same trace, with no comparison vacuum.

## Positive escaped Gram and its uniqueness

For any linear combination \(A\) of the list, detailed balance on the finite real spectrum is \(d\mu_A(-x)=e^{-\mathcal T_N x}d\mu_{A^\dagger}(x)\) for \(x>0\). In particular, the negative tail is bounded by \(e^{-\mathcal T_N R}\|A^\dagger\|_{\rho_N}^2\), and polarized negative tails obey the corresponding matrix bounds. Pass to any matrix weak-* limit on the compactified real line; positive matrix measures have sequential compactness here by the contact bound and polarization. There is no negative-infinity mass. For \(s_N\to s\in(0,\mathcal T)\), the negative tail of the tilted measure has uniform bound \(C e^{-(\mathcal T_N-s_N)R}\) and the positive tail has bound \(Ce^{-s_N R}\). Thus the limiting positive-time reflected Gram is
\[
 G_{\rm int}(s)=\int_{\mathbb R}e^{-s\lambda}\,dM(\lambda),\qquad
 G_{\rm cut}=\lim G_N(0)=M(\mathbb R)+D,\qquad
 D=M(\{+\infty\})\succeq0 .
\]
In particular the regular boundary Gram \(\lim_{s\downarrow0}G_{\rm int}(s)=M(\mathbb R)\) always exists on such a fixed-circumference subsequence. The \(D\) term may incorporate both diverging finite physical gaps and kernel mass. It survives as an independent contact discrepancy, not as an extra positive-time OS state.

If the interior Gram is known on a dense set of clocks of any open physical-time subinterval and the completed contact Gram converges, the decomposition is unique along that cutoff sequence: equality of the interior Laplace integrals extends analytically to \(0<\operatorname{Re}s<\mathcal T\) by the displayed tail estimates, and uniqueness of Fourier transforms of the finite measures \(e^{-s_0\lambda}M\) at any \(s_0\) in the subinterval gives their equality. Therefore \(D\) is not a subsequence choice in that situation. If contact convergence is not known, use the decomposition along convergent contact subsubsequences; it does not supply that hypothesis.

## A direct Euclidean test with original clocks

For a Hermitian \(A_N\), pair the two thermal orientations as in [the native transition-window estimate](AP_NATIVE_ODD_TRANSITION_WINDOW.md). Write \(\nu_N\) for the folded physical-gap contact measure on \([0,+\infty]\) with total \(C_N(0)\). For \(0<s\le\mathcal T_N/2\) its exact deficit multiplier is
\[
 1-K_{\mathcal T_N,s}(g)=
 \frac{(1-e^{-sg})(1-e^{-(\mathcal T_N-s)g})}{1+e^{-\mathcal T_N g}} .
\]
At \(+\infty\) it is one. For \(g\ge2/s\) the multiplier is at least \((1-e^{-2})^2/2>1/3\), as \(e^2>7\). For \(g\le R\) it is at most \(sR\). Thus the original integer-clock deficit \(\Delta_N(s)=C_N(0)-C_N(s)\) satisfies
\[
 \tfrac13\,\nu_N([2/s,+\infty])\le\Delta_N(s)
 \le s R\, C_N(0)+\nu_N((R,+\infty]).
\]
Consequently contact closure \(D=0\) on the convergent sequence is equivalent to \(\lim_{\epsilon\downarrow0}\limsup_N\Delta_N(s_N(\epsilon))=0\) at the nearest positive native clock to \(\epsilon\). A finite Hermitian basis suffices for matrix tightness by positivity and Cauchy–Schwarz on the positive gap projections; use real and imaginary Hermitian parts for general marks. No fit to a physical energy, transfer gap estimate, or pointwise positivity of the signed path density is required to run the test. A single first-lattice-step loss tending to zero is not sufficient: even one spectral transition with \(g_N=a_N^{-1/2}\) and unit folded contact has \(\Delta_N(a_N)\to0\) but full escaped contact at every fixed positive time.

An independent useful regulator on bounded-at-cutoff \(A_N\) is the Gaussian real-time spectral filter on the support of \(T_N\), with convolution kernel \(\exp[-u^2/(2\epsilon^2)]/(\sqrt{2\pi}\epsilon)\) acting on \(u\mapsto e^{iuH_N}A_Ne^{-iuH_N}\). It is gauge- and grade-preserving, can use a weak operator integral, and multiplies each transition by \(e^{-\epsilon^2\lambda^2/2}\). It suppresses kernel modes by compression. Its equal-time Gram converges at fixed \(\epsilon>0\) to \(\int e^{-\epsilon^2\lambda^2}dM\), then to \(M(\mathbb R)\) as \(\epsilon\downarrow0\). The filter is a proof device; it does not replace the literal contact algebra, and it does not require that auxiliary real-time operations be implementable by a finite local change of the source.

## An actual native example of a full contact defect

Apply this to any single Hermitian dressed magnetogluino packet of [the strict-strip result](AP_NATIVE_ODD_TRANSITION_WINDOW.md) at zero source heat time. Its native contact norm squared is at least \(c/\beta_N\); normalize by the square root of that exact contact. The physical gap cutoff \(R\) corresponds to a dimensionless transfer cutoff \(a_N R\); for \(\beta_N=4\log N\), fixed \(\mathcal T>0\), and every fixed \(R\), eventually \(a_NR<a/\beta_N\) for the strict-strip constant \(a>0\). The earlier relative window exclusion then makes the native folded mass in every fixed physical window tend to zero. Its normalized contact is exactly one and every positive-time limit is zero, so \(D=1\). This is a gauge-singlet primitive on the actual signed AP normalization, not a finite-dimensional surrogate. For an unrenormalized family whose contact itself vanishes, the same estimate may give only the vacuous \(D=0\). Outside the strict strip one must still verify physical-time tightness or separately quantify \(D\) on the actual mass history. The result does not close X3/X4 or change the score.

[Exact finite replay](check_ap_native_contact_defect.mjs).
