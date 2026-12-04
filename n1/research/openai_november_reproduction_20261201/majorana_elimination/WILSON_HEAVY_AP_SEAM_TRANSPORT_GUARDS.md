# Physical AP holonomy guards from transported Cayley directions

Work at the original heavy Wilson–Majorana entry \(m=-1/2\), with the physical temporal gauge and full spatial history. Use the exact dressed state transfer notation from the [original dressed state transfer](WILSON_HEAVY_DRESSED_AP_STATE_TRANSFER.md): monodromy \(\mathcal M\), relative adjoint holonomy \(U\), propagation source map \(B_t=C_t^\dagger\gamma_0\), and native closure \(\Phi_N=-U\Phi_0\). The orientation reference at identity seam may come from an actual palindromic spatial history. Nothing here presumes that every reference has that sign.

## An angle-independent guard on a covariantly constant Cayley direction

For a sitewise real skew color generator \(K\), take its actual adjoint Cayley seam \(U_s=(I-sK)(I+sK)^{-1}\), \(0\le s\le1\), with continuous fundamental lift. With \(R=(\mathcal M+I)^{-1}\) and \(B=I-2R\), closure is invertible along the ray if \(\operatorname{Re}(BK)\succeq-(1-\eta)I\) for some \(\eta>0\): the factor \(I+sBK\) is then strictly accretive. For a spatial palindrome or static field, \(\mathcal M\) and \(B\) are Hermitian, so a sufficient check is \(\|[B,K]\|<2\), not \(\|BK\|<1\). A transported commuting direction permits arbitrary Cayley amplitudes; no hemisphere restriction is involved. More generally the exact identity \(2\operatorname{Re}(BK)=[B,K]+K(B-B^\dagger)\) provides a check away from reflection.

The test has a direct original local bound. Write \(\iota\) for insertion on slice \(N-1\), and \(E\psi=(\psi^-_0,-\psi^+_{N-1})\). A forcing with only that slice nonzero and \(B_{N-1}f_{N-1}=w\) gives, exactly,
\[
 R=-E D_I^{-1}\iota B_{N-1}^{-1}.
\]
No monodromy product bound is needed. Extend the sitewise \(K\) unchanged to all temporal slices in temporal gauge. Let
\[
 \epsilon_{\rm all}=\max_{t,\;e=(x,y)\ {\rm spatial}}
  \|K_x-\operatorname{Ad}(U_{t,e})K_y\operatorname{Ad}(U_{t,e})^{-1}\|.
\]
In this formula \(U_{t,e}\) is the original fundamental spatial link, distinguished from the temporal adjoint seam. Then \([D_I,K]\) has no temporal contribution and bounded-degree spatial blocks bounded by \(C\epsilon_{\rm all}\). Both \(E,\iota\) intertwine \(K\). The endpoint matrix \(B_{N-1}^{-1}\) is an explicit bounded expression in the slice \(A_{N-1},V_{N-1}\) (and a fixed spin sign); hence its commutator has the same bound. Resolvent differentiation gives
\[
 \|[B,K]\|\le C\epsilon_{\rm all}
 (\|D_I^{-1}\|+\|D_I^{-1}\|^2).
\]
For reflected/static histories with a native uniform heavy gap this allows very large seam angles whenever the transported direction is sufficiently flat, without relying on an estimate of the size of the Cayley matrix itself. Strictly speaking exact angle \(\pi\) is excluded by a finite Cayley chart.

## Defect-shielded seam deformation without a reflected history

For a reference physical seam \(U_0\), varying by \(U_0U_s\) fixes all links except on that seam. For each oriented spatial edge in the slice connected by the terminal end of the seam, let \(\epsilon_{\rm seam}\) bound the transported difference of the two \(K\)'s across that edge. The adjoint Cayley identity
\[
 U_s(K_x)-U_s(K_y^\parallel)
 = -2s(I+sK_x)^{-1}(K_x-K_y^\parallel)(I+sK_y^\parallel)^{-1}
\]
gives chord difference at most \(2s\epsilon_{\rm seam}\) since \(K\) is skew. Consequently each affected original seam-plaquette chord is bounded by its value at the reference plus \(2\epsilon_{\rm seam}\); this follows by inserting the parallel transport of the rightmost Cayley factor across the fixed terminal spatial edge and using unitary invariance of the operator norm. Other plaquettes do not change. It suffices for the reference seam faces to lie below the original \(1/240\) heavy local threshold with margin \(2\epsilon_{\rm seam}\). Any thresholds attached to nearby sites use the same neighboring face checks. The deformation depends on the transported direction, not merely the magnitude of the holonomy.

Now suppose a fixed original defect projection \(P=JJ^\dagger\) encloses all remaining bad sites and is separated by distance \(r\) from the two temporal seam endpoint slices. The actual regular heavy reference \(G_s=\gamma_5 D_{U_0U_s}+iP\) is uniformly invertible and exponentially local by the heavy regular-gap and defect-bordered estimates in draft #268. Those estimates apply for a fixed projection possibly enlarged to enclose all bad sites; the added mass term is supported on the same separated set. There is no assumption of a positive physical Pf on the deformed fields. By the exact defect factorization physical invertibility is equivalent to invertibility of
\[
 \mathcal D_s=I-iJ^\dagger G_s^{-1}J.
\]
The unperturbed and perturbed original matrices differ only in hops across the two endpoint slices. Put \(Q\) for their combined site projection; \(\Delta G_s=Q\Delta G_sQ\) with uniform bounded norm even for large seam angle. The resolvent identity gives
\[
 \mathcal D_s-\mathcal D_0
 = iJ^\dagger G_s^{-1}Q\,\Delta G_s\,QG_0^{-1}J,\qquad
 \|\mathcal D_s-\mathcal D_0\|\le C e^{-2cr}.
\]
For the last bound use the norm of the exponential off-diagonal kernel between the two projected sets by a lattice shell Schur bound, reducing the decay exponent by a fixed amount. There is no volume or defect-cardinality factor in this operator norm. The trace norm variant is at most \(C\sum_{x\in\operatorname{supp}P} e^{-2c\,d(x,Q)}\) by applying Hilbert–Schmidt bounds to the two resolvent fragments and summing the lattice-kernel squares over \(Q\). In particular the same actual oriented Pfaffian sign is preserved along all \(s\) whenever
\[
 \sigma_{\min}(\mathcal D_0)>Ce^{-2cr}.
\]
The sign conclusion is from the continuous physical fundamental link path and the exact bordered determinant, never from the phase of the complex regular Pfaffian alone. If \(P=0\), there is simply no reduced resonance to control. If the stronger bound \(\|\mathcal D_0^{-1}\|Ce^{-2cr}\le1/2\) holds, the trace-norm bound also controls the change of the continuous reduced log determinant by at most \(2\|\mathcal D_0^{-1}\|\|\mathcal D_s-\mathcal D_0\|_1\); it is *not* a bound on the regular vacuum factor.

This is a new geometric signed chart extending the given orientation across large holonomy without reflection, provided the seam avoids the actual resonances on their native exponential scale. It does not compare the chart weight, exterior, or signed current to the true full partition. If one wants a normalized signed result the missing supplier is the original measure's probability and actual Pfaffian/source weight of seams with these joint geometric and resonance properties. No score change.

The defect-shielded argument also works with the physical adjoint exponential path \(U_s=e^{sK}\). Duhamel bounds the transported difference by \(s\epsilon_{\rm seam}\), since both intermediate exponentials are unitary. This permits the exact endpoint angle \(\pi\) when a transported skew logarithm with the stipulated regularity is supplied. The separate Cayley accretivity test still uses its finite Cayley chart. At the free heavy anchor a spatially constant same-axis seam rotation has zero transported difference for every angle, so the shielded guard includes original physical fields beyond the hemisphere.

## Exponentially flat physical Pf weight for a parallel twist

A precise magnitude comparison is available on the defect-free, exactly parallel subchart. Take a sitewise real axis \(J_x\in\mathfrak{so}(3)\) of unit operator norm, covariantly parallel along every original spatial link and independent of time in temporal gauge. Its local eigenvalues are \(0,\pm i\). Begin at identity seam with every native adjoint plaquette chord below the heavy threshold. Vary the genuine physical reference seam by \(\exp(xJ_x)\), \(x\in\mathbb R\). Every plaquette chord is unchanged, including the temporal seam, because the transport of the axis is exactly parallel. Thus the original Wilson matrix is uniformly invertible for every real \(x\) by the heavy no-defect square estimate. Its oriented Pfaffian \(p(x)\) is real nonzero and has the anchor sign.

Complexify \(x\) to \(z\); the seam can be distributed as factors \(\exp(zJ_x/N)\) on every temporal link. This is exact by the sitewise similarity with powers of \(\exp(zJ_x/N)\); it extends analytically off the real axis because the spatial hops commute with the parallel transport of \(J\). It preserves AP signs. Hence the determinant of the distributed matrix equals that of the seam matrix exactly. For \(z=x+iy\), the distributed fixed-degree Wilson operator is an \(O(\exp(|y|/N)-1)\) norm perturbation of its real-\(x\) value, so it retains a uniform inverse in \(|y|\le cN\). Its \(z\) derivative has operator norm \(O(N^{-1})\) there. Consequently the logarithmic derivative of the original seam Pfaffian is
\[
 F'(z)=\frac{p'(z)}{p(z)}
      =\frac12\operatorname{Tr}(D_{\rm distributed}(z)^{-1}D_{\rm distributed}'(z)),
 \qquad |F'(z)|\le C N^3 .
\]
The original seam \(p(z)\) is analytic because the fixed charge-transpose identities continue from real \(z\), and never zero on this strip. It is \(2\pi\)-periodic in the adjoint rotation; a fundamental lift differing by the center leaves the original fermion matrix unchanged. The real continuous logarithm of \(p(x)/p(0)>0\) has no winding, so the mean of the \(2\pi\)-periodic logarithmic derivative is zero. Fourier contour shift to imaginary distance \(cN/2\) bounds every nonzero mode of \(F'\) by \(C N^3 e^{-cN|k|/2}\). Integrating along any principal real period yields
\[
 \sup_{x\in\mathbb R}\left|\log\frac{p(x)}{p(0)}\right|
 \le C N^3 e^{-c'N}.
\]
The Wilson bosonic action, in its fundamental form, is also unchanged on this parallel family: the fundamental lifts of the axis obey the same conjugation law, and the seam plaquette is unchanged. Thus this is a bound on the **original signed pointwise vacuum weight**, not just an algebraic crossing. It is conditional on exact parallelism and the defect-free native square gap, and is not a lower bound on the measure of that subchart.


In fact the regular vacuum part of the same winding bound does not require the defect set to be empty. An exactly parallel twist keeps every adjoint local chord fixed, so fix the full defect projection \(P\). It is sitewise scalar and commutes with the similarities distributing \(J\); the original regular \(G(z)=\gamma_5D(z)+iP\) obeys the same \(O(N^{-1})\) derivative and \(cN\) analyticity strip, by the regular square gap. Its oriented regular Pfaffian may be complex. Its winding is nonetheless zero: add \(i\varepsilon I\) to \(G(x)\) along real \(x\), for \(\varepsilon>0\); the imaginary part \(P+\varepsilon I\) is strictly positive, so no zero arises. Keeping \(\varepsilon>0\), shrink the Hermitian \(H(x)\) to zero, still with no zero, leaving the constant loop \(i(P+\varepsilon I)\). The charge-skew factors remain compatible throughout; alternatively zero determinant winding implies zero Pfaffian winding by the square identity. Starting this homotopy at \(\varepsilon=0\) is safe by the proven regular gap. Contour-shifting the regular logarithmic derivative therefore gives the same \(O(N^3e^{-c'N})\) bound.

Combine this with the physical reduced Schur comparison when the defect set lies at distance \(r\) from the changed seam, \(\mathcal D_0\) is invertible, and \(\|\mathcal D_0^{-1}\|Ce^{-2cr}\le1/2\). The native signed scalar weight then has the initial sign and its ratio satisfies
\[
 \left|\log\left|\frac{p(x)}{p(0)}\right|\right|
 \le C N^3e^{-c'N}
       +C\|\mathcal D_0^{-1}\|\sum_{y\in\operatorname{supp}P}e^{-2c d(y,Q)}
\]
uniformly in the parallel angle. This follows from the exact identity \(p^2/p_{\rm reg}^2=\det\mathcal D\) with fixed charge normalization and the principal relative log of the small reduced perturbation. No sign of the complex regular Pfaffian has been substituted for the original signed real one.
