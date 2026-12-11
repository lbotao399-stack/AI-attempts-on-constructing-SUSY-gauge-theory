# Monotone normalized terminal pressure from the native overlap Cayley form

2026-12-11 11:42 UTC. Exact finite-volume comparison on the same gauge history; includes zeros and does not change the original collar. It provides a possible B02 pressure supplier conditional on a suitable larger-source original estimate.

Let \(D=(I+U)/2\) with \(U\) unitary on the real history, the physical normalized overlap convention. For a positive-semidefinite matrix \(0\le S\le I\), define the scalar \(F(S)=|\det[D+S(I-D)]|^{1/2}\). On source families with the physical charge and skew orientation, \(F(S)\) is the modulus of the corresponding ordered Pfaffian, with the scalar normalization specified below. The determinant comparison does not assert positivity of a signed coefficient.

**Order theorem.** If \(0\le S_1\le S_2\), then \(F(S_1)\le F(S_2)\). Let \(\mathcal K=\ker(I-D)^\perp\). On the complement, the columns of \(D+S(I-D)\) are exactly the identity. The determinant consequently reduces to the compression on \(\mathcal K\); the off-diagonal blocks of \(S\) do not enter it. On \(\mathcal K\),
\[
 D_{\mathcal K}+S_{\mathcal K}(I-D_{\mathcal K})
 = [J+S_{\mathcal K}](I-D_{\mathcal K}),\qquad
 J=D_{\mathcal K}(I-D_{\mathcal K})^{-1}.
\]
For the overlap circle \(J\) is anti-Hermitian: on an eigenvalue \(u\ne1\), its value is \((1+u)/(1-u)\), which is purely imaginary. Add \(\epsilon I_{\mathcal K}\) inside the first factor and interpolate by \(S_t=S_1+t(S_2-S_1)\). Since \(J+S_t+\epsilon I\) is accretive, so is its inverse (use \(\operatorname{Re}B^{-1}=B^{-\dagger}(\operatorname{Re}B)B^{-1}\)). The derivative of the log modulus determinant is the trace pairing of that positive real part with \(S_2-S_1\), hence nonnegative. The limit \(\epsilon\downarrow0\) proves the inequality, also when \(D\) has zero modes. No physical gauge history or measure is replaced by the auxiliary regularization.

**Original terminal specialization.** With actual partial-isometric transported row \(Q\) and \(P=Q^\dagger Q\), set \(s=t/(1+t)\). The exact normalization is
\[
 (I+tP)^{-1}(D+tP)=D+sP(I-D).
\]
Thus \((1+t)^{-\operatorname{rank}(P)/2}|\operatorname{Pf}\mathsf C(D+tP)|=F(sP)\) in the compatible Majorana convention. If \(\Pi_{\mathcal U}\) is the fine-space projection onto a physical support containing \(\operatorname{ran}P\), the pointwise comparison is
\[
 F(sP)\ \le\ F(s\Pi_{\mathcal U})\ \le\ F(sI)
              =|\operatorname{Pf}\mathsf C D_s|,\qquad
 D_s=sI+(1-s)D .
\]
It therefore holds after integrating against the actual gauge and collar weight, with no pointwise division by the potentially zero vacuum Pfaffian. The spectral limit at exact null is included. For a physical support projection, the controlling mass lift is spatially localized, not a global determinant replacement. One may enlarge \(\mathcal U\) or change source strength by operator order on the original histories, and then use the exact positive radial polynomial to compare its marked parts when their separate hypotheses hold.

The global mass upper bound may be far too large at the terminal scale because \(D_s\) changes all lattice sites. This result does not give a uniform larger-scale pressure at the physical B02 source strength. It also does not transfer sign or graded reflection positivity from the determinant modulus. The next supplied input must be a native **local support** pressure bound or a sharp enough global mass partition ratio at the actual scale.
