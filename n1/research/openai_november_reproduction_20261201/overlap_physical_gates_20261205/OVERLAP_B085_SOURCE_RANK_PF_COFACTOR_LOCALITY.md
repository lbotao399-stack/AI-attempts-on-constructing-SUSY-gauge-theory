# Raw Pfaffian source-rank replacement for retained positive-width Schur locality

Use the actual positive-width coarse Gaussian of #325 from the previous note. At a fixed actual fine background let \(A=D+(bc_b)^{-1}P\), with the same original physical \(B=b^{-1/2}Q\). The raw pivot body is \(p_A=\mathrm{Pf}(CA)\) in the original orientation (the global Gaussian normalization is common). \(CA\) is skew and \(A\) is accretive, since \(\operatorname{Re}A=D^\dagger D+(bc_b)^{-1}P\). A positive Dirac shift on any native-compatible orthogonal projector preserves accretivity and skew/real structures. Its oriented Pf is nonnegative: add \(\epsilon I\) and interpolate to a compatible positive identity operator, then send \(\epsilon\downarrow0\). A compatible projector commutes with the charge form and preserves real/Majorana structure; site coordinates with entire internal spin/color blocks furnish canonical examples.

## A source-rank inequality through singular exterior resonances

For such a projector \(J\), take \(X=JA^{-1}J\) on its range when invertible. \(X\) is accretive because \(\operatorname{Re}A^{-1}=A^{-\dagger}(\operatorname{Re}A)A^{-1}\), and \(C_J X\) is skew with unitary \(C_J\). Thus the singular values of \(X\) are doubled. The determinant lemma and the matrix inequality
\[
 |\det(I+\rho X)|^2=\det[(I+\rho X)^\dagger(I+\rho X)]\ge\det(I+\rho^2 X^\dagger X)
\]
give
\[
 \rho\,\|\mathrm{Pf}(CA)JA^{-1}J\|
 \le \mathrm{Pf}(C(A+\rho J)),\qquad \rho>0.
\]
Indeed each maximal singular value occurs at least twice, so the fourth root of the determinant on the right is at least \(\sqrt{1+\rho^2\|X\|^2}\). The raw inverse on the left means the Pf cofactor, which is polynomial. The inequality extends through singular pivots by first adding \(\epsilon I\), then taking the coefficientwise finite limit. No inverse Pf expectation is used. In a scalar bilinear test only choose \(J\) to contain the two actual leakage vectors and have the native compatibility above. One may generate that span by the finitely many fixed internal spin maps and complex conjugations, costing constant rank independent of volume; if also requiring strict spatial support, choose the coordinate projector onto their support with full site degrees. These are two alternatives: the constant-rank projector is a source-direction tilt and need not be a spatially local scalar mass. The vacuum itself is not tilted in the stated raw inequality, only in its positive majorant.

## Actual-to-completion comparison at raw source scale

Let \(A_0\) denote a completed near-flat fine history from the high-shell note. It agrees on every rooted source path inside the comparison region and uses the same AP seam. For inner unit coarse source directions \(u,v\), put \(f=B^Tu, h=B^Tv\), \(\Delta=A-A_0\), and \(g=\Delta A_0^{-1}h,\ k=\Delta^\dagger A_0^{-\dagger}f\). The exact second resolvent identity, first on invertible pivots and then as a raw polynomial, gives
\[
 p_A f^\dagger(A^{-1}-A_0^{-1})h
  =-p_A f^\dagger A_0^{-1}\Delta A_0^{-1}h+k^\dagger[p_A A^{-1}]g .
\]
Therefore the complete two-source raw error is at most
\[
 p_A\,|f^\dagger A_0^{-1}\Delta A_0^{-1}h|
    +\rho^{-1}\|k\|\|g\|\;\mathrm{Pf}(C(A+\rho J)),
\]
where \(J\) contains \(k,g\). In particular this comparison does not use an inverse bound on \(A\), or a positive hidden-mode determinant margin configuration by configuration. Arbitrary original spectator sources remain in the Gaussian completion; the inequality as stated is for the two-source kernel only, not for the entire simultaneous higher-current polynomial. Higher bordered raw Pf cofactors would require the corresponding exterior-power inequality and all physical source attachments; no deletion of contacts is claimed.

Take both sources a fine distance \(R\) inside the agreement region. If the actual and completion Wilson sign kernels both have a verified uniform gap \(\kappa>0\), polynomial/contour locality of differenced sign kernels gives \(\|\mathbf1_{\mathrm{in}}\Delta\|+\|\Delta\mathbf1_{\mathrm{in}}\|\le C e^{-c_\kappa R}\) on the inner half-buffer, apart from \(P\) across the block boundary. Choose buffer consisting of entire rooted blocks, at distance at least \(C b\); the old and new \(P\)'s agree there exactly. To see the overlap bound, expand the sign inverse square root in finite-range polynomials with exponential norm-convergent tail at fixed \(\kappa\); the terms supported between fields agreeing through the buffer cancel exactly before taking the tail. Boundedness of \(\Delta\) outside and weighted decay of \(\|A_0^{-1}\|\) inside then give
\[
 \|g\|+\|k\|\le C\sqrt b\,e^{-cR/b},\qquad
 |f^\dagger A_0^{-1}\Delta A_0^{-1}h|\le C b e^{-2cR/b},
\]
reducing \(c\) to cover the exponentially small inner block. To prove the bilinear estimate, use the two outside tails when both endpoints are outside the half-buffer, and the exponentially small field-dependence norm whenever an endpoint lies inside. Actual source factors on each end are included. The explicit \(b\) is harmless when \(R/b\) is chosen logarithmic. The displayed quantitative field dependence is not valid if the actual sign kernel has no such certified gap/locality; a gap on the completed comparison alone is insufficient.

## What is still needed to integrate

For any positive original gauge-law restriction \(\mathcal G\), the same derivation bounds the integrated absolute replacement error relative to the true unshifted pivot body on \(\mathcal G\) by
\[
 C b e^{-2cR/b}\big(1+\rho^{-1}\mathcal R_{\mathcal G}(\rho,J)\big),
 \quad
 \mathcal R_{\mathcal G}(\rho,J)=
 \frac{\int_{\mathcal G}e^{-\beta S}\mathrm{Pf}(C(A+\rho J))}
      {\int_{\mathcal G}e^{-\beta S}p_A}.
\]
This is a real rank/source-local ratio criterion (and remains meaningful for field-dependent compatible \(J\)); a polynomial ratio at \(\rho\asymp 1/b\) would suffice for logarithmically buffered near-flat replacement at the corresponding source scale. It is not a proof of the ratio, the true thermal frequency of near-flat buffers, or a conversion from the pivot-body normalization to the calibrated native Ward determinant. The two-direction exact hidden-resonance family in the previous note also explains why no *pointwise* bound on this ratio can follow from accretivity and rank alone: choose the invisible direction for \(J\), sending \(s\to0\) and keeping \(\rho>0\) fixed. Prior optimistic assumptions about ambient high-shell inverses are thus replaced by a specific positive-cofactor measurement, not silently reinstated.


## Several original marks and protected portal

The exterior-power variant is immediate but relevant to physical multiple contacts. Let \(V\) have \(2\ell\) orthonormal native source columns in \(\operatorname{ran}J\). The compression \(V^T C_J X V\) is skew; by its determinant and singular-value compression,
\[
 |\mathrm{Pf}(V^T C_J X V)|
 \le\prod_{i=1}^{\ell}\sigma_{2i-1}(X).
\]
Here the \(\sigma_j\) are sorted singular values with repetitions. The same determinant lemma gives \(\rho^\ell|p_A\mathrm{Pf}(V^T C_J X V)|\le\mathrm{Pf}(C(A+\rho J))\). Arbitrary columns bring their wedge-volume factor, bounded by the product of their norms. This bounds any fixed raw bordered coefficient through singular pivot, after each genuine Wick contact and each elementary external source has been accounted for in the original generating polynomial.

When \(J\le P\), the original energy estimate gives \(\|J A^{-1}J\|\le\alpha^{-1}\), \(\alpha=(bc_b)^{-1}\), even with highly singular exterior (interpret the raw version by real regulators). Hence \(\mathrm{Pf}(C(A+\rho J))\le(1+\rho/\alpha)^{\mathrm{rank}(J)/2}p_A\) in this portal, with exact continuation. One projected leg is already useful: for \(a\in\operatorname{ran}P\), \(\alpha\|PA^{-1}e\|^2\le\operatorname{Re}\langle e,A^{-1}e\rangle\) so
\[
 |\langle a,A^{-1}e\rangle|
 \le\alpha^{-1/2}\|a\|\sqrt{\operatorname{Re}\langle e,A^{-1}e\rangle}.
\]
After multiplying by \(p_A\), the raw rank bound and positive Cauchy–Schwarz in actual histories cost only the square root of a single transverse tilted/body ratio. Both legs in the measured root-average portal require no ratio whatsoever. The remaining task is specifically to exploit the \((1-P)\) components of the physical overlap-difference leakage, or to bound their positive tilted weight. A blockwise gauge transform by the actual root transports can trivialize \(P\), which isolates this problem to the overlap term rather than creating an automatic high-shell estimate. A near-flat cap in that gauge must still be checked quantitatively.


More generally use the exact energy portal \(M u=(Du,\sqrt\alpha Pu)\). Since \(\operatorname{Re}A=M^\dagger M\), \(\|M A^{-1}M^\dagger\|\le1\) by testing \(A u=M^\dagger w\) against \(u\); no global singular-value lower bound appears. Moreover \(D=D^\dagger V\) for the unitary \(V=2D-I\). Thus any leakage vector \(A\chi u_0\) with \(u_0=A_0^{-1}h\) is exactly in the proven portal, represented by \((V\chi u_0,\sqrt\alpha P\chi u_0)\) with norm controlled by the completed cap decay. Here \(\chi\) is any real block-constant outward cutoff vanishing on the source. If the gauges of the two histories make \(P\) identical, the precise identity
\[
 \Delta u_0=A\chi u_0-[A_0,\chi]u_0+\Delta(1-\chi)u_0
\]
follows from \(A_0u_0=h\), \(\chi h=0\). The first term is therefore entirely ratio-free; the middle term is only the annular overlap commutator, since \([P,\chi]=0\); the last term uses Wilson sign locality entirely in the agreement buffer. This extraction does not assert that the remaining commutator itself factors through \(M^\dagger\). It sharpens the physical source-local criterion: no exterior-wide tilt is needed even as a proof majorant; only the unrepresented annular/field-dependence directions require the low-rank cofactor bound.
