# Exact residual-color first trace cancellation and ℓ² defect stability

This improves the ℓ¹-budget of ADJOINT_OVERLAP_LOCAL_OFFSTATIC_TORON_STABILITY.md, on the same conditional centralizer-Haar family with static Abelian spatial (possibly nonflat) reference, fixed terminal resolution, and exact AP overlap. Use the already verified uniform local capped inverse estimate and Wilson kernel gaps. Let \(U_e=e^{a_e}U_e^{(0)}\) with actual \(a_e\in\mathfrak{su}(2)\), localized away from the temporal wrap collar so the actual Wilson/collar angular factor is unchanged. For the general nonflat Abelian reference require \(a_e\) orthogonal to the common Cartan generator at every changed link. These are genuinely noncommuting, potentially time-dependent defects. The energy \(\mathcal E=\sum_e|a_e|^2\) is uniformly small; the number and ℓ¹ sum of defects need not be bounded. An angular-log-weight oscillation bound could replace the seam support restriction, as in the earlier proof.

## Relative Hilbert--Schmidt and trace remainder

Expand \(H_W-H_{W,0}=L+Q\) in the actual link rotations at the reference: \(L\) is linear and \(Q\) coefficientwise \(O(|a_e|^2)\), with bounded coordinate incidence at every row of the native finite-range Wilson kernel. Thus \(\|H_W-H_{W,0}\|_2=O(\mathcal E^{1/2})\) in the Hilbert--Schmidt norm (one can see this by squared row norms and bounded incidence); the operator-norm deviation also is small for small \(\mathcal E\). If \(R_0(z)\) is its reference contour resolvent, the earlier uniform local capped columns and exponential resolvent rows give a uniform bound for each row of \(R_0(z)\widetilde D_0^{-1}\). Applying a coordinate row-by-row Cauchy–Schwarz with the bounded number of affected neighbors gives
\[
 \|(H_W-H_{W,0})R_0(z)\widetilde D_0^{-1}\|_2\le C\mathcal E^{1/2}.
\]
For Q the direct rank-one coefficient expansion gives the stronger trace norm \(O(\mathcal E)\) after the same right factors. Expand the resolvent difference exactly, with \(R(z)=(H_W-z)^{-1}\):
\[
 R-R_0=-R_0LR_0-R_0QR_0+R(H_W-H_{W,0})R_0(H_W-H_{W,0})R_0 .
\]
On the quadratic term use the product of two Hilbert--Schmidt norms (bounded left factor \(R(H_W-H_{W,0})R_0\) in HS and the right relative factor as above). After the sign contour integral and left unitary gamma factor, this proves
\[
 \|(D-D_0)\widetilde D_0^{-1}\|_2\le C\mathcal E^{1/2},\quad
 \|(D-D_0-\dot D)\widetilde D_0^{-1}\|_1\le C\mathcal E,
\]
where \(\dot D\) is the exact linear variation on the native Wilson background. The same statements hold with the uncapped \(D_0^{-1}\) on the AP-good holonomy interval G. They do not require independent defects or spatial Fourier for the updated operator.

## Exact first trace cancellation, including canonical top at physical zeros

Global Cartan color acts unitarily and commutes with the reference \(D_0\), capped inverse (choose a preserving polar extension on zeros), and all reference resolvents. Each transverse Lie perturbation has only nonzero Cartan weights in the adjoint operator variation; its Cartan orbit average is exactly zero, and remains so after the exact reference resolvents. Therefore the actual first traces
\[
 \operatorname{Tr}(\dot D D_0^{-1})=0\quad(\Omega\in G),\qquad
 \operatorname{Tr}(K^\dagger\dot D\widetilde D_0^{-1})=0,\quad
 K=D_0\widetilde D_0^{-1},
\]
vanish independently for every angular holonomy and every transverse configuration, not just in an approximate product-weight average. Averaging over global Cartan here is an exact symmetry identity within a linear trace; it is not a replacement of the physical Pfaffian numerator.

For the canonical top use \(F=(D+tP_b)\widetilde D_0^{-1}=K+E+C_b\) with \(E=(D-D_0)\widetilde D_0^{-1}\), \(C_b=tP_b\widetilde D_0^{-1}\). Keep the changed actual root projection, rank ≤r, and \(\|C_b\|\le t/\epsilon=O_{M_t}(1)\). The upper bound \(\log|\det F|\le\tfrac12\operatorname{Tr}(F^\dagger F-I)\) extends to singular F as well. The reference contribution is nonpositive since \(K\) is contractive. The linear \(K^\dagger E\) trace is \(O(\mathcal E)\) by the exact first-trace cancellation and trace remainder. All other E terms are bounded by \(O(\mathcal E+r)\) using HS squares and the true contact HS norm \(O(\sqrt r)\). The \(K^\dagger C_b\) trace is bounded by the genuine shifted rank-\(r\) trace norm. Consequently the actual canonical top obeys \(T_b\le C_{M_t}\exp(C\mathcal E)\widetilde F_0\) at all angles, including exact fine Pf zeros.

On G let \(E=(D-D_0)D_0^{-1}\) now. For small enough \(\mathcal E\) its operator norm is ≤1/2 by the HS estimate. The exact log determinant at I has first trace \(O(\mathcal E)\), and all higher traces have bounded absolute sum \(\sum_{j\ge2}|\operatorname{Tr}E^j|/j\le C\|E\|_2^2\) by the geometric norm bound. Consequently \(|\operatorname{Pf}CD|\ge \exp(-C\mathcal E)|\operatorname{Pf}CD_0|\) on G with the proper continued real sign. The true top-Haar angular comparison, source minors and original fixed-resolution canonical spectral event therefore persist, with the same proof as the ℓ¹ perturbation result. Singular-value count at the \(1/N\) window also persists by the small relative operator norm and the previous minimax argument.

## Flat-reference refinement: general spatial colors and zero net temporal Cartan drift

For an entirely flat temporal-toron reference, the same theorem allows arbitrary Cartan components on spatial links and temporal Cartan perturbations whose total signed Cartan increment is zero. Choose uniform-toron gauge where the flat reference is translation invariant; passing from wrap gauge does not change Cartan components. The first trace functional for each direction and each Cartan link variation then has a site-independent coefficient, for both traces above, by exact lattice translations. Sum a uniform spatial increment to obtain the derivative of the reference determinant under a spatial harmonic twist. It is zero by spatial momentum reflection about zero, since all reference spatial grids are periodic and the scalar overlap singular value is even in each shifted spatial phase. For the capped contraction the real trace is the derivative of \(\frac12\operatorname{Tr}g(D^\dagger D)\) for \(g'(x)=(x^m+\epsilon^{2m})^{-1/m}\), also even under this spatial phase reflection; the identity follows by differentiating the trace spectral function at fixed reference. For temporal Cartan increments, the imposed zero site-sum kills the single constant coefficient, with no replacement of the physical temporal holonomy. Thus all required real first traces vanish for this larger genuinely off-static flat-reference deformation class. Nonflat static references lack the site-independent Cartan derivative in general; longitudinal perturbations there still need a verified cancellation for their actual linear functional.

These are cutoff-uniform perturbative stability results for bounded small total transverse/selected \(\ell^2\) energy and fixed terminal rank in the conditional toron family. They permit positive support count with amplitudes correspondingly vanishing, or arbitrarily many square-summable defects with divergent \(\ell^1\) sum, but do not include the thermally typical extensive \(\mathcal E\) of the ambient ensemble, nor solve an ambient probability or change a score.
