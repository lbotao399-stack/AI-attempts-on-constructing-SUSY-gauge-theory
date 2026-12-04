# Exact reflected Green/native ratio for a frozen physical clover-color factor

At \(N=36,\beta=4\log36\), choose one spatial bond of a flat fixed exterior. Its four purely spatial Wilson plaquettes have identity staples, giving half-slice Boltzmann factor \(e^{2\beta x}\) (up to an irrelevant common constant), where \(u=x+\mathbf q\) is the SU(2) quaternion. One elementary projected magnetic clover leaf at a neighboring clover center contributes the fundamental axial factor \(q_3\) up to a constant and a sign. For completeness the center-even axial factor of the adjoint rotation \((R_{10}-R_{01})/4=x q_3\) is also evaluated. Consider the same factor \(Y=e^{s x}q_3\) or \(Y=e^{s x}xq_3\), \(s=2\beta\), on both sides of the temporal link cut and the actual physical \(K_\beta\) there. We compute the exact compact Haar ratio \(\langle Y,G_\nu Y\rangle/\langle Y,K_\beta Y\rangle\) with \(\nu^2=18150\). This is a **local clover-color and staple factor**, not the complete coherent spin/Fock/AP propagated source. The missing remainder of the actual reflected endpoint is not treated as a spectator with the same bound. Any common vacuum normalization on the two displayed local readings cancels.

For the unit normalized invariant derivative \(X\) in direction \(e_3\), \(Xx=-q_3\). The two factors are \(-X f_s(x)\) for \(f_s=e^{s x}/s\) and \(f_s=e^{s x}(sx-1)/s^2\). The real irreducible characters \(\chi_d\) are orthonormal in normalized Haar, with Casimir \(d^2-1\). Integration by parts in the angle gives their \(e^{s x}\) coefficients \(2d I_d(s)/s\). The character coefficients \(b_d\) of the two primitives for \(d\ge2\) therefore are
\[
 b_d^{\rm fund}=\frac{2d I_d(s)}{s^2},\qquad
 b_d^{\rm adj}=2d\!\left[\frac{I_{d+1}(s)}{s^2}+\frac{(d-2)I_d(s)}{s^3}\right].
\]
The derivative commutes with each kinetic irrep and rotational symmetry gives \(\|X\chi_d\|^2=(d^2-1)/3\). Thus the actual nonnegative spectral masses of the local factor are \(w_d=b_d^2(d^2-1)/3\), summed against \(\lambda_d(\beta)=2e^{-\beta}I_d(\beta)/\beta\) or \(\nu^2/(\nu^2+d^2)\). The trivial \(d=1\) derivative vanishes; omitting it is exact.

The following results were independently enclosed by integer rational arithmetic with denominator \(10^{60}\):
\[
\begin{array}{c|r|r|r}
 &F/A&F_{d>8}/F & (0.0009 A_{d\le8}+2.68\,10^{-6}F_{d>8})/A\\
q_3 &395.4109778664738122\ldots&0.4152378652117976\ldots&0.001272348920947666\ldots\\
xq_3&414.1318789106963594\ldots&0.4375681612086730\ldots&0.001313013718197471\ldots
\end{array}
\]
The third column of numbers bounds the local modulus Gram of the signed cap correction in the stiffness/defect ranges in WARD_HEAVY_NATIVE_PROJECTOR_FREE_CAP.md. It uses the exact spectral split from the fixture, not a fitted kinetic tail of the full Ward source. The size of \(F/A\) demonstrates why even a low-factor positive Green glue is not normalized the same as an ordinary kinetic cut. None of these relative estimates controls error in a nearly cancelling full signed numerator without its actual source norms and margin.

For rigorous infinite sums the script uses the positive series \(I_d(x)=\sum_{j\ge0}(x/2)^{2j+d}/[j!(d+j)!]\) with outward rounding through term 240, and bounds the remainder by twice the next term since \(s<29\). The ratio \(I_{d+1}/I_d\le s/[2(d+1)]\) follows termwise. It implies \(b_{d+1}/b_d\le s/(2d)\) for the first primitive and \(\le s(d-1)/[2d(d-2)]\) for the second. For \(d\ge128\) in either case \(w_{d+1}/w_d<1/32\), so all tails above 127 are bounded by \(32w_{128}/31\); both glue multipliers are at most one. The beta computation uses \(4\log36=16\,\mathrm{atanh}(5/7)\) with positive terms and a geometric tail; \(e^{-\beta}=36^{-4}\) exactly.

## General finite local slice input, with actual endpoint coefficients required

For an actual endpoint known in the polynomial form \(e^{s\operatorname{Re}(a^{-1}u)}P(u)\) on the chosen link with \(a\in SU(2)\), and Hilbert-space-valued \(P\) of fundamental polynomial degree \(D\), its representation support before the staple is in dimensions \(\le D+1\). Keep explicitly every coefficient of \(P\), including coherent electric/magnetic insertions and full gauge transport. A translation by \(a\) preserves irrep support. Truncating the central staple expansion at character dimension \(L\) produces a band-limited polynomial of dimensions \(\le L+D\) by the SU(2) tensor product rule, and the norm of the error is bounded by
\[
 \left(\sum_{d>L}d\,\frac{2d I_d(s)}s\right)\|P\|_{L^2},
\]
using \(|\chi_d|\le d\). The sum has an explicit factorial tail from the same positive recurrence. For either positive bounded glue \(W=K_\beta,G_\nu\), a certified finite result \(\|W^{1/2}Y_L\|\) extends to the full one-link endpoint with additive norm error at most that amount (or smaller if \(\|W\|\) is used). This supplies an implementable exact alternative to integrating the coordinate Green singularity, *when* the actual Hilbert-valued \(P\) is supplied at the cut. Adjacent propagations and interactions may put an incoming function of \(u\) into \(P\); such a function is not asserted polynomial merely because one coherent local slice multiplier is. The restriction and its exact values carry no unrestricted Ward or score implication.

## Signed local comparison at the outer benchmark cutoff

For the boundary cutoff \(\delta=1/28\) (only a local kernel benchmark, not asserting a positive full-operator gap at the endpoint), \(\rho=\arcsin(1/56)\) lies between \(1/56\) and \(1/55\). Write \(W=\|Y\|^2=\sum w_d\), \(M_2=\sum(d^2-1)w_d/W\). The pointwise character approximation and both center caps give
\[
 \left|\frac{\langle Y,K_{\rm cap}Y\rangle}{(A_++A_-)W}-1\right|
 \le \frac{\rho^2 M_2}{6}+\frac{2A_-}{A_++A_-}
 \le \frac{M_2}{6\cdot55^2}+2\cdot36^{-4}.
\]
The last comparison uses \(e^{-2\beta\cos\rho}\le e^{-\beta}=36^{-4}\), not a deletion of the far cap. The same proof shows the signed reflection correction is \(-\langle Y,K_{\rm cap}Y\rangle\), with an actual strict sign on either benchmark. The positive Bessel tail gives \(M_2\) approximately 71.58698 and 74.24127 respectively (the tail for \((d^2-1)w_d\) is geometric with ratio \(<1/16\)). Combining with elementary cap radius, Haar volume and tilt enclosures (\(\sin t\ge t(1-\rho^2/6)\) and \(e^{-\beta(1-\cos t)}\ge 1-\beta\rho^2/2\)) proves
\[
 \frac{\langle Y,K_{\rm cap}Y\rangle}{A}\in
 \begin{cases}
 (0.00047637,\ 0.00050661), &Y=e^{s x}q_3,\\
 (0.00049893,\ 0.00053067), &Y=e^{s x}xq_3 .
 \end{cases}
\]
These are actual signed bounds, tighter than the source modulus-envelope data, but apply only to the local factor, not the coherent cross contraction of two different complete physical marks.
