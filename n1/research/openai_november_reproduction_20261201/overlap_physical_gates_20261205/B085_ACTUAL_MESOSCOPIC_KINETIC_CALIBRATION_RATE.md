# Native mesoscopic linear kinetic calibration at the free value, with a power rate

On the actual cofinal AP massless adjoint-overlap family \(N=32\cdot3^j\) with original Wilson gauge action, original collar and normalized overlap-Majorana Pfaffian, let \(A=D^\dagger D\), \(H=|W|\) for the actual Wilson donor, and \(S=D^{-1}-I\) on nonsingular fields. Use the [original signed nearest-neighbor Clifford contraction](B085_NATIVE_SIGNED_CLIFFORD_SOFT_KINETIC_READER.md)
\[
 K_M=\operatorname{ReTr}\!\left[\frac{W-W^\dagger}{2}(1-A)^M S\right],
 \qquad N_M=\operatorname{Tr}(1-A)^{M+1}.
\]
This is the same native linear signed two-point diagnostic as before; no contact or gauge-law convention is changed. Write \(\beta=4\log N\) with the same coupling constants as the canonical trajectory, \(V=N^4\), and choose
\[
 R=\lfloor c_0\beta^{1/8}\rfloor,\quad M=\lceil R^2\rceil
\]
with a sufficiently small fixed \(c_0>0\). For large cutoff there is an event of original probability at least \(1-e^{-cV}\) on which
\[
 N_M\ge c\,V/R^4,\qquad
 \left|\frac{K_M}{N_M}-2\right|\le C\beta^{-1/4}.
\]
The same rate holds for the ratio of original expectations and for the expectation of the bounded pointwise ratio (using any bounded convention at zero spectral count). This is **mesoscopic** calibration, at singular scale \(1/R\) and quasi-local filter range \(O(R^2)\) lattice units; it is not a physical \(N^{-1}\) soft-mode wave residue or a Ward mass theorem.

## True energy shell and many actual mesoscopic eigenmodes

The [canonical running massless pressure theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/running_massless_pressure.md) with its matched bare gauge powers gives total plaquette energy \({\cal E}\le C V/\beta\) in precisely this ensemble except on an \(e^{-cV}\) event. Take a packing of disjoint side-\(O(R)\) four-dimensional cubes with a small fixed number of site boundary layers. Discard cubes with any needed face larger than chord \(\varepsilon=R^{-2}\). Since each such plaquette costs \(c\varepsilon^2\) energy and hits at most a fixed number of packed cubes, the discarded fraction is \(\le C R^4/(\beta\varepsilon^2)=C R^8/\beta\); choosing \(c_0\) keeps it small. A negligible number near the AP seam can also be omitted; alternatively its sign is a flat local spin gauge. Original physical boundary conditions are never changed.

Within a good cube put the covariant links into the root lexicographic tree frame. For adjacent lifted vertices, the difference between their fixed root paths with the intervening native link is the product of at most \(C R\) conjugated elementary plaquettes: commute this link past the later coordinate segments, then cancel the matching segments. Thus actual links in the needed interior are within \(C R\varepsilon\) of identity in this frame. Choose a normalized smooth free cell bump with covariant transport in the frame, away from the cube boundary by at least two sites. Pointwise width and support guarantee the free covariant shifts of the bump differ by \(O(R^{-1})\) in \(\ell^2\) and the transport error is \(O(R\varepsilon)\). Consequently on the span of one such column per good cube,
\[
 \|(W+I)\psi\|+\|(W^\dagger+I)\psi\|\le C R^{-1}\|\psi\|.
\]
The enlarged support of the actual stencils stays disjoint, so this bound holds for every linear combination, not just for isolated columns. There is no need to extend a comparison gauge field outside a cube.

Now \(H^2-I=W^\dagger(W+I)-(W^\dagger+I)\). The original donor gap gives
\(\|(H-I)\psi\|\le C\|(H^2-I)\psi\|\), by the functional identity with \((H+I)^{-1}\). In the true trial space \(H\psi\), with dimension unchanged and \(\|H\psi\|\ge g\|\psi\|\), use exactly \(2DH\psi=(W+H)\psi\). This yields rank \(\ge c V/R^4\) at physical-overlap singular threshold \(C/R\) by min-max; it does not substitute a Wilson eigenvalue. Those eigenmodes carry a fixed weight in \((1-A)^{M+1}\) for large \(R\), proving the lower bound on \(N_M\).

## Lower and upper rates for the actual signed contraction

The fieldwise polar trace identity is \(K_M=2\operatorname{Tr}[H(1-A)^{M+1}]\). The [native local-plaquette donor and eigenvalue bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/plaquette_low_mode_count.md) gives \(H^2\ge I-W_{\rm loc}\) with a nonnegative diagonal plaquette potential \(0\le W_{\rm loc}\le1/2\); hence \(H\ge I-W_{\rm loc}\) by operator monotonicity. The same bound gives \(\sum_x W_{\rm loc}(x)^2\le C{\cal E}\). Put \(r_x=\operatorname{tr}_{\rm spin,color}[(1-A)^{M+1}]_{xx}/N_M\). Then \(r_x\ge0,\sum r_x=1,\sup r_x\le C R^4/V\). Weighted actual plaquette exposure is therefore
\[
 \sum_x r_x W_{\rm loc}(x)
 \le C R^2\sqrt{{\cal E}/V}\le C R^2/\sqrt\beta .
\]
This bounds the deficit below 2 without assuming delocalization of any individual eigenvector.

For the upper, in an actual \(V_{\rm pol}=2D-I\) eigenvector of singular \(x^{1/2}\), the exact \(\operatorname{Re}W\ge-I\) yields \(\langle H\rangle\le (1-2x)^{-1}\le1+4x\) if \(x\le1/4\). Otherwise the fixed donor bound also gives \(\langle H\rangle\le 1+C x\). Let \(F(x)\) count the full actual eigenvalues of \(A\) at most \(x\). The same native counting theorem and the energy event imply \(F(x)\le CV(x^2+\beta^{-1}+N^{-4})\). For \(g(x)=x(1-x)^{M+1}\), endpoints zero,
\[
 \sum_j g(x_j)=-\int_0^1 F(x)g'(x)\,dx
 \le C V\big[M^{-3}+(\beta^{-1}+N^{-4})M^{-1}\big],
\]
using \(|g'(x)|\le[1+(M+2)x]e^{-Mx}\). Dividing by \(N_M\ge cV/M^2\), the upper error is \(O(M^{-1}+M/\beta+M/N^4)\); combining with the lower error and balancing \(R^{-2}\) against \(R^2/\sqrt\beta\) gives the claimed \(O(\beta^{-1/4})\), with no extra logarithm. Both \(K_M,N_M\) are bounded by \(C V\), and whenever \(N_M>0\) their ratio is uniformly bounded even on the rare complement; hence both stated ensemble versions follow.

This is an actual **signed** probe normalization on a controlled mesoscopic band using the native action and AP kernels. The spectral scale \(1/R\) shrinks only logarithmically in lattice cutoff, and \(1/R\) is much larger than \(N^{-1}\). No inference is made about an individual temporal direction, actual gauge-curvature Ward legs, long physical-time propagation, or the locality of the full filtered inverse. Independent scoped proof check; no score change.
