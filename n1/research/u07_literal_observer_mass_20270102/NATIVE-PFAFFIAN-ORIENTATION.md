# Positive finite *physical* vacuum in the actual native ordering

This proves a finite-regulator source precursor using the literal U01 native charge, overlap, site order, all-AP seam and actual gaugeDensity. The result is for even n≥2 and beta≥0 on the original admissible regulator. It proves neither a normalized lower bound uniform in depth/volume nor positivity of the entire finite-cutoff physical field. No physical mass gap is assumed.

## 1. Exact adjoint and charge structure on the actual source

Use the actual matrices in ActualFiniteSU2OverlapU01.lean, with the same spin order 0,1,2,3, three-color real adjoint, real spinSeam and original slotOrder. Write Gamma=gradingSpin and J=spinJ, C=-J Gamma, lifted site/color diagonally. Direct multiplication of the literal spin matrices gives
\[
 C^T=-C,\quad C^*C=I,\quad \det C=1,\quad
 \gamma_\mu^T C=-C\gamma_\mu,\quad \Gamma^T C=C\Gamma,
\quad \gamma_\mu^*=\gamma_\mu,\quad \Gamma\gamma_\mu=-\gamma_\mu\Gamma.
\]
Also the real skew unitary J has determinant one and J²=-I. The actual conjugate-linear J structure satisfies
\[
 J\overline{\gamma_\mu}J^{-1}=\gamma_\mu,\qquad
 J\bar\Gamma J^{-1}=\Gamma,\qquad J\bar C J^{-1}=C.
\]
All identities are independently verified exactly in the accompanying diagnostic using the literal native entries, not a different continuum spin representation; the source-level Lean mass row draft retains those same entries but is not yet kernel-replayed. The identities lift without phase on the original color/site coordinates.

The actual shift has real matrix entries (real adjColor times original AP sign). It commutes with every site-constant spin matrix because its spin kernel is the identity. Consequently its adjoint is also its transpose, and its symmetric Wilson laplacian has transpose equal itself, while its antisymmetric Wilson difference has transpose its negative. Write the literal Wilson X=-1+sum(lap+gamma·diff). The exact charge and adjoint identities then imply
\[
 X^T C=C X,\qquad X^*=\Gamma X\Gamma,\qquad J\bar XJ^{-1}=X.
\]
For example, transposing the gamma/difference product contributes the minus from the real Wilson difference and the minus from gamma^T C, so their product leaves C gamma·diff, without reversing a gauge path incorrectly. The lap term is spin blind. This verifies the charge and adjoint conditions on the actual ordered original operator, including seam links.

On physical collar support the already established literal Wilson H=Gamma X has H² in [1/2,49], so its exact native convergent polarity series evaluates to the Hermitian involution P=H(H²)^-1/2. All coefficients of this series are real. Since
\[
 H^T C=C\Gamma H\Gamma,
\]
transpose of each ordered power yields P^T C=C Gamma P Gamma (a finite polynomial identity on each partial sum and then the genuine norm limit). The J conjugation symmetry is likewise preserved. Thus the actual D=(1+Gamma P)/2 has
\[
 D^T C=C D,\quad D^*=\Gamma D\Gamma,\quad J\bar D J^{-1}=D .
\]
Here V=Gamma P is unitary, so D is normal with circle spectrum centered at 1/2 of radius 1/2. D may have exact zeros. None of this divides by D.

For real m∈[0,1], the actual native D_m=m+(1-m)D preserves all three displayed identities, and A_m=C D_m is a complex skew matrix with
\[
 A_m^T=-A_m,\qquad J\bar A_m J^{-1}=A_m.
\]
Since J is real orthogonal, J^-1=J^T. The determinant of the full lifted J is one. The exact native orderedWord(N,0,A_m,empty) is the usual Pfaffian with its full permutation sum and factor 1/(2^r r!), in the actual slotOrder. The standard algebraic congruence follows directly by expanding the associated exterior 2-form at degree N/2: Pf(Q A Q^T)=det Q Pf(A). Apply it to Q=J and the conjugated skew matrix; because the original permutation sum has rational signed coefficients,
\[
 \operatorname{Pf}(A_m)=\operatorname{Pf}(J\bar A_mJ^T)
      =\overline{\operatorname{Pf}(A_m)}.
\]
This proves *actual reality* on the genuine physical source by the real spin/color symmetry. It is not an arbitrary choice of a complex square-root branch.

## 2. Actual native orientation at m=1

At m=1, D_1=1 exactly and A_1=C, independent of physical gauge links. Original slotOrder is lexicographic site, then spin, then color. On one twelve-dimensional site block the ordered spin-plus six slots have C=
[0,-I3; I3,0], and the next six spin-minus slots have C=[0,I3;-I3,0]. For an r×r matrix B, the ordered Pfaffian of [0,B;-B^T,0] is (-1)^{r(r-1)/2}det B: expand along the top r slots, or permute the r second coordinates to follow their first partners, with r(r-1)/2 interchanges. At r=3 these signs are -1, so the first block's Pfaffian is +1 and the second block's Pfaffian is -1. The site block Pfaffian is therefore -1 in the actual **spin-then-color order**. Do not replace the orientation with an independently chosen site-pair interleaving.

All sites are successive native blocks; block-diagonal exterior products multiply without additional sign because their degree is even. There are n⁴ sites. Since n is even (the native Geometry field), n⁴ is even, so the exact actual ordered Pf(C)=(-1)^{n⁴}=+1. This explains why the sign of the physical finite vacuum is fixed rather than selected per configuration. The accompanying exact 12×12 Pfaffian diagnostic confirms both half-blocks and complete site block independently.

For 0<m≤1, every eigenvalue of D_m has real part at least m>0, since D=(I+V)/2 with V unitary. Hence D_m and A_m are invertible. The actual ordered Pfaffian of a skew matrix satisfies Pf(A)²=det A by the same exterior algebra (equivalently reduce by invertible congruence to the elementary skew blocks). Thus the native physical Pf(A_m) never vanishes there. By §1 it is a real polynomial function of m on each fixed physical field (the original affine matrix entries and orderedWord formula). Since it equals +1 at m=1, continuity gives Pf(A_m)>0 for all 0<m≤1. At m=0 continuity yields Pf(A_0)≥0; it may be zero. No uniform lower bound on this pointwise value at zero, no local division and no assumption about absence of index sectors.

## 3. Actual flat AP field has nonzero massless vacuum

On the literal identity link configuration U=1, the real adjoint identity and original AP shift are not a periodic shift. The genuine finite scalar modes have momenta
\[
 p_\mu=(2k_\mu+1)\pi/n,\qquad k_\mu\in\{0,\ldots,n-1\}.
\]
At a wrapped coordinate the integer advance subtracts n, giving exp(-i p_mu n)=-1, exactly canceled by the genuine spinSeam=-1. Thus the literal actual forward shift is multiplication by exp(i p_mu) on each plane wave and its adjoint by the conjugate. The 4d products are an orthonormal complete basis after normalizing counting measure (the odd phase is a fixed unitary multiplication of the usual finite Fourier basis). The native ActualMassRow draft proves this seam identity for the minimum 16-momentum orbit; the same elementary proof for arbitrary odd integers (2k+1) gives the whole flat AP basis used here.

The actual Wilson X symbol on the mode is
\[
 X(p)=A(p)I+i\sum_\mu\gamma_\mu\sin(p_\mu),\qquad
 A(p)=-1+\sum_\mu(1-\cos p_\mu).
\]
The literal gamma Clifford relations give X*X=A²+sum sin² p. Since n is even, no (2k_mu+1) is a multiple of n; hence each sin p_mu≠0 on the actual AP mode. In particular the vector of sines is nonzero. The native polarity on the common physical support gives V=X/(A²+|sin p|²)^{1/2}. Its two spin eigenvalues have nonzero imaginary parts ±|sin p|/(A²+|sin p|²)^{1/2}, so neither is -1. Thus D=(I+V)/2 has no zero at this flat configuration. The native physical A_0 is invertible there. By the already proved continuity/positive finite mass orientation, the massless Pf(A_0)>0 at U=1.

The actual native cutoffBump(1)=exp(-1)>0, and cutoffBump is continuous on the compact group (it is the smooth zero extension of exp(-1/x) from x>0). The collar at identity is the integral of cutoffBump(v)^2, strictly positive because the nonempty identity neighborhood on which the factor remains positive has positive canonical Haar. The collar is continuous in u by bounded convergence on this compact group, and the positive physical gauge weight exp((beta/2)ReTr u) is continuous. Therefore there is an actual open physical link neighborhood of U=1 in which every native plaquette is in positive collar support. On this support the literal native polarity series converges uniformly by the common Wilson band, so the native D and its finite Pfaffian are continuous there. Shrink the neighborhood to have Pf(A_0)>0 throughout. The finite product Haar of that neighborhood is positive.

By the genuine finite coefficient integrability and gaugeDensity bound in NATIVE-FINITE-MASS-INTEGRAL, the actual native integrated denominator is finite; its integrand gaugeDensity·Pf(A_m) is nonnegative at every admitted configuration (zero off support), and strictly positive on the above neighborhood for m=0 or 0<m≤1. Hence the actual original finite regulator has
\[
        0 < \operatorname{denominator}(\beta,m) < \infty
        \quad\text{for every }m\in[0,1],\ n\text{ even},\ \beta\ge0.
\]
The proof uses the original cutoff collar, positive weight, all-index physical Pfaffian and same vacuum denominator as every physical native source. It establishes only finite positivity: the identity neighborhood could shrink severely with n and β, so this bound cannot be used as the corrected C18/Reflection uniform normalized vacuum inequality or as a lower determinant estimate of a Ward current. Those remain independent.
