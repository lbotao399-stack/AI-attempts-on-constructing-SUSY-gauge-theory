# Projector-free same-source finite-band certificate for the heavy signed cap residual

Use the actual heavy reflected AP left/right endpoint maps \(Y\), with all coherent E/B marks/contacts and the original signed positive normalization \(Z=Z_{36}\). This supplements WARD_HEAVY_NATIVE_SIGNED_CAP_SUBTRACTION.md: the signed correction of interest is \(K_{\rm bad}-K_\beta=-K_{\rm cap}\). No changed sea, radius-dependent vacuum, operator ordering, or omission of the bad term is made. The local link group is SU(2) and \(d\) below is its representation dimension.

The positive localized Green glue has multipliers \(G_\nu(d)=\nu^2/(\nu^2+d^2)\) and the explicit one-link kernel given in the cap subtraction packet. A single fixed choice \(\nu^2=18150=6\cdot55^2\) suffices for every gap-chart defect cutoff \(\delta\le1/28\). Indeed \(\rho=\arcsin(\delta/2)<1/55\), and the previous proof bounds the cap coefficient by each of (i) \(2(1+36^{-4})\rho^3/(3\pi)\) and (ii) \(4(1+36^{-4})\rho/(\pi d^2)\). Both increase with \(\rho\) before taking the minimum. Therefore
\[
 |K_{\rm cap}|\preceq (2.68\,10^{-6})G_\nu .
\]
On \(P_8\) one instead has \(|K_{\rm cap}|P_8\preceq 0.0009 K_\beta P_8\) by the finite-stiffness defect packet. Low coefficients are nonnegative. \(G_\nu\) and \(K_\beta\) commute with both endpoint gauge actions and the local irrep projection. The following bounds avoid implementing any \(P_d\) as an insertion in the actual reflected trace.

## One new glue plus the original native kinetic Gram

Put
\[
 F_Y=Y^\dagger G_\nu Y/Z,\quad A_Y=Y^\dagger K_\beta Y/Z,\quad
 F_{{\rm hi},Y}=Y^\dagger G_\nu(1-P_8)Y/Z .
\]
The actual \(N=36\) ratios \(r_d=\lambda_d(\beta)/G_\nu(d)\), \(\lambda_d=2e^{-\beta}I_d(\beta)/\beta\), are strictly decreasing in \(d\). The finite exact checker establishes the comparisons \(r_{d+1}<r_d\), \(1\le d\le8\), using the positive Bessel series over \(14.33<4\log36<14.34\). At \(d\ge9\), termwise division of the Bessel series gives \(I_{d+1}/I_d\le(14.34/2)/(d+1)\). The geometry factor in \(r_{d+1}/r_d\) is \((\nu^2+(d+1)^2)/(\nu^2+d^2)\le (d+1)^2/d^2\), valid by cross-multiplication for every \(\nu\). Thus \(r_{d+1}/r_d\le 7.17(d+1)/d^2<1\) at \(d\ge9\), already at 9 by monotonicity of this rational expression. Rational outward independent values suffice:
\[
 0.0142473<r_1<0.0144=:u,\qquad
 0.0008746<r_9<0.000886=:v .
\]
In fixed dimensions \(r_d\le u\), and in high dimensions \(r_d\le v\). In the joint original spectral measure this gives the exact operator bounds
\[
 0\preceq F_{{\rm hi},Y}\preceq F_Y,\qquad
 F_{{\rm hi},Y}\preceq\frac{u F_Y-A_Y}{u-v}.
\]
If using exact \(u=r_1,v=r_9\), the directional bound \(\min(F_Y,(r_1 F_Y-A_Y)/(r_1-r_9))\) is sharp for the spin-distribution relaxation with given scalarized \(F_Y,A_Y\): in the unsaturated case use dimensions 1 and 9; when the ratio lies below \(r_9\), use two high dimensions bracketing it (or take a closed zero endpoint at spectral infinity). Both forms remain valid for singular and matrix-valued source spans; no division by a perhaps small directional Gram is required. With \(A_-\preceq A_Y\), \(F_Y\preceq F_+\), the robust upper bound is \((uF_+-A_-)/(u-v)\). \(A_Y\) must be the same reflected endpoint with the original one-link kinetic factor, not a merely similar AP clock or a finite-field bilinear.

## An optional second glue improves the high-band enclosure

Choose \(\mu=9\), \(H=\nu^2(G_\nu-G_\mu)/(\nu^2-\mu^2)\). This is a positive but unprojected glue with normalized multiplier \(H(d)/G_\nu(d)=d^2/(81+d^2)\). Hence, for the same endpoint and \(B_Y=Y^\dagger H Y/Z\),
\[
 F_{{\rm hi},Y}\preceq (41/20)(B_Y-F_Y/82).
\]
The constant is \((1/2-1/82)^{-1}\); the complement begins at \(d=1\) and the high band at 9. The scalar sharpness statement is again two-point interpolation, now from dimensions 1 and 9 for the unsaturated case, and two high dimensions or the closed limit \(d\to\infty\) for the saturated case. Using two physically positive kernels \(G_\nu,G_\mu\) and their exact linear combination suffices. For outward calculation, \( (41/20)\big[(\nu^2/(\nu^2-\mu^2)-1/82) F_+ -(\nu^2/(\nu^2-\mu^2))F_{\mu,-}\big]\) is safe. One may use the stronger admissible matrix bound on whichever actual source directions are needed; do not assume a Loewner lattice minimum exists.

For each of the two actual oriented cuts choose a verified matrix \(M_Y\succeq F_{{\rm hi},Y}\) from any bound above. Then
\[
 Y^\dagger |K_{\rm cap}|Y/Z
 \preceq 0.0009 A_Y + (2.68\,10^{-6}) M_Y .
\]
Apply positive polar-contraction duality to these endpoint Gram bounds to enclose the original signed cross-cap correction; the proof does not compare norms drawn from distinct currents or vacuum normalizations. This gives a concrete data screen: first read the original same-one-cut endpoint Gram and one localized positive Green Gram, compare to the **actual** signed determinant margin, and only undertake a second glue or finite irrep pins if needed. A small coefficient in these bounds without measured source-normalized \(F_Y\) is not evidence for a small normalized Ward error.

The companion script executes 9,503 exact positive-series, finite monotonicity and synthetic projected-law comparisons. There is no unrestricted ambient sign, no physical endpoint-Gram measurement, and no score change.
