# Exact stationary lattice Maxwell-compatible polynomial tests

This proves the finite polynomial-jet part of the gauge auxiliary residual argument using the actual retained quadratic gauge kernel, not an on-shell continuum plane wave substituted into an arbitrary lattice Hessian. Primary Gauge rows dfb7646472768599e21d88fb0d9a6865e7f97a21 Theorem1 and (5),(6), actual Stationary history 2aed01970a66f66d323d33ed362d1e66aabe5280, November Theorem8.1, actual quadratic kernel K_s=d_1^*H_s d_1 with H_s(0)=I, and Columns fixed full homogeneous polynomial tests. Use analytic kernel identities on the cover, not a nonzero physical periodic harmonic mode.

## 1. Polynomial Maxwell right inverse, with a fixed conserved-source condition

In R^d (d=4) let K_2 A=−Δ A+grad(div A) be the continuum Maxwell precision. We require only a polynomial right inverse for a homogeneous vector j of degree n with div j=0. First construct a scalar Laplacian right inverse on homogeneous f of degree n:
\[
  \mathcal L f=\sum_{k=0}^{\lfloor n/2\rfloor}
         c_k |x|^{2(k+1)}\Delta^k f,\qquad
  a_k=2(k+1)(2n-2k+d),\quad
  c_0=a_0^{-1},\quad c_k=-c_{k-1}/a_k.
\]
Since
\[
 \Delta(|x|^{2(k+1)}\Delta^k f)
     =a_k |x|^{2k}\Delta^k f+|x|^{2(k+1)}\Delta^{k+1}f ,
\]
telescoping gives Δ Lf=f. All a_k>0. Put A^0=−Lj componentwise, so ΔA^0=−j and h=div A^0 is harmonic, homogeneous degree r=n+1. For a harmonic h define
\[
    H_\mu=x_\mu h - \frac{|x|^2\partial_\mu h}{d+2r-2}.
\]
Differentiation gives ΔH_μ=0, while
\[
   div H=(d+r-2r/(d+2r-2))h.
\]
The latter coefficient is strictly positive in d=4. Subtract H divided by this coefficient from A^0. The resulting fixed linear polynomial map \(J_M j\) has degree n+2, divergence zero and \(K_2 J_M j=j\). This supplies all finite-degree homogeneous conserved polynomial sources, including the actual residuals below; no division by a momentum eigenvalue, boundary condition or inverse IR covariance.

## 2. Exact finite polynomial lattice kernel and downward correction

On polynomials of total degree≤D, define each actual lattice difference by its finite Taylor action e^{∂_μ}−1 and define any actual analytic symbol K_s by its finite differential expansion at p=0 with the real-space sign convention. Its analytic Taylor terms of order r reduce polynomial degree by r. The original K_s has vanishing constant/linear terms, principal K_2 (actual H_s(0)=I), and the exact lattice Ward identity d_0^* K_s=0. These are identities of the actual analytic symbols, so they are exact on the finite polynomial module. No real-mesh p=0 inverse is invoked.

Given any polynomial continuum Maxwell solution A^0 with K_2 A^0=0, form R=K_s A^0. The highest nonzero homogeneous residual part j_n has div j_n=0: take the highest-degree term of d_0^* R=0, whose principal action is minus the continuum divergence. Add −J_M j_n to the potential. Its K_2 image cancels precisely the residual term, and the higher-order parts of K_s applied to this correction have lower degree. Because R initially arises from higher differential order than K_2, the added potential has strictly lower degree than the original highest homogeneous degree; the subsequent downward loop never increases it. Repeat through the finite degrees until the residual is zero (K annihilates constants/affines at their tested orders). This constructs a linear map from continuum Maxwell polynomial solutions to exact lattice K_s-null polynomial potentials, preserving their highest homogeneous component. All matrices are finite fixed-order, with coefficients polynomial in the actual fixed analytic Taylor bounds of K_s, and hence bounded by the original fixed pre-ratio constants/subpower.

For a closed and co-closed free homogeneous curvature F of degree r choose its continuum radial potential A^0_μ=x^ρ F_{ρμ}/(r+2), so dA^0=F and K_2 A^0=0. The actual lattice curvature of the corrected potential, d_1 A^corr, is a polynomial with the same highest continuum curvature component and lower-degree corrections. Thus all physical free Maxwell curvature jets have compatible representatives. Conversely the highest nonzero curvature component of an actual polynomial lattice K-null potential obeys the continuum closed/co-closed equations by its exact Bianchi and principal K identity; pure gradient ambiguity can be fixed by the original root convention. The described triangular map is injective on the highest curvature coefficients, and any lower mismatches are treated by the same finite downward induction. The result is a compatible full finite external test span with each leading free Maxwell polynomial and actual lower field/profile shifts; use its triangular change on the complete high read rather than simply replace a top test.

## 3. Exact propagation of residual zero on the actual stationary maps

Let B be one such K_s-null polynomial coarse potential. The actual gauge stationary linear identity is (Gauge rows (6) or equivalently primary fitted linear equations)
\[
          K_s B=\kappa(B-Q_s\mathsf A_s B),\qquad
          K_{s+1}\mathsf A_s B+\kappa Q_s^*(Q_s\mathsf A_s B-B)=0 .
\]
The fine/coarse counting-space normalization is the original one in these identities; its L powers are part of Q^* and the analytic symbols, not omitted. They hold after taking the actual analytic principal/alias polynomial test map, as exact identities of the stationary operators. Consequently B−Q_s A=0 and K_{s+1}A=0 for A=\mathsf A_s B. Induct through every finer block of the proof window. The actual conditional Gaussian mean residual at each auxiliary bond is identically zero on these K-null polynomial backgrounds, even though a naive continuum harmonic polynomial substituted into the lattice kernel need not be null. The leading curvature tests at the raw fine root are those of the actual principal polynomial transmission; lower changes are exactly the existing finite common field/profile triangular read. Treat this as a choice of external test representatives in the same free physical quotient, not a change of physical gauge state or a claim that arbitrary off-shell test coefficients vanish.

This proves the compatible *gauge* jet part of the auxiliary residual soft-line reduction. For the actual marked coefficient one still needs the full original output Gram/physical test equivalence for this finite triangular change, the quantitative soft conditional covariance line bound and exact grade-one gauge composition, and the spin/source auxiliary contact/relative matching. No actual E numerical coefficient or grade.
