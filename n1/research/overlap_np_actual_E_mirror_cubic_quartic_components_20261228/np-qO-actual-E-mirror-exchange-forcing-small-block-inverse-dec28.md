# Actual centered stationary quartic exchange forcing and exact small-block inverse

Primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, (9.5)-(9.6), (9.18)-(9.22), actual centered Q2 from independently accepted cubic note. Same original E-mirror affine background and true flat source row. This specifies the entire remaining stationary exchange in K0^O:K2^S for the opposite Cartan colors by an explicit forcing and a 4-by-4 physical Fourier solve; not yet a numerical evaluation.

## 1. Complete mixed forcing in actual joint centered variables
Use actual relative centered coarse frame Φ=exp C introduced in (9.2); joint variable x=(A,C) and fixed outer B. Original first log of Z is \(Z_1=Q_1A-dC\). Its quadratic coefficient is
\[
 Z_2=Q_2(A)+C_y\times Q_1A-(C_y+Q_1A)\times C_z ,
\]
using unit quaternion Lie bracket. The complete classical cubic joint polynomial is \(P_{3,W}(A)-\kappa\langle B-Z_1,Z_2\rangle\); the additional residual logarithm B×Z1 dots its difference to zero. This formula is valid for arbitrary actual C in the centered chart, not only the linear stationary representative.

Use unit mirror affine B=e external, matched fine affine A_B, and source h in one perpendicular color v with actual flat stationary U=A0 h (C=0). Let w=e×v. Let a fine test W and coarse-frame test C be in color w. Write M(B,U) for the exact mixed Q2 scalar output in w, as independently reviewed in the centered cubic formula; same linear mixed operator M(B,W) is in −v for input color w. Define \(r_h=h-Q_1U\). The affine residual is zero. The coefficient of εη in the fine/auxiliary derivative of P3 on these actual external fields is the exact real functional
\[
 f_{B,h}(W,C)=\mathcal C_W(B,U,W)
 +\kappa\langle Q_1W-dC,M(B,U)\rangle
 +\kappa\langle r_h,M(B,W)\rangle
 -\kappa\sum_{b=(y,z)} r_h(b) B_b(C_y+C_z).
\]
The Wilson form \(\mathcal C_W\) is the exact earlier plaquette integer mixed M_rs formula. The first noise term is variation of r acting on Q2(B,U). The second is perturbing Q2(B,W), whose color is −v. The final term is the genuine joint centered-frame derivative of Z2; \( (C_y+C_z)\times Q_1A_B=(C_y+C_z)B_b v\) at exact matching. This last row is not optional and would be absent in a naive derivative keeping C=0 in the internal forcing. These four terms are the full alternating external two-input forcing of the true primary 9.22 exchange at first Wilson startup.

The forcing has actual gauge horizontality. In the full nonlinear fine gauge identity for the joint action, the degree-two coefficient at v_B uses stationarity of P2; therefore \(f_B R_{\rm tot}=0\) exactly, and its mixed polarized coefficient satisfies the same. For a single Cartan outer h, f(h,h) and f(B,B) vanish by the independent same-color stabilizer/inversion argument; for opposite B,h the above forcing is generally nonzero. In the genuine quartic exchange the mixed epsilon²eta² action coefficient is \(-\frac12 f_{B,h}^T Q_0^{-1} f_{B,h}\). The source Hessian twice eta removes the half; both transverse colors have the same signed energy by color symmetry. Thus the physical E difference of the two negative quadratic energies uses the actual source scale1/128 and color multiplicity2; no sign inference from each energy alone.

## 2. Anchored cover Fourier forcing using actual centered kernels
At each nonzero coarse p, write the physical fine aliases k_l, the midpoint response amplitudes U_l, and the actual centered predictor filters \(f_{l,i}\) of Q1. Normalize the functional coefficients F_l,F_C by \(f(W,C)=\bar F_C C+\sum_l \bar F_l W_l\) per coarse Fourier fiber; fine counting resides in the Hessian factor L⁴, not an extra hidden L⁴ in this definition. In a compatible complex Fourier polarization the analytic adjoints agree with this real Hermitian form.

The actual M(B,·) output in coarse basepoint Fourier coordinates has a root matrix M0_l and two affine-coordinate matrices Mj_l (j=1,2) from the preceding accepted mixed predictor formula. For the actual anchored source h, periodize its complete forcing as a true cover moment row: then the Fourier value of M(B,U) is the sum \(M_U=\sum_l M0_l U_l+\sum_{j=1,2} i∂_{p_j}\sum_l Mj_l U_l\). These first derivatives use exactly the removable analytic derivatives already implemented in the corrected cubic code. The other term \(\langle r_h,M(B,W)\rangle\) has adjoint forcing on each fine alias \(M0_l^* r_h+\sum_j Mj_l^*(i∂_{p_j}r_h)\). Here r_h must be in the same coarse **basepoint** convention as M (actual midpoint residual times e^{ip_i/2}); the affine derivative is applied only after that conversion.

The Wilson mixed term has the explicit fine forcing on output positive link s, from the actual ordered plaquette matrix M_rs(x) whose entries are affine polynomials in x1,x2. Its Fourier expression is the finite sum over r of the phase \(e^{ik_l\cdot(\delta_r-\delta_s)}\) times the constant coefficient times U_{l,r}, plus each linear coefficient times \((i L∂_{p_j}-\delta_{r,j})U_{l,r}\). Multiply by L⁴ for physical fine alias counting; use actual orientation signs and the original fine unit affine slopes. This is the same verified first affine moment identity as in the cubic cross, now with the arbitrary fine test left open.

The first noise transpose gives fine alias \(\kappa f_{l,i} e^{-ip_i/2} M_{U,i}\) and coarse frame \(-\kappa\sum_i(e^{-ip_i}-1)M_{U,i}\). The second gives the rectangular adjoint rows above multiplied by κ. The last coarse frame term gives \(+\kappa\sum_{i=0,3}(1+e^{-ip_i}) i∂_{p_{j(i)}} r_{h,i}\), \(j(0)=1,j(3)=2\), because the unit coarse affine B_i=-y_{j(i)}. The sum of these fine and frame terms is the true gauge-horizontal mixed forcing; an implementation can check the actual linear gauge identity in every alias
\[
 i\,\hat q_l\cdot F_l-b_l F_C=0
\]
with midpoint q_l gradient and actual Qbox b_l from (9.5). This is an exact audit of normalization and signs: it follows by inserting \(R_{\rm tot}u=(-d_0u,-Qbox\,u)\) and taking conjugates of the functional coefficient. The periodization of the **complete forcing row** preserves this affine cover identity because the flat Rtot is translation-invariant and all moment rows are summable. It is different from arbitrarily deleting first-order longitudinal predictors. On a finite surrogate use the complete source-anchored forcing periodization consistently; its two-forcing quadratic form is a structural exchange fixture, not automatically the same symmetric midpoint periodization of every other affine-second term unless one explicitly reconciles the wrapped source pair convention.

## 3. Actual quotient inverse in a small Fourier block
At punctured p, use the actual fine gauge freedom to set all fine aliases a_l perpendicular to their fine gradient vector q_l=i hat q_l; retain centered coarse frame χ. This is a true gauge representative preserving energy and horizontality. Let \(P_l=I-\hat q_l\hat q_l^T/D_l\), \(D_l=|\hat q_l|²\), and define diagonal line-filter matrix f_l. At first Wilson top, \(K_l=D_l P_l\). In this representative the true joint Hessian (9.18) is
\[
 L⁴\sum_l a_l^*D_l a_l+\kappa\|\sum_l f_l a_l-q\chi\|²,\qquad q=i\hat p .
\]
Solve the response to the complete F_l,F_C. Set
\[
 a_l^{free}=D_l^{-1}P_l F_l/L⁴,\quad q_g=\sum_l f_l a_l^{free},\quad
 S=L^{-4}\sum_l f_lD_l^{-1}P_l f_l^*,\quad \mathcal M=I+\kappa S .
\]
For w=Σ f_l a_l−qχ, the stationarity equations reduce to
\[
 \mathcal M w+qχ=q_g,\qquad -\kappa q^*w=F_C.
\]
Thus solve the positive 4-by-4 matrix \(\mathcal M\), obtain
\[
 χ=\frac{q^*\mathcal M^{-1}q_g+F_C/\kappa}{q^*\mathcal M^{-1}q},\quad
 w=\mathcal M^{-1}(q_g-qχ),\quad
 a_l=a_l^{free}-\kappa L^{-4}D_l^{-1}P_l f_l^* w.
\]
There is no dense 244-variable inverse; all counting weights from (9.18) are exact. The resulting scalar \(f^Tx=\sum \bar F_l a_l+\bar F_C χ\) equals the actual gauge-completed inverse quadratic form because f vanishes on gauge tangents; proof is the primary (9.22) quotient inverse argument. At p=0 set χ=0 by the residual harmonic root gauge, F_C=0 follows from gauge horizontality, principal f=L I and D=0, high aliases have f=0. Then \(a_0=F_0/(\kappa L²)\), high aliases \(a_l=D_l^{-1}P_l F_l/L⁴\). No fictitious inverse of q or harmonic Maxwell symbol is introduced.

For an actual inherited non-Wilson fine metric use the corresponding transverse inverse from the full actual quadratic history instead of D_l^-1; the small coarse 4-by-4 Schur structure is unchanged. Complete cubic forcing for that history includes its actual inherited classical cubic row and covariantized base, not just current Wilson P3. Direct quartic noise, all fourth-order moment conventions and the actual paired physical operator source remain separate. No numerical exchange coefficient or physical h_E claimed in this note.

## Independent audit and additional structural check
Independent 944_ward_math narrow ACCEPT complete mixed forcing and inverse: actual centered C_y/C_z cross term and color signs, gauge-horizontal i qhat·F_l−bF_C, complete cover periodization, M_U derivative vs M_adj derivative on residual and physical fine counting. Positive 4×4 Schur and exact χ sign/harmonic. Anchored forcing vs symmetric second-moment wrap must reconcile separately.
