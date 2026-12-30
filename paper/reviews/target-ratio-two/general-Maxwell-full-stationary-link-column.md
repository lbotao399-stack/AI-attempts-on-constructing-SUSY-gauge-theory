# General initial Maxwell: actual full stationary A0 including analytic gradient, on original noise/filter

This extends the pre-L fine curvature row 12:29:06, B1 actual pole-free general physical precision, and exact November primary §8.4.1 (8.15–8.19). The primary uses diagonal G_l; here K_l may be the actual arbitrary hard-two positive analytic full curvature metric, with K_l d_l=0. Use the literal original f_{1,l}=b_l diag(e_{i,L}), coarse covariance noise κ^-1 I, counting normalization L^-4, cochain identity e_{i,L} q_{l,i}=q_i' and b_l scalar. Assume actual initial K=d_1^* H d_1 uniformly analytic H positive on all two-forms, H(0)=I. B1/general prior note proves actual coarse physical precision K' with pole-free formula on principal patch, not a generic gauge transition.

1. Full completed covariance on punctured real domain. For each alias l write q_l=d0(k_l), Δ_l=q_l^* q_l, and G_l=(K_l+q_l q_l^*)^-1. This inverse has same transverse part as physical K_l^-1 and longitudinal ∆_l^-1 P_L. It is analytic where invertible, real positive. Adding this longitudinal covariance changes only coarse gradient under actual Q cochain. Define actual completed coarse covariance C=L^-4 Σ f_{1,l} G_l f_{1,l}^*+κ^-1 I. Its physical precision K' is the inverse compressed covariance on transverse space, extended by zero on gradient; equivalently at real p≠0,
 C K'=I−q' λ, λ=(q'^* C^-1 q')^-1 q'^* C^-1.
This C is only a proof completion, with original physical quotient unaffected. Put D=f_{1,0}/L, A=L² K_0, R=κ^-1I+L^-4 Σ_{l≠0} f_{1,l}G_l f_{1,l}^*, G=D^-1 R D^{-*}, U=(I+GA)^-1 D^-1. B1/general primary-adapted pole-free formula is K'=D^{-*} A U. All D,A,G,U have uniform smaller-strip bounds at first L, including possible complex zero of Δ_0. In particular q_0 q_0^*/Δ_0=P_L is only meromorphic auxiliary, not used as a final analytic kernel. Compute using K_0 G_0=G_0 K_0=I−P_L:
 C K' = D (I−P_L)U+R K'
 = I−D P_L U.
The last equality follows from D U+R K'=D(I+GA)U=I. Thus q' λ=D P_L U=(b_0/L) q_0^*/Δ_0 times q' on the left, i.e. λ=(b_0/L) q_0^* U/Δ_0 on real nonzero p.

2. Universal scalar gradient distribution. Independently of anisotropic K, use the ORIGINAL scalar lattice Laplacian Δ_l to define
 E_l=(b_l^*/Δ_l)/S,  S=Σ_j b_j b_j^*/Δ_j.
On real nonzero p this is positive denominator and Σ b_l E_l=1. It is the same original normalized filter scalar construction as primary (8.15) except the proof gradient weights use Δ^-1 instead of the average diagonal G_*; this changes no physical quadratic or noise, only fine gradient representative. It transforms as a scalar under canonical signed-coordinate action and alias shifts. Define full actual free stationary link column
 A_{0,l}=L^-4 G_l f_{1,l}^* K' + q_l E_l λ.
Then its exact stationary/response equations on punctured real domain are
 K_l A_{0,l}=L^-4 f_{1,l}^* K',   Σ_l f_{1,l} A_{0,l}=I−κ^-1K'.
First identity: G_l transverse projector and q_l^* f_{1,l}^* K'=b_l^* q'^* K'=0, so K_lG_l f* K'=f* K'. Second: use Σ fGf* K'=(C−noise)K' and f q=b q' plus Σ bE=1. This is the original §7.3 response, stronger than just fine curl. It also shows A maps coarse gradient to fine gradient and preserves the actual free stationarity before root correction.

3. Exact principal cancellation across the entire complex zero set. Set S_h=Σ_{l≠0} b_l b_l^*/Δ_l, v=b_0 b_0^*+Δ_0 S_h. Primary alias estimates (8.4–8.6) give |S_h|≤C_J L² and Δ_0=O(L^-2), so v uniformly bounded analytic and real v≥c_J; smaller fixed strip has invertible v. Then
 E_0=b_0^*/v,  E_l=b_l^* Δ_0/(Δ_l v) (l≠0),
 1−b_0 E_0=Δ_0 S_h/v.
The principal actual physical term is L^-1(I−P_L)U, and gradient correction is q_0 E_0 (b_0/L) q_0^* U/Δ_0 = L^-1 b_0 E_0 P_L U. Their sum is exact
 A_{0,0}=L^-1[I−(S_h/v) q_0 q_0^*]U.
No ∆ denominator. Since ||q_0 q_0^*||≤C L^-2 and S_h=O(L²), this has uniform analytic C_J L^-1 bound and at p=0, A_{0,0}(0)=L^-1 I (H(0)=I, D(0)=I, A(0)=0).
For l≠0 the exact gradient term becomes
 (b_0/L) q_l b_l^* q_0^* U/(Δ_l v).
Using |q_l|≤C(1+|l|)/L, |q0|≤C/L, |Δ_l|≥c(1+|l|)²/L², |b_l|≤C_J ω_J(l) gives ≤C_J L^-1 ω_J(l)/(1+|l|). Physical term L^-4 G_l f* K' has same bound up to stronger reciprocal, by actual Kcomp inverse and f*≤C_J L ω_J. Both nonprincipal terms retain the literal factor b_l^*, hence vanish to order J in EACH external coordinate with l_i≠0 exactly as primary. This supplies true simultaneous divisibility and fine difference bounds. All analytic adjoints are Laurent extensions, not pointwise conjugation.

4. Seam and all rows. The punctured-domain definition uses C, actual completed fine K, actual f filters, scalar E, and λ, all periodic under physical alias permutation. The principal analytic expression is just its removable continuation, not a special gauge choice that jumps at a seam. Exact reindex and microphases e^{ik_l·r} glue whole residue symbols across neighboring coarse patches. Thus true Fourier cell kernels satisfy uniform pre-L C_J L^-1−v row and C_J L^{3−v} column after v fine differences for v≤J−2, with actual extra polynomial path moments and reduced exponential rates, same calculation as primary (8.19). The factor in each fine difference ≤C(1+|l|)/L; product ω_J summable. Rooted correction Q_r=Q_1+d'_0ψ and A_tr=A_0+d_0φ from original actual tree geometry now follows algebraically unchanged (ψ from raw path map independent of K). Constant torons harmonic fiber included by the explicit A_00(0)=L^-1I and nonprincipal zero. This donor uses actual normalized noise stiffness κ; no hidden fitted κ change. For general later K_s one would need uniform H_s positivity/analytic widths; first altered K has that by actual ratio-two source.

Still missing: all-two-form dual T satisfying BOTH exact §7.3 identities, the relative complementary (8.28) bound and positive M,N completion. Physical fine curvature response from A0 is now exact and periodic, not merely a quotient-only pole cancellation. No full trajectory or score.