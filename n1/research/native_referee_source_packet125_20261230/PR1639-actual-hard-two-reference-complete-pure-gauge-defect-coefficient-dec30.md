# Exact finite hard-two bare reference complete regular pure-gauge tile-defect coefficient

This evaluates the full K(t)+2Σκ formula (earlier fixed-fiber reduction) on the actual existing hard-two tree/solved/free geometry with unit Wilson quadratic reference and a genuine nonflat external coarse-link variation. It is a complete **pure gauge regular tiled-defect coefficient in this finite reference**, NOT the prepared interacting mixed Fλ coefficient, and not total coarse product correction (the full coarse holonomy is fixed). The mixed spinor seat/normalized hard owner remain unpaid.

Underlying geometry exactly as existing t11-receipt/check_hard2_target_marked_curvature.py: 16 residue sites ×4 orientations in each coarse cell, 15 remove-largest tree edges held identity, four second links solved by true V=U1U2 (each first link is its rooted tree edge already set identity), 45 free fine links. Periodic two cells in four directions, actual p∈{0,π}⁴. Unit Wilson action S(U)=Σ_plaquette (1−ReTr P/2) in e_a=−iσ_a exponential link coordinates. Free Hessian at identity is exactly H=D_R^T D_R, the existing actual constrained reference. Set external coarse link at root in direction0 to e^{t e_3}, all other coarse links identity. The actual linear stationary fine link A solves H A_free=−D_R^T D T b, held solved link variation T b as original physical external coordinate. This is solved by exact rational Fourier inverse on all 16 modes; normal equation verified in actual complete real-space plaquette roster. This external wave is not principal smooth; we therefore use generic unequal external tile fiirst jets t_i rather than assume equal t. For true ordered transported tiles of coarse face(0,1), the first imaginary-curvature jets are (463,463,209,209)/1344; sum1 exactly.

The actual centered linear covariance (unit H) on tiles is the previous C:
 C=(1/10752)[[4231,−1665,−1665,−901], [−1665,4231,−901,−1665], [−1665,−901,4231,−1665], [−901,−1665,−1665,4231]].
Row/col sums zero from fixed V physical curl constraint. To evaluate actual nonflat κ derivative, include both physical link-path/frame derivative and Hessian derivative, not detached arbitrary covariance.

For each actual full transport-conjugated tile word w_i with oriented exponential link occurrence y_l, the imaginary quadratic term is Σ_{r<s} y_r×y_s. At t A e3 plus ε x, its t ε coefficient is e3×z_i x where z_i is the actual signed sum of occurrences A_r x_s−A_s x_r over r<s. This includes the real conjugating path and inverse reads; linear row r_i itself is actual curl since transport cancels at first order. For Gaussian color1/2, R'_i^1=−z_i x^2 and R'_i^2=z_i x^1.

The true unit Wilson scalar cubic action on actual oriented plaquette word is
 S_3=Σ_{plaquette}Σ_{r<s<u} det(y_r,y_s,y_u).
Indeed scalar cubic of product of imaginary quaternions is −(y_r×y_s)·y_u, so action 1−scalar takes the positive sign; quadratic is ||Σ y_l||²/2. The actual Hessian derivative cross-color block J=(∂_t H)_{1,2} has bilinear contraction at root rows u,v:
 u^T J v = Σ_{plaquettes}Σ_{r<s<k} [A_r(u_s v_k−u_k v_s)+A_s(u_k v_r−u_r v_k)+A_k(u_r v_s−u_s v_r)]
using each actual orientation sign in A,u,v. Compute u_i=H^{-1} r_i^T by the same exact rational Fourier inverse; no separate Hessian model. Then
 κ_ij = −z_i u_j + z_j u_i − u_i^T J u_j
is the actual derivative of covariance G_ij^{12} (ε_{123}=+1) from R_i' C R_j^T+R_i C R_j'^T+R_i C' R_j^T with C'_{1,2}=−H^{-1}JH^{-1}. This includes true differentiated path frames and actual stationary Wilson quadratic response; Jacobian/Haar effects belong to higher correction weight but were already excluded at this pure-gauge regular defect order by flat color and degree, not assumed absent in full mark.

Exact rational κ upper triangle in word order:
 κ12=2215542211/15173222400, κ13=902328131/5057740800, κ14=349323299/3793305600,
 κ23=370252201/3793305600, κ24=184110223/1685913600, κ34=1489312597/15173222400.
Antisymmetry and differentiated fixed-holonomy Ward Σ_i κ_ij=Σ_i α_i C_ij, α_i=Σ_{r<i} t_r−Σ_{s>i} t_s, verified exactly from complete actual path words (this is generalized unequal t_i check).

The intrinsic quaternion cubic vector coefficient K(t) evaluates to −14495/21504≈−0.674060639881. The actual quadratic nonflat covariance derivative 2Σ_{i<j}κ_ij=1368391651/948326400≈1.442954294007. Their exact sum for the complete regular PURE GAUGE DEFECT D_q first ε² t coefficient in this unit bare Wilson reference is
 729162151/948326400 ≈ 0.768893654126
along color e3. The raw unweighted tile sum's corresponding normalized pure gauge correction is its negative by exact fixed-holonomy identity. The full coarse Q product has zero total correction (fixed fiber). Physical F scaling (4a_f²)^{-1}, actual β convention and common spinor reference coefficient must be applied according to the chosen physical read; no arbitrary absolute continuum renorm is claimed. Replacing this unit bare Wilson H by the actual prepared/altered scalar/metric and adding full mixed spinor graph/denominator factors requires actual same-law source, not done here.

Exact Python source uses rational SymPy DomainMatrix inverse in the complete existing hard-two Fourier basis, actual oriented global link occurrence lists and exact J bilinear. It verifies fixed tile curl-sum, genuine stationary normal equations, actual external flux t sum, and differentiated covariance Ward. This is a stronger benchmark than isolated cubic Wick coefficient: the competing covariance derivative is larger and reverses its sign in this explicit finite reference. It is still not the complete interacting one-loop Fλ coefficient.
