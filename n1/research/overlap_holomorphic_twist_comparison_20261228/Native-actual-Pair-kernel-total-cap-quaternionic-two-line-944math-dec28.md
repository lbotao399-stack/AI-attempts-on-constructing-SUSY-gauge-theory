# Actual native Pair kernel: positive site density, total two, sharp n^-8 cap

December 28, independent 944math. This is the precise algebraic interface to the fixed-profile Pair roster, not a new source norm, nor a replacement for the actual stationary rank and pointwise kernel cap.

Use original \`gap_twisted_pair_dec27.md\` (3), actual pure four plus zero kernel K of the very same stationary half-overlap matrix F; literal real-word antiunitary J with J²=-1 preserves K and acts only in the spin/color fiber at each site. Choose any orthonormal paired complex basis E=(u,Ju,v,Jv) of K, compatible with original positive pairing (the pair column phase drops out). No continuity of chosen bases in terminal gauge link perturbation required. Use unweighted raw finite ℓ² norm: sum_x ||u_x||²=1 and likewise v; site block is the actual 12-dimensional spin/color fiber.

For each site x define H_x=E* P_x E where P_x is the true orthogonal projection onto the site (not an arbitrary measured field). Thus H_x Hermitian positive, J-paired; sum_x H_x=I_4. Define
\[
 k(x,y)=\tau H_x\,\tau H_y-\tau(H_xH_y),\qquad \tau=\tfrac12\operatorname{Tr}_{\mathbb C}.
\]
The source product is exactly sum f(x)g(y) k(x,y), by finite distributivity of the original Pair formula (3), before its original reduced Pfaffian and source weight. The positivity needs no choice of smoothly varying diagonalizing quaternionic line: for each x let a_x=||u_x||²,d_x=||v_x||², b_x=(<u_x,v_x>,<u_x,Jv_x>) in C² with the original paired sign. Local J²=-1 antiunitarity gives <v_x,Jv_x>=0, ||Jv_x||=||v_x||, <Ju_x,Jv_x>=conj<u_x,v_x>, <Ju_x,v_x>=-conj<u_x,Jv_x>. Therefore H_x has two scalar diagonal blocks a_x I₂,d_x I₂ and off block [[b1,b2],[-conj b2,conj b1]]. For the degenerate d_x=0 case b_x=0; otherwise project onto the two orthogonal vectors v_x,Jv_x to get ||b_x||²≤a_x d_x (ordinary Bessel). The true block trace formula is
\[
 \tau(H_xH_y)=a_x a_y+d_x d_y+2\operatorname{Re}\langle b_x,b_y\rangle,
 \quad
 k(x,y)=a_xd_y+d_xa_y-2\operatorname{Re}\langle b_x,b_y\rangle.
\]
Cauchy and product Bessel imply pointwise
\[
 k(x,y)\ge (\sqrt{a_xd_y}-\sqrt{d_xa_y})^2\ge0.
\]
Also τ(H_xH_y)≥0 because H_x,H_y PSD (e.g. {\rm Tr}(H_x^{1/2}H_yH_x^{1/2})≥0), hence k(x,y)≤(a_x+d_x)(a_y+d_y). Finite sum using same E orthonormal gives Σ_x,y k=τ(I)^2−τ(I)=4−2=2, without an additional complex/quaternionic factor. If the actual same-F uniform kernel pointwise bound is ||w_x||≤C n^-2||w||raw for all w∈K, then both unit columns have a_x,d_x≤C² n^-4 and k(x,y)≤4 C⁴ n^-8. This is the exact desired sharp cap, not a weaker L2-to-L∞ Sobolev bound with mesh loss.

Basis-independence under all paired isometries follows from trace cyclicity, so same k throughout actual patch without choosing globally continuous E. Its uniform mass and cap permit the fixed finite smooth subball profile roster of 947local math note \`XuGap-native-Pair-fixed-roster-uniform-margin-no-continuum-zero-frame-947-dec28.md\`, independently peer accepted. No need normalize physical A/P volumes or alter (2) source weight. Neither actual rank4, actual kernel pointwise bound, complementary gap nor reduced Pfaffian lower is derived here; these are separate original analytic and stationary-source suppliers. No grade. Signed 944math.
