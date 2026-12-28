# Exact all-mode K^O0:K^S2 coordinate contribution from stationary A2

Same primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, actual first-step stationary flat Hessian and original E source. This is the contribution of the quadratic stationary action A2 to the second-background left-coordinate stationary Hessian, not the genuine stationary quartic or its cubic exchange.

In absolute logarithmic coordinates \(A_2(X)=X^T K_0 X/2\). At the Cartan affine background write \(B_x=b l_x e,\ b=t_s/4,\ l_x=-x_1\) on direction0, \(-x_2\) on direction3 and zero otherwise. For left tangent h, BCH through cubic degree gives the part linear in h
\[
 X=\epsilon B + h+\epsilon M h+\epsilon² N h+\text{terms quadratic in h}+\cdots,
\quad M h=[h,B]/2=-b l_x J_e h,\quad
 N h=[B,[B,h]]/12=b² l_x² J_e² h/3 .
\]
The term quadratic in h at first order epsilon is \([h,[h,B]]/12\); its product with epsilon B in A2 vanishes because \(K_0 B=0\) on the actual lifted affine test (constant curvature flat Euler equation using the original stationary row, which follows from the matched affine stationarity). Higher terms quadratic in h start too high to enter epsilon². There is therefore no additional A2 contribution at this order. The exact quadratic-action piece of the actual second-background left Hessian is
\[
 K^{S,A_2}_2=M^T K_0M+K_0N+N^T K_0 .
\]
In the perpendicular real two-color plane \(J_e²=-I\), so the scalar coefficient at actual link pair x,y is
\[
 b² K_{0,xy}[l_x l_y-(l_x²+l_y²)/3]\,I_\perp .
\]
Parallel color is zero. This uses the exact unit angular Lie bracket, not an independent spin or link generator normalization.

The original at-flat E-source Hessian is \(8/t_s²\) times the difference of the squared clover derivative L1,L2 rows. Construct their literal flat first coefficients a0,b0 scaled8 as before. Trace over the two perpendicular colors gives integer sparse coefficient at each ordered link pair
\[
 2\,\operatorname{sgn}(L)a_0 b_0(3l_xl_y-l_x²-l_y²).
\]
The common factor is \(8b²/(3\cdot64t_s²)=1/(3\cdot128)\). All pairs are at actual source stencil positions, so no periodic affine field is fabricated: the known translation-invariant flat Hessian is the only Fourier object in this piece.

The attached checker extends the prior accepted full-source lower directed finite sum. Exact integer map 178 entries, signed hypercubic covariance average 276 entries, 80 sign-collapsed Fourier products. Full periodic mesh counting and actual midpoint transverse alias K0, exact signed permutation group weight384 and source factor384 are retained separately. On first-Wilson-step structural L3,J6,κ1,n32 the directed result is
\[
 [0.0871569297372345,0.0871569297375130].
\]
This is a genuine nonzero coordinate contribution to \(K_0^O:K_2^S\); the contribution from BCH acting on the actual cubic stationary action and the actual centered quartic stationary output, including its cubic-exchange term, still remain. It is not a separately physical effect or a selected full coefficient. No grade claim.

## Independent audit
Independent 944_ward_math: narrow ACCEPT actual structural A2 coordinate contribution. BCH M,N and affine K0 B=0 exact, perpendicular lxly−(lx²+ly²)/3 and factor2 trace with 1/(3·128) correct. Independent n32 replay map178/276/80, 4844 orbits, exact interval. No full K0:K2 or h_E.
