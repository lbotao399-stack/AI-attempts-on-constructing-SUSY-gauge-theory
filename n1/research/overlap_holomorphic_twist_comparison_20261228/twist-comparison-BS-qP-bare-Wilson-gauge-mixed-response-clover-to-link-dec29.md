# Bare Wilson gauge mixed response paired with centered overlap spin source

This is a concrete companion to the independently checked complete mixed bare spin response. It evaluates the gauge-side response of the **held P clover-to-link line** in the same actual bare Wilson/clover/overlap momentum fixture, using the standard gauge-fixed bare background Hessian defined below. This is not the selected stationary gauge covariance or physical complete qP. Nonlinear P derivative connectors, current/F nonlinear rows, all proper/contact receiver restorations remain separate. Bare color/coupling conventions are explicit.

## 1. Literal lattice primitive and true moving gauge tangent

Use quaternion units \(e_a e_b=-\delta_{ab}+\epsilon_{abc}e_c\), hence \([e_a,e_b]=2\epsilon_{abc}e_c\). The Wilson action is \(\sum_{P}(1-\frac12\operatorname{Tr}U_P)\), with each positive plane once and oriented path \(+\mu,+\nu,-\mu,-\nu\); its flat quadratic Hessian \(K_W(k)=\hat k^2\mathbf1-\hat k\hat k^T\). In the exponential link chart the three distinct-color derivatives of any plaquette at flat come only from three **different path positions**: two at the same link generate a symmetric anticommutator and its trace with the third generator vanishes. For different edge positions \(j_1<j_2<j_3\) with traversal signs \(s_j\), actual link midpoints \(x_j\), and assignment permutation \(\sigma\) of the three labeled axes/momenta/colors \((a,-p,A),(b,k,B),(c,\ell,C)\), the stripped color \(\epsilon_{ABC}\) coefficient is
\[
 K'_W(p,k;\ell)_{ab,c}
 =\sum_{\mu<\nu}\sum_{j_1<j_2<j_3}\sum_{\sigma\,\mathrm{compatible}}
   \mathrm{sgn}(\sigma)\prod_{\alpha=1}^3
       s_{j_\alpha}e^{i k_{\sigma(\alpha)}x_{j_\alpha}}.
\]
The coefficient follows from \(-\operatorname{Tr}(e_A e_B e_C)/2=\epsilon_{ABC}\). There is no additional factorial or volume count. Momentum p=k+ℓ. Exponential midpoint phases and backward traversal signs are retained.

For the actual centered clover \(F_{\mu\nu}\) use the four cyclically rooted positively oriented quadrant plaquettes and imaginary quaternion part, divided by4. Linear letter
\[
 L_{\mu\nu,a}(k)=i[\delta_{a\nu}\sin k_\mu\cos(k_\nu/2)-\delta_{a\mu}\sin k_\nu\cos(k_\mu/2)].
\]
Second variation in directions \(A,B\) has stripped color \(\epsilon_{FAB}\), obtained by taking two different positions \(j<i\) of each actual quadrant, signs \(s_js_i\), assigning momenta k,ℓ and axes a,b in the two possible orders with opposite signs, and averaging the four literal paths. Call this \(L'_{\mu\nu,ab}(k,\ell)\). Same-position symmetric product has zero imaginary part. The cyclic start must be the **actual common vertex root** of each quadrant; choosing the lower-left corner of every quadrant is not equivalent at degree2.

For a bare background chart let \(d_B\) map site gauge parameter to the log gauge tangent. At flat \(d_0 H=-i\hat k H\) in the midpoint convention. The exact mixed link BCH gives
\(d'_B H=[H_x+H_{x+\mu},B_\mu]/2\).
Use the ordinary background Lorenz completed bare Hessian \(K_B=K_W(B)+d_B d_B^\ast\). This defines a regular finite nonzero-momentum bare test at flat; it is not a claim of equivalence to the selected stationary gauge slice. Then \(K_0(k)=\hat k^2\mathbf1\) on nonzero modes. The exact differentiated gauge-fix term, stripped color \(\epsilon_{ABC}\), is
\[
 K'_{gf,ab,c}=2i[\delta_{ac}\cos(k_a/2)\hat k_b+
                  \delta_{bc}\hat p_a\cos(p_b/2)].
\]
The adjoint at the second end carries the opposite color generator sign and the p rather than k average. This is the literal variation of \(d_Bd_B^\ast\), not an ad hoc continuum vertex.

## 2. Complete gauge-side line derivative

Let \(C_B=K_B^{-1}\) at a regular local nonzero-momentum germ and \(G_B=C_B L_B^\ast\) for the gauge potential response to a clover source, where \(L_B\) is the actual first clover derivative. Exact inverse differentiation yields \(G'_B=C_B L_B'{}^\ast-C_B K'_B C_B L_B^\ast\). At flat the two arms, same color \(\epsilon_{ABC}\), are
\[
 G'_{\mu\nu,a,c}(p,k;\ell)=C_0(p)\left[
       -L'_{\mu\nu,ac}(-p,\ell)
       -\sum_b(K'_W+K'_{gf})_{ab,c}G_{\mu\nu,b}(k)\right],
\qquad G_{\mu\nu,b}(k)=C_0(k)L_{\mu\nu,b}(-k).
\]
The clover transpose changes color sign because \(\epsilon_{BAC}=-\epsilon_{ABC}\); transpose momenta \(-p,\ell\) are fixed by actual root translation. This minus cannot be fitted later. A genuine background gauge gradient of momentum ℓ obeys
\[
-i\sum_c\hat\ell_c G'_{\mu\nu,a,c}
=-2\cos(\ell_a/2)G_{\mu\nu,a}(k)+2G_{\mu\nu,a}(p).
\]
Proof: \(G_B\) transforms with the pushed leaf link tangent and adjoint root curvature; at a flat pure-gauge background the Wilson Hessian transforms by the pushforward Jacobian (the first derivative vanishes there), \(d_Bd_B^\ast\) transforms the same way, and the clover derivative transforms by the actual root adjoint and inverse leaf tangent. The factor 2 is the genuine quaternion Lie bracket. In the scalar color-stripped vertex checker, first verify independently the Wilson-only gradient identity \(K'_W[\nabla H]=-2[\cos(\ell_a/2)K_W(k)_{ab}-K_W(p)_{ab}\cos(\ell_b/2)]\), then the complete one with K0. The clover second identity likewise has a moving input cosine. All three imply the displayed G Ward. The included directed checker verifies 24 flat clover rows, 24 actual clover second Ward rows, 16 Wilson cubic and 16 gauge-fixed moving Ward rows, and 24 combined gauge response rows at a nontrivial finite periodic momentum pair, bounds <10^-24.

## 3. Gauge companion source fixture with actual P color normalization

Use exactly the previous P color and odd ordering, same AP external q, same four spin assignments. The hard gauge momentum k is at the P curvature; the soft background momentum ℓ is the current-spectator spin background; gauge output p_g=k+ℓ; responding spin p=q+k+ℓ. Project G' against the same null plane \(n\wedge m\) and then the same actual current spectator row \(b_c=(\gamma_c)_{1,s_e}\). The spin response multiplying this gauge line is the actual one-variation \(R_a=-D_p^{-1}D'_a(p,q)I_q\), not a D'' substitute. Root derivative factors \(c_N,c_M\) remain true derivatives of the P input clover at k; responding \(s_N\) is at spin p. Here we hold the P derivative stencil linear: nonlinear P connector terms are not being computed or set to zero.

The gauge-side color is \(\epsilon_{ADC}T_A=[T_D,T_C]\) where \(T_D\) is the stripped spin adjoint generator with entries \(\epsilon_{iDj}\). The earlier exact color weights for ordered products \(T_D T_C,T_C T_D\) were 1/3 and 1/6 with the same sign tuple. The difference therefore gives **1/6**, and no additional color multiplicity. Since the preceding spin fixture uses the stripped generator T, not 2T, the quaternion background B in G' above is scaled by **1/2**. This is required to compare its background amplitude to the original spin fixture. The first gauge curvature line remains normalized by \(L\) as in that fixture. Common gauge coupling/current/LLC units remain stripped.

The directed eight-axis actual N4 result for this gauge-side response, keeping **both** terms in G', is
\[
\Re I_{4,\mathrm{axis}}^G\in[0.00036548796161814786933560593852354063,
0.00036548796161814786933560593970033197],
\]
imaginary magnitude ≤5.89e−31. Combining with the previously exact three spin arms for the SAME eight momenta yields
\[
\Re(I^G+I^R)_{4,\mathrm{axis}}\in[0.00011577652439705932599623253111150514,
0.00011577652439705932599623257207059430].
\]
No subtraction has been fitted to an expected Q2. The full finite floating gauge-only sums N4,6,8 are +.000022464076597000424, −.0002140404329612667, −.0002952287409662286. These are not directed full sums or extrapolated values.

## 4. Exact opposite homogeneous kernel and residual AP correction

Exact signed path moments give \(L'_{\mu\nu,ac}(0,0)=2(\delta_{a\mu}\delta_{c\nu}-\delta_{a\nu}\delta_{c\mu})\). The constant Wilson cubic row vanishes and its first moment, including the gauge-fix term, is
\[
(K'_W+K'_{gf})_{ab,c}/2
 =i[(2 k_c+\ell_c)\delta_{ab}+2\ell_a\delta_{bc}-2\ell_b\delta_{ac}]
 +O((|k|+|\ell|)^2).
\]
The exact checker evaluates all 96 clover and 64 cubic moment rows with rational arithmetic, including the true gauge-fix terms; no continuum Ward uniqueness is used to assume the tensor. With \(G_0=-i[(k\cdot n)m-(k\cdot m)n]/k^2\) and fixed current row b, the complete leading projected \(G'_B/2\) is
\[
{-(n(b\cdot m)-m(b\cdot n))
 -i[(2k+\ell)\cdot b\,G_0+2\ell(G_0\cdot b)-2b(\ell\cdot G_0)]
 \over |k+\ell|^2}.
\]
The leading responding spin \(R_a=+i(\gamma\cdot p)\gamma_a/p^2\). Use these in the original literal source polynomial, same null-direction Taylor jets and exact spin/odd-color factors, including the 1/6 color commutator. At zero exterior AP displacement the exact sphere polynomial has individual means \(0,0,-1/18,+1/18\) (same as the spin hard seq). More strongly the full symbolic remainder modulo sphere verifies
\[
H_G(k,0)=-{2\over3|k|^4}(2A-1)(8AB-1)=-H_{\rm seq}(k,0),
\quad A=(k_0^2+k_1^2)/|k|^2,\ B=1-A.
\]
This is a **pointwise** cancellation in the homogeneous leading algebra of the gauge+spin pair, not a fit or numerical comparison. Actual small-k remainder after zero-offset subtraction is \(O(|k|^{-3})\) in both arms with same argument as previous spin note: finite derivative jets up to total3, hard spin and gauge denominators regular on nonzero mesh, analytic path vertices and one higher momentum power. At shifted AP \(Q=hq_*\), the homogeneous pair \(H_G(k,Q)+H_{\rm seq}(k,Q)\) need not cancel. The exact limiting full bare combined sum has the ordinary convergent zero-offset Brillouin integral PLUS
\[
(2\pi)^{-4}\sum_{j\ne0}[H_G(j,q_*)+H_{\rm seq}(j,q_*)].
\]
The sum is an absolutely convergent difference since its zero-Q value is exactly zero; symmetric j pairing improves tail to O(R^-2) as in the preceding note. No new central-cell integral is needed. Exploratory combined correction cube radii2,4,8,12 give −.00009614233130433499, −.00010322118398914619, −.00010523418734180505, −.0001056331197135891. No certified limiting sign or value is claimed.

The source result is a genuine cancellation of the marginal homogeneous kernels of this complete spin/gauge **held line response pair**, alongside directed nonzero actual finite mixed lattice responses and a remaining AP shifted-grid finite correction. The original selected lattice uses its own stationary precision, occupied graph, actual projected current and all lower/profile/flag/read histories; these finite bare results do not replace those. Nonlinear P derivative/source and current/contact terms are still not computed in this pair. No full ordinary qP, physical Q2, scheme equality or score follows.
