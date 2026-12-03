# Heavy AP asymptotics of the favorable perpendicular fixed-exterior family

Take \(3\mid N\), \(t=N/3\), \(m=-1/2\), \(\beta=4\log N\), and the same original pinned spatial stencil and AP closure as the [independently certified favorable N36 fiber](WARD_N36_PERPENDICULAR_FAVORABLE_CONDITIONAL_CERTIFICATE.md): source \((0,0,1)\), early centered sink \((t-1,0,1)\), central sink \((t,0,2)\), with coordinates (time, spatial origin, direction), all frozen exterior links flat. No plaquette contains two active links, so its actual pure Wilson law factors into three \(6\beta\)-tilted Haar laws. The full undivided fermionic coefficient is still coupled.

Put \(C=(3/(4\pi))^{3/2}\) and
\[
 \mathcal A_N=C^3\,2^{-3t}t^{-11/2}N^{-3}(2\beta)^{-2}.
\]
Then along this fixed-exterior family
\[
 \lim_{3\mid N,\ N\to\infty}P_{\rm raw}/\mathcal A_N^2=-163840/3,\qquad
 \lim_{3\mid N,\ N\to\infty}\widehat\delta_{\rm raw}/\mathcal A_N^2=163840/9,\quad Z_{\rm raw}\to1 .
\]
Thus both desired conditional signs hold for all sufficiently large admitted periods on this particular exterior. Constants do not give an explicit starting period. This does not connect N36 to the entire intermediate finite range, control the mass trajectory, or determine any fully Haar-integrated sign in the original gauge theory.

## Original AP saddle and the extra power that is uniform in the link fiber

For spatial momentum \(p\), set \(u_i=1-\cos p_i,\ U=\sum_i u_i\), \(a=1/2+U,\ S=\sum_i(2u_i-u_i^2)\). Define \(\Delta=\sqrt{((a-1)^2+S)((a+1)^2+S)}\) and \(0<\rho<1\) by \(\rho+\rho^{-1}=(a^2+1+S)/a\). The exact identity
\[
 a^2+1+S-(5/2)a=U/2+2\sum_{i<j}u_i u_j
\]
shows that \(\rho\le1/2\) with equality only at the zero momentum. Near zero, \(\log \rho=-\log2-|p|^2/3+O(|p|^4)\), \(\Delta(0)=3/4\). The original AP time sum has \(T_\ell=(\rho^{|\ell|}-\rho^{N-|\ell|})/[(1+\rho^N)\Delta]\) for the short signed coordinate (extend antiperiodically); the second image is exponentially small relative to the first at any fixed offset \(k\) from lengths \(t\). The scalar, temporal spin and spatial spin numerators are obtained from \(aT_\ell-(T_{\ell-1}+T_{\ell+1})/2\), \((T_{\ell-1}-T_{\ell+1})/2\), and \(\sin p_i\,T_\ell\), respectively, with cosine for scalar/temporal and \(\sin(p\cdot z)\) for the spatial components.

Write \(K_\sigma=\sigma\gamma_0-I\) for sign \(\sigma\) of the time direction, and \(\lambda_t=C\,2^{-t}t^{-3/2}\). For each fixed \(k,z\) the leading limit of \(G(\sigma(t+k),z)/\lambda_t\) is \(2^{-k}K_\sigma\), and the first *spatial difference* limit is
\[
 \frac{t}{\lambda_t}\bigl[G(\sigma(t+k),z)-G(\sigma(t+k),0)\bigr]
 \longrightarrow 2^{-k}\bigl[-(3/4)|z|^2K_\sigma+2\sum_i z_i\gamma_i\bigr].
\]
These follow from the Gaussian saddle after \(p=w/\sqrt t\), with variance \(3/2\) per coordinate and mesh \(2\pi\sqrt t/N\to0\). Outside a small fixed momentum ball the unique maximum gives \(e^{-ct}\) suppression. On the rescaled grid, the bounds \(|1-\cos(p\cdot z)|\lesssim |p|^2\), \(|\sin p_i\sin(p\cdot z)|\lesssim |p|^2\) give a fixed Gaussian-polynomial dominator for the second expression as well as its limit. This proves the spatial-difference result without assuming an order-\(1/t\) estimate for the spatially constant part of the first formula. All displacements in these stencils belong to one fixed finite list; the bounds \(\|G\|=O(\lambda_t)\) and \(\|G(z)-G(0)\|=O(\lambda_t/t)\) are uniform there. The AP seam factor is included in these limits.

There is **no unscaled \(\lambda_t^3\) remainder at higher orders in \(1/\beta\)**. The complete source of time zero has zero spatial sum separately in each \(\Gamma_{12},\Gamma_{13}\) profile and is parallel to the quaternion axis in color. The \(q_0\) hopping update has color on the transverse plane at both ends. In the physical bare Wick expansion (cross-propagator grading), scalar free color covariance then makes every local contraction between the source pin and a time-zero hopping update exactly zero. Thus in *every remaining matching*, for every link value and independently of any inverse at singular links, the source pin crosses on a spatially differenced long propagator. It carries the extra \(1/t\). A one-bridge coefficient is exactly zero after source angle average: the remaining local source vacuum depends only on radius, while the crossing pin color is a single axial vector and every sink link is fixed during that average. All \(\ge5\) crossing terms are \(O(\lambda_t^5/t)\) uniformly over the compact link fiber, since their number and pin supports are fixed and the local free propagators are uniformly bounded (\(D_{\rm free}^\dagger D_{\rm free}\succeq1/4\)). After the volume factor this is exponentially smaller than \(\mathcal A_N\). These are undivided cofactor polynomial statements, not estimates formed by dividing through a possibly small local Pfaffian.

## Sink expansion relative to that uniform bound

For cubic grade the sole source dress \(\xi_\sigma\) is integrated exactly, giving the usual one-dress epsilon tensor times \(E_{6\beta}[t_0 r_0^2 L_0]\sim3/(6\beta)=1/(2\beta)\). To see its uniform reduction, write \(u=G_{Bs}\mathrm{pin}\) and \(M_1=(G_{rs}-G_{rB}X_B G_{Bs})\mathrm{pin}\) on a nonsingular local block; \(X_A G_{As}\mathrm{pin}=0\). Each carries the same extra spatial difference. The remaining expression \(v X_A G_{AB}X_B u-\tfrac12\mathrm{tr}(X_B G_{BA}X_A G_{AB})M_1\), with \(v=G_{rA}-G_{rB}X_B G_{BA}\), is linear in the source dress; the exact Wick expansion extends through singular values. \(L_0=1+4d(1+d)r_0^2\) has uniformly bounded \(d\) by the free gap.

At a given raw electric or magnetic sink, its pin depends linearly on only one active sink quaternion vector; there are no mixed electric plaquettes on this geometry. Expand on a fixed small positive cap of both sinks, writing \(q_i=(\sqrt{1-|v_i|^2},v_i)\). All derivatives of the normalized cubic kernel after removing \(\lambda_t^3/t\) and the exact source scalar are bounded uniformly: this follows directly from the finite bare Wick polynomial and the differenced long bound, or near identity from the uniformly convergent local inverse. A constant in the other factors averages to zero against the odd sink pin. A linear term in the *other* sink vector averages to zero by the actual independent pure Wilson law. The same-sink linear term uses \(E[r^2]\sim3/(6\beta)=1/(2\beta)\) with uniform spherical angular moments. The absolute remainder is \(O(E[|v_{\rm pin}|(|v_1|+|v_2|)^2])=O(\beta^{-3/2})\); the exponentiated tilted complement of the cap is \(O(e^{-c\beta})\) under the same uniform polynomial bound. This is \(o(\beta^{-1})\) after the common extra \(1/t\) has been factored out, so there is no interchange of a \(\beta\)-error with a larger spatially constant long mode.

At that linear sink term \(X_B\) is the sole oriented internal Wilson update \(\Delta_B\), \(p_B=1\), \(v=G_{rA}\), \(M_1=G_{rs}\mathrm{pin}\). Thus the two pieces for the coefficient are exactly \(G_{rA}^{(0)}\Delta_A G_{AB}^{(0)}\Delta_B G_{Bs}^{(1)}\) and \(-\tfrac12\mathrm{tr}(\Delta_B G_{BA}^{(0)}\Delta_A G_{AB}^{(0)})G_{rs}^{(1)}\) with the original spin, pin and volume factors. Superscript 1 uses the spatial-difference limit and 0 the leading constant. Every isotropic axis average here is a second moment, captured by the six signed axes independently. The scalar electric time signs and magnetic Gamma profiles are exactly the earlier perpendicular N36 fixture.

## Exact integer Clifford replay

The [Gaussian-integer verifier](verify_n36_perpendicular_asymptotic_clifford.py) replays the exact spin coefficients. It uses dyadic long blocks scaled by 8, pins scaled by 4 and exact integer matrix multiplication with overflow guards. The exact sums before dividing by 36 angular pairs, with the original \((+,-)\) spin output, are:
\[
\begin{array}{c|rr}
 &B&E\\
 t-1&(0,36864)&(3072,0)\\
 t&(0,0)&(12288,6144)\\
 t+1&(0,0)&(-768,0)
\end{array}
\]
Thus the \(\mathcal A_N\)-normalized rows have \(B(t-1)=(0,1024)\), \(E(t-1)=(256/3,0)\), \(B(t)=0,E(t)=(1024/3,512/3)\), \(B(t+1)=0,E(t+1)=(-64/3,0)\). For \(b=-B(t-1)/2,\ u_\sigma=(E_\sigma(t+1)-E_\sigma(t-1))/2,\ c=B(t)+E(t)\), preserve the exact native wedges \(P=2(b_+u_- -b_-u_+)\), \(\widehat\delta=-2(c_+u_-+c_-u_+)\). The limiting signs and constants follow. The normalized signed vacuum tends to the flat value one as all three links concentrate at identity and the finite-rank vacuum polynomial is uniformly bounded. No signed-vacuum replacement is used in deriving either sign.

