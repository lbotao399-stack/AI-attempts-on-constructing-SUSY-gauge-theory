# Exact quadratic phase control on a genuinely coupled native Wilson pair

Scope: actual heavy \(N=36,m=-1/2,\beta=4\log36\) same-bond Wilson–Majorana AP source geometry of PR #268. This is a local conditional zero-mean estimator control, not physical phase cancellation, not an altered definition of \(P,\widehat\delta\), and not an unrestricted sign or score result. The different near-pole route is not used.

## 1. Genuine private adjacent pair with a shared Wilson plaquette

Keep the original two physical source marks at clocks 0 and 11, with same-axis quaternions \((399/401,(40/401)e_1)\). Release only the actual same-bond spectators at clocks 5 and 6; all other links are identity. A transverse lattice translation places the bond away from the transverse coarse roots without changing any physical normalized AP kernel. The released spatial links are then free at fixed true retained three-link products, even though their times are adjacent. Their mutual temporal plaquette is actual, and each leaf has five ordinary identity staples. In exact reference Haar coordinates \(x,y\in S^3\) the true Wilson conditional is
\[
 dW(x,y)=Z^{-1}e^{\,5\beta x_0+5\beta y_0+\beta x\cdot y}\,d\sigma(x)d\sigma(y).
\]
Only the reference Haar factorizes; the Wilson edge and the full Pfaffian/source factors do not. Setting the older clock-3/4 extension to identity is a fixed geometric condition, not an integrated independent proxy for either of these two leaves. The source operator still retains all original electric/magnetic, AP, and direct clover contacts. The native support geometry says the two spectators never form one of the direct marked pairs at clocks \(11,12,13\) (see the source support scan and 24+6 actual native cross code at 6f21d72e94258e400f5e79a09cbdf0ea923958d7); all output rows include their effect on the original sea and propagator.

Write \(F_v\) for the full signed vacuum and \(F_j\) for every original signed source row in the keeper's common free-Pfaffian-normalized units. Each original unmarked link appears as its complete adjoint rotation in the retained 24-dimensional rank-one spin/color block. Each fixed direction has \(3\times3\) color difference \(R(q)-1\), whose first and second minors are degree two and whose third minor is zero; the two directed endpoints give degree at most four per leaf for both source and vacuum rows. The same complementary-minor degree bounds apply to the full original bordered sources. This is why all conditional raw coefficients below are genuinely finite integer-degree even moments.

## 2. Directed vacuum positivity and explicit quantitative Gram floor

Suppress the unused fifth-link slot by taking its color difference exactly zero. Moving four bonds at clocks \(0,11,5,6\) gives the actual normalized full vacuum
\[
 F_v=\det\!\left[\,1+\left(H_{ij}(R_j-I_3)\right)_{i,j=1}^8\,\right].
\]
There are eight directed spin-rank-one blocks, each with three physical color coordinates. This is the same full free AP Fourier reduction as the original bordered reader, not a reference sea substituted for it. The real \(H_{ij}\) combine its two spin entries with the original directed signs. Use \(\|R_j-I\|\le80/401\) for the four directed endpoints of the fixed source marks, and \(\|R_j-I\|\le2\) for the four moving endpoints, globally over the actual pair. In the max-over-eight color-Euclidean-block norm, the directed Fourier replay bounds the row sums of the perturbation by \(0.201\). In order, the first four are \(<0.008943\) and the last four \(<0.200271\), including all Fourier modes and both original AP paths. No positivity of a generic full Wilson sea is invoked. Therefore
\[
 (799/1000)^{24}\ \le F_v(x,y)\le (1201/1000)^{24}
\]
on the entire pair. Indeed the eigenvalues of the perturbation lie in the disk of radius \(0.201\); continuous real scaling to zero fixes the determinant sign and \(|1+\xi|\ge0.799\) for every eigenvalue. This is a true vacuum sign for the specified *finite conditioned pair*, not for all unrestricted Wilson fields. It remains valid where one or more marked rows vanish.

Use six center-even linear phase variables \(\xi=8 x_0\vec x,\ \eta=8 y_0\vec y\), and the complete feature vector \(p\) of six linears plus their 21 degree-two monomials, excluding the constant. Let \(I_v=E_W F_v\), \(\bar p=E_W(F_vp)/I_v\) and
\[
 G= E_W[F_v(p-\bar p)(p-\bar p)^T].
\]
The Gram is strictly positive, quantitatively. On the positive scalar caps \(|\vec x|,|\vec y|\le1/4\), each map \(\vec x\mapsto x_0\vec x\) has positive Jacobian eigenvalues at most one and image containing the cube \([-1/8,1/8]^3\); its radial image radius is \(\sqrt{15}/16>\sqrt3/8\). The normalized Haar pushforward density on that unscaled cube is at least \(1/(2\pi^2)>1/20\). The normalized Wilson exponent loses at most \((3/4)\beta<12\) there, since \(x_0,y_0>15/16\), \(x\cdot y\ge7/8\), and \(Z\le e^{11\beta}\). Thus the vacuum-weighted actual measure dominates Lebesgue measure on the unscaled phase box by
\[
 \kappa_0=(799/1000)^{24}/(400\cdot 3^{12}).
\]
The corresponding box in \((\xi,\eta)\) is \([-1,1]^6\), whose preimage volume is \(4^{-6}\). Under its normalized uniform measure the centered six linears and centered 21 quadratics are mutually orthogonal; their variances are \(1/3,4/45,1/9\) for linears, squares, different-coordinate products, respectively. Minimizing the square over its centering constant in the box gives the exact, though conservative, bound \(G\succeq \kappa_0\,4^{-6}(4/45) I_{27}\). The positive floor requires no pointwise ratio of a signed Ward source to zero.

Because both physical marks and ordinary staple fields are invariant under simultaneous color rotations fixing \(e_1\), every \(F_j\) and \(F_v\) is an \(SO(2)\)-invariant scalar in the two free links. The exact projection problem is therefore only nine-dimensional: use the two axial linear phases, their three quadratic products, the transverse two squares and dot product, and the transverse oriented-area product. Explicitly these are \(\xi_1,\eta_1,\xi_1^2,\xi_1\eta_1,\eta_1^2,|\xi_\perp|^2,\xi_\perp\cdot\eta_\perp,|\eta_\perp|^2,\xi_2\eta_3-\xi_3\eta_2\). Every orthogonal nontrivial \(SO(2)\) representation component has zero moment of these invariant scalar rows; the signed Gram and original \(W\) remain actual coupled throughout. For nonaligned marks use the full 27 features with the same positive floor as long as the same directed vacuum bound remains valid.

## 3. Source-aware exact projection and true bounded variance

For each original signed row put \(B_j=E_W[F_j(p-\bar p)]\), \(b_j=G^{-1}B_j\), and define the controlled numerator
\[
 F_j^\perp=F_j-F_v\,b_j^T(p-\bar p).
\]
All calculations use exact physical Wilson moments. Then \(E_WF_j^\perp=E_WF_j\) and \(E_W[F_j^\perp(p-\bar p)]=0\): it removes both linear and quadratic phase layers of the conditional vacuum-normalized estimator, including the cross-link products. The original \(P,\widehat\delta\) remain products of independent integrated history means. The physical signed phase drift is not zero (the earlier one-leaf counterexample remains); a physical tilted expectation or new marked source must restore the removed term instead of using this control as a replacement law.

Keep the actual original \(A=\sum\lambda_j|F_j|\), including its declared positive vacuum coefficient \(\lambda_v\) whenever this estimate is used, and \(a_A=E_W A\). On its original tilted law \(\nu=A\,dW/a_A\), no change of \(A\) is made. Since \(A\ge\lambda_vF_v>0\) and \(b_j^T(p-\bar p)\) is exactly the orthogonal projection of \(F_j/F_v\) in \(L^2(F_vdW)\),
\[
 E_\nu\left|\frac{F_j^\perp}{A}\right|^2
 \le \frac{1}{\lambda_v a_A}\int\frac{(F_j^\perp)^2}{F_v}\,dW
 \le\frac{1}{\lambda_v a_A}\int\frac{F_j^2}{F_v}\,dW
 \le \frac{E_WF_j^2}{\lambda_v^2(799/1000)^{48}}.
\]
The same bound applies to the correction itself by projection contractivity. Here \(E_WF_j^2\) is itself a finite even polynomial moment of the exact local pair. This is an actual normalized finite variance bound, insensitive to zeros of individual physical marked rows. If the vacuum is excluded from the original absolute weights, do not infer this normalized estimate, and do not add vacuum mass to the sampling law just to make it true. This projection norm is not a claim that the true \(A\)-weighted total variance must improve over the original estimator's variance, because the optimization was with \(F_vdW\).

## 4. Exact integer-degree moment engine for actual coefficients

An executable finite prescription does not require any generic complex background comparison. Reconstruct each raw \(F_j(x,y)\) by the existing degree-four stereographic Newton grid of 35 queries in each link (the native pure-cofactor runner evaluates these, retaining all contacts), or use its direct paired-minor tensors. Multiply by the explicit phase polynomials before integrating. All degree-exponent queries needed for \(G,B_j\) and the displayed variance bound have at most degree 12 in each quaternion and are even separately. For a monomial \(x_0^{a_0}\vec x^\alpha y_0^{b_0}\vec y^\gamma\), write \(s=x_0,t=y_0\) and expand independently the two actual shared-edge factors \(e^{\beta st}\), \(e^{\beta\vec x\cdot\vec y}\). At scalar order \(j\) and vector order \(l\), with \(\rho=\deg\alpha,\sigma=\deg\gamma\), the term is
\[
 \frac{\beta^{j+l}}{j!\,l!}\,
 A_{5\beta}\!\left(a_0+j,(\rho+l)/2\right)
 A_{5\beta}\!\left(b_0+j,(\sigma+l)/2\right)\,
 G_l(\alpha,\gamma),
\]
with consistent \(e^{-5\beta}\) factors in the two \(A\)'s,
\[
 \begin{aligned}
 G_l(\alpha,\gamma)
 &=l!\sum_{k_1+k_2+k_3=l}
       \frac{M_{S^2}(\alpha+k)M_{S^2}(\gamma+k)}{k_1!k_2!k_3!},\\
 A_h(a,d)&=e^{-h}\sum_{n\ge0}\frac{h^n}{n!}
    {\bf1}_{a+n\ {\rm even}}\frac{(1/2)_{(a+n)/2}(3/2)_d}{(2)_{(a+n)/2+d}} .
 \end{aligned}
\]
Any \(G_l\ne0\) forces \(\alpha+k,\gamma+k\) componentwise even, hence the two scalar-square exponents are nonnegative **integers**. The normalized \(S^2\) moments are zero if any exponent is odd, and otherwise \(\prod_i(e_i-1)!!/(|e|+1)!!\). All remaining coefficients are rational functions of the single actual \(\beta\) and its positive exponentials; retain the same coupled unmarked Wilson partition by applying the identical calculation to the constant 1. One-dimensional exponentials and the absolutely convergent series are enclosed by geometric-capped Taylor tails: at order \(L\), the tail for \(|u|\le B\) is \(\le [B^{L+1}/(L+1)!]/[1-B/(L+2)]\) when \(L+2>B\). Apply the scalar and vector tails before signed combination, and the scalar-tilt series similarly. Scaling all weights by \(e^{-11\beta}\) avoids assigning an artificial large partition scale. Thus the definition of \(G^{-1}B_j\) is an exact convergent integer-degree conditional construction with positive determinant proved above; directed operations can evaluate it to any requested accuracy. There is no causal ordering claim that these two leaf quaternions are independent.

The AP row bound and finite-circle exact monomial replay accompany this packet. Numerical coefficients of all nine corrected rows are not asserted unless directly replayed. This does not change the separately published whole-space score or independent-history Ward sign.
