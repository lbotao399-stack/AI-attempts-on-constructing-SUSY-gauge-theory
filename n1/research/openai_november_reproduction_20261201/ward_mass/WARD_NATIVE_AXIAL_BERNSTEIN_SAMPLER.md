# Native axial quotient sampler using joint Bernstein envelopes

Work at fixed exterior with a true fundamental Wilson staple parallel to the scalar chart axis (in particular a scalar staple), and native raw row polynomials invariant under the same residual axial rotations \(\mathbf q_\perp\mapsto R\mathbf q_\perp\). These assumptions hold on the one-axis frozen native fiber; they must be checked if treating other exteriors. Keep every row orientation, physical source contact, and Wilson/AP data. Invariant polynomials are polynomials in \(x=q_0,y=q_\parallel,|\mathbf q_\perp|^2\): in the complex transverse coordinates the two angular powers must agree. On the sphere replace \(|\mathbf q_\perp|^2=1-x^2-y^2\), preserving the total degree bound. For \(A=\sum_j\lambda_j|p_j(x,y)|\), \(\lambda_j>0\), the target is the actual conditional \(e^{-H(1-x)}A\,d\sigma\), not a signed-vacuum normalization. Projection of normalized Haar \(S^3\) to \((x,y)\) is uniform on the disk. For example \(x=\sqrt r\cos\phi,\ y=\sqrt r\sin\phi\), with \(r\) uniform on \([0,1]\) and both original plane angles independent uniform; restore the remaining angle independently after acceptance.

## Common rational Bernstein basis

Use two hemispheres \(\epsilon=\pm1\):
\[
 x=\epsilon\frac{1-t^2}{1+t^2},\quad y=\frac{2tz}{1+t^2},
 \quad 0\le t\le1,\quad -1\le z\le1,\quad
 \frac{dx\,dy}{\pi}=\frac{8t^2}{\pi(1+t^2)^3}\,dt\,dz .
\]
The poles and equator have zero measure. The same construction works for a Wilson staple having an additional axial component parallel to \(y\); replace the exponent \(-H(1-x)\) by \(h_0x+h_1y-\sqrt{h_0^2+h_1^2}\) in true masses and bound it over the rectangle for the elementary squeeze below. Under scalar staple the true law factors as a radial density times uniform \(z\) before the \(A\)-tilt.

For every rectangle cell \(C=[a,b]\times[c,e]\) use common denominator \(D(t)=(1+t^2)^d\) where \(d\) is the largest row degree. Numerators \(N_j(t,z)=D\,p_j(x(t),y(t,z))\) are polynomials of bidegree at most \((2d,d)\). Express both \(D\) and all \(N_j\) in the same tensor Bernstein basis \(w_{ik}\) on \(C\). For fixed rectified coordinates \((u,v)\in[0,1]^2\), the monomial \(u^r v^s\) has Bernstein coefficients \({i\choose r}{k\choose s}/[{2d\choose r}{d\choose s}]\), interpreted as zero when an upper index is too small. All denominator coefficients \(D_{ik}>0\) since the coefficients of \(D(a+(b-a)u)\) in powers of \(u\) are nonnegative, with strictly positive constant. Consequently the complete signed row vector at any point is a convex combination of shared node vectors \(v_{ik}=(N_{j,ik}/D_{ik})_j\), with weights \(D_{ik}w_{ik}/D(t)\ge0\) summing to one. Therefore a simultaneous deterministic interval is
\[
 B_C=\max_{ik}\sum_j\lambda_j|v_{j,ik}|,
 \qquad
 L_C=\max(0,\min_{ik}\sum_j\lambda_j s_jv_{j,ik})
 \le A\le B_C
\]
for any \(s_j\in[-1,1]\), e.g. signs of row values at the cell center. One may optimize \(L_C\) by a small LP over these \(s_j\); it is the minimum of the weighted absolute norm over the convex hull of node vectors by elementary finite convex duality. \(B_C\) never exceeds the sum of separate row upper envelopes, and constants are retained exactly. For example, the two rows \(1+y,1-y\) give the joint bound 2 on each full hemisphere (indeed \(A=2\)), versus 4 from separate full hemisphere coefficient bounds. If coefficients are enclosed rather than exact, upper-bound each absolute node coordinate and minimize over the outward lower linear function; \(D_{ik}\) is still explicit and positive. No division by \(p_j\) or the signed sea is used.

## Two rigorous proposal variants

Let \(m_C=\int_C e^{-H(1-x)}dx\,dy/\pi\). Draw a rectangle with probability proportional to \(B_C m_C\), then draw from truncated genuine Wilson law in it, accepting with probability \(A/B_C\). The proposal density times this acceptance equals a constant times the actual target, and the state-specific one-proposal acceptance obeys
\[
 \frac{\sum_C m_C L_C}{\sum_C m_C B_C}\le \eta\le1 .
\]
Cells with \(B_C=0\) can be omitted. Exact normalized draws can use interval evaluation of the positive integrals and inverse radial CDF with continuous uniforms. Such evaluation is elementary on \([a,b]\): interval Riemann sums converge for the smooth positive radial density, and uniform threshold equality has probability zero. Transcendental dependence on the true staple is retained, not rounded to a changed measure.

There is also a simpler **quadrature-free proposal** under a scalar staple. Put \(v_C=(b^3-a^3)(e-c)/3\), \(x_+=\max_C x,\ x_-=\min_C x\), and
\[
 R_C^+=(1+a^2)^{-3}e^{-H(1-x_+)},\qquad
 R_C^-=(1+b^2)^{-3}e^{-H(1-x_-)} .
\]
Choose cell with weight \(v_C B_C R_C^+\). Sample \(t=(a^3+(b^3-a^3)U)^{1/3}\) and \(z=c+(e-c)V\) independently with uniforms \(U,V\). Accept with probability
\[
 \frac{A(t,z)}{B_C}
 \frac{(1+t^2)^{-3} e^{-H(1-x(t))}}{R_C^+}.
\]
Both components are in \([0,1]\); the \(\frac8\pi\) cancels from proposal weights and acceptance. Scalar products and categorical choices require only directed finite real arithmetic and one exponential per cell, not numerical integrals or even moments. The acceptance is bounded below by
\[
 \frac{\sum_C v_C L_C R_C^-}{\sum_C v_C B_C R_C^+}.
\]
For the pure base factor \(R_C^-/R_C^+\ge e^{-(3+2H)(b-a)}\), using \((\log(1+t^2))'\le1\) and \(|x'|\le2\). In the optional tilted \(y\) case use any certified cell min/max of the prescribed exponent and sample \(z\) uniformly in the quadrature-free proposal. Thus a practical strategy is to start coarse, then split cells with the largest contribution to the certified numerator–denominator gap, including the physical tilted mass rather than demanding uniform angular refinement.

For fixed \(H\) and nonzero \(A\), finer rectified meshes can make either variant's guaranteed acceptance arbitrarily close to 1. Indeed all numerator and denominator polynomials have bounded partial derivatives of all finite orders on the chart. Coefficients of their restrictions in powers \(u^r v^s\), except the constant, are bounded by fixed derivative constants times \((b-a)^r(e-c)^s\). Monomial-to-Bernstein conversion has factors \(\le1\), so all associated Bernstein coefficients differ from the corner value by \(O(d;\max(b-a,e-c))\) with a fixed finite data-dependent Lipschitz constant. With \(D_{ik}\ge1\), ratio vectors have the same property. Choosing row signs at a corner gives upper/lower widths \(O(\max(b-a,e-c))\) uniformly. The radial maximum/minimum ratio converges to one as just quantified. Multiplying the widths by positive cell masses and summing tends to zero; the exact target integral is strictly positive by continuity and nonzero \(A\). This is an exact single-link conditional update and a certificate for its local rejection cost, not global Gibbs mixing or a native measured signed sign. With already available tilted moments, an efficient practical stop rule can compare the established half-staple screen against these certified cell costs before building a finer partition.

Replay: 13,206 exact rational checks on degree-2, 4 and 10 fixtures, both charts and multiple cells. Tests cover positive denominators, preservation of signed control-point combinations, bound inequalities, and the two-row strict envelope saving. No live native acceptance is inferred.
