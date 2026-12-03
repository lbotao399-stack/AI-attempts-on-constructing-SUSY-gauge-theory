# A nonaligned frozen native pair has polarized cross-contact

Use the [nonaligned Wilson effective-field chart](RG_NONALIGNED_PIVOT_EFFECTIVE_FIELD_TEST.md) for a pair with \(R=I,c=1\) and \(A=4e_0-e_1,\ B=3e_1-e_0\) in real quaternion coordinates. The common center is \(u_*=e_0,\ v_*=e_1\); \(h=4,\ k=3,\ \tau=1/\sqrt{12}<1\), so the exact deficit gives a unique global maximum. These staples are realizable in a frozen Wilson layout: take two neighboring parallel active links, transverse links identity, and choose their other same-direction neighboring link staples independently. Their transverse neighbor sets are disjoint on an even bipartite torus of size at least six. The five unit staples for \(A\) can be four \(e_0\) and \(-e_1\); for \(B\) use three \(e_1\) and the two unit vectors \(-e_0/2\pm\sqrt3\,e_2/2\). Choose inverses in the frozen links as required by orientation.

In the \(\beta^{1/2}\)-scaled quaternion tangent variables, the Gaussian precision is
\[
 \begin{pmatrix}hI&-c S\\-c S^\ast&kI\end{pmatrix},
 \qquad S=P_{u_*}R P_{v_*}\text{ restricted to the two tangent spaces}.
\]
The cross covariance is \(c S(hk I-c^2S^\ast S)^{-1}\) by block inversion. The restricted singular values are \(1,1,|u_*\cdot Rv_*|\): rotate to the plane of the two normals and its two-dimensional orthogonal complement. At this explicit pair, the two common transverse axes \(e_2,e_3\) each have cross covariance \(1/11\), whereas the distinguished axes \(e_1\) at \(u_*\) and \(e_0\) at \(v_*\) have zero cross covariance. A scalar independent refresh cannot match these channels.

If the full positive Pfaffian is smooth and strictly positive at the fixed exterior maximizing chart with bounded derivatives there, and the rest of the compact domain has the ordinary exponentially suppressed fixed-chart tail (bounded Pfaffian at this fixed lattice), the normalized centered second moments approach these values up to \(O(\beta^{-1})\). Expand the Wilson deficit and the Pfaffian about the exact maximizing point: the cubic Wilson correction and linear Pfaffian correction at order \(\beta^{-1/2}\) are odd, so integrate to zero against the even Gaussian for second moments and normalization. First moments at most \(O(\beta^{-1/2})\) contribute only quadratic order to the centered covariance. These are fixed-exterior conditions, not a proven uniform positive sea or controlled signed vacuum near a zero. The result isolates a source polarization the native matching must retain.

## First leakage in the plane channel

In the scaled center plane put \(s=x\cdot e_1,\ t=y\cdot e_0\), with \(X,Y\) the two-dimensional common transverse components. The Gaussian has \(s,t\) independent of each other and of \(X,Y\), variances \(1/4,1/3\); the transverse blocks are \(3I/11,4I/11\), cross \(I/11\). The cubic Wilson contribution to the exponent is
\[
 L_3=-\tfrac12[s(t^2+|Y|^2)+t(s^2+|X|^2)] .
\]
The quartic Wilson and sphere-volume terms are individually even in \(s,t\); their direct pairing with \(st\) is zero. With \(g,H\) the log-Pfaffian gradient and Hessian in the unscaled tangent coordinates, the first term of the centered covariance of the **scaled** marks is
\[
 \beta\,{\rm Cov}(s,t)=\frac{259}{8712}-\frac{g_t}{36}
              -\frac{g_s}{48}+\frac{H_{st}}{12}+o(1).
\]
Explicitly the pure Wilson term is \(\langle stL_3^2\rangle/2-\langle sL_3\rangle\langle tL_3\rangle\). Use \(\mathbb E|X|^2=6/11,\mathbb E|Y|^2=8/11,\operatorname{Cov}(|X|^2,|Y|^2)=4/121\) to evaluate it as \(259/8712\). The product of Pf gradient terms cancels after centering, leaving \(L_3\) paired with the gradient and the Hessian term. These fermionic derivatives are of the full Pfaffian at the fixed chart and are not evaluated here. They can cancel the explicitly positive pure coefficient; omitting them would not certify the native channel sign.
