# D05: gauge-saturated deterministic tubes, with the exterior left free

Keep the original adjoint AP overlap, \(\beta=3\log N/\pi^2\), \(V=N^4\), collar, and physical \(G_P\)-floor \(x=3/(8N^2)\). This estimate concerns classes specified by strong link-coordinate stability constraints, not all localized charged kernels. In particular it applies to the stability neighborhoods accompanying [the shrinking-charge examples](d05_native_shrinking_charge_shape_1612.md).

## A local graph constraint without a global gauge choice

Let \(B\) be any declared set of \(m\) links touching \(k\) sites. Fix a deterministic center of link values on \(B\). Let \(T(B,\delta)\) be the event that those values are within sup chord distance \(\delta\) of some gauge transform of the center, with *no condition on any link outside \(B\)*. Here \(0<\delta<1/10\) and product Haar \(\lambda\) is normalized. A chord \(\delta\)-net on each of the \(k\) site copies of \(SU(2)\) has at most \((C/\delta)^{3k}\) total points. Every center orbit point is within \(2\delta\) uniformly in the \(B\)-links of one of the net images, by bi-invariance of the chord. Each \((3\delta)\)-ball on each of the \(m\) independent links has Haar volume at most \(C\delta^3\), and the exterior integrates to one. Thus
\[
 \lambda(T(B,\delta))\le
 \min\{1,C^{m+k}\delta^{3(m-k)}\}.
\]
This is useful for cyclic dense \(B\), not tree edge constraints. Bundles represented by cut links obey the same local multiplication estimate. The union bound applies to any deterministic library of \(M\) centers (including translated copies or different local sets with the same counts). Adaptive centers parameterized by unrestricted active links are not a deterministic library of this size.

## Compare to the original partition

For physical \(0<x<1\), \(G_P\le1\) by monotonicity in the floor and the pointwise bound \(g_P(s,x)\le g_3(s,x)\), with \(g_3(s,x)\le1\) for sufficiently small physical \(x\). The pure gauge density in bounded original collar normalization is at most \(e^{CV}\). Its partition \(Z_g\) has the elementary lower bound \(Z_g\ge e^{-6V\log\beta-CV}\): constrain all \(4V\) links to a ball \(O(\beta^{-1/2})\) about identity. Each supplies Haar volume \(c\beta^{-3/2}\); the action loss is \(O(V)\) and a sufficiently small such ball lies inside the fixed positive collar. The previously established massless open-chart pressure lower bound gives \(Z_0\ge p_{\rm free}Z_g\,e^{-CV\beta^{-p}}\) for a fixed \(p>0\) in its allowed range. The original AP free spectrum has \(p_{\rm free}\ge e^{-CV}\), by the free fourth-power count starting at a singular gap \(c/N\) and integrating the logarithm. Consequently
\[
 \frac{1}{Z_0}\int_{\cup T(B,\delta)}G_P\,d\mu_\beta
 \le
 M\exp\{3(m-k)\log\delta+6 V\log\beta+CV\}
\]
when \(m>k\). The same bound holds with the actual compensated normalization since its partition is at least \(Z_0\). Also it bounds the contribution \(xA_W/Z_0\) of the tube union for any \(0\le W\le1\) minimal charged profile: \(x p_{\rm red}W\le G_P\). It is not a bound relative to the independent calibration \(c_1\) without a separate lower estimate on \(c_1/Z_0\).

For the whole graph \(m=4V,k=V\), \(\delta=N^{-2}\) produces \(\exp[-18V\log N+O(V\log\log N)+\log M]\). More locally, an \(R\)-by-\(R\)-by-\(R\)-by-\(R\) open box has \(k=R^4\) and \(m=4(R-1)R^3\). For \(R=\lfloor N/(\log N)^u\rfloor\), \(0<u<1/4\), and any fixed inverse-power \(\delta=N^{-\kappa}\) with \(\kappa>0\), the negative term has order \(V(\log N)^{1-4u}\). It dominates the bulk comparison cost \(O(V\log\log N)\), even though this physical box shrinks and every exterior link is free. The same conclusion holds for \(\log M=O(V)\). The estimate alone is vacuous on sufficiently small boxes, or against a concentrated projector formed without closeness to any deterministic link template. No score or gate change.
