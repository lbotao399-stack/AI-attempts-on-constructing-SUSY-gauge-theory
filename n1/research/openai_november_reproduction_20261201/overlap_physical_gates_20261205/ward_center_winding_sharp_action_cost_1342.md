# A sharp Wilson action cost for the fixed native center-winding fiber

Use the same fixed exterior as the explicit projectively flat rejected example in the native Ward center-fiber reduction. At time \(t-1\) all spatial links are \(I\); at \(t+1\) all direction-one links are \(V=\exp(2\pi T_3/N)\), \(T_3=i\sigma_3/2\), with \(V^N=-I\); other directions are \(I\). On the long exterior time arc the angle decreases from \(2\pi/N\) to zero, with all exterior temporal links \(I\). For sufficiently large \(N\) the frozen outside satisfies the original collar.

Gauge-fix the incoming links at the sink slice to \(I\), as in the exact Haar quotient. On a line of constant transverse position \((x_2,x_3)\), let \(W_x\) be the fundamental spatial direction-one link on the sink slice and \(C_x\) its outgoing temporal link. Set \(R_x=C_x V C_{x+1}^{-1}\), with the spatial index periodic; their ordered product is \(C_0V^N C_0^{-1}=-I\). The past temporal face over this link has angle \(\angle W_x\), and the future face angle is \(\angle(R_x W_x^{-1})\). Here \(\angle U=d(I,U)\in[0,\pi]\) is the bi-invariant SU(2) angle with \(\frac12\operatorname{tr}U=\cos(\angle U)\). By the triangle inequality and bi-invariance,
\[
 \pi\le\sum_x\angle R_x
 \le\sum_x \big[\,\angle W_x+\angle(R_x W_x^{-1})\,\big]
\]
on every physical lift. On the admitted small fundamental collar \(s\mapsto1-\cos s\) is convex and increasing. Hence these \(2N\) faces contribute at least \(2N[1-\cos(\pi/(2N))]\) to the SU(2) Wilson deficit on the line. Sum over the \(N^2\) transverse lines. All other affected deficits are nonnegative, so the exact lower bound is
\[
 \min_{\text{admitted fundamental star}}\ 
 \sum_{\text{affected }f}\left(1-\tfrac12\operatorname{tr}U_f\right)
 =2N^3\left[1-\cos\left(\frac{\pi}{2N}\right)\right]
 =\frac{\pi^2}{4}N+O(N^{-1}).
\]
Equality is attained by \(C_x=I\), direction-one sink links \(W_x=V^{1/2}\) with the near-identity square root, and other sink links \(I\). These faces are admitted for sufficiently large \(N\) and all other affected faces are flat.

In contrast, the projectively flat but rejected assignment \(C_x=V^{x_1}\), \(W_x=I\) has all affected adjoint faces \(I\) and zero deficit if each face is assigned its positive fundamental lift independently. The required winding is odd, so this fake zero-deficit assignment has **exactly zero** original collar weight; it is not a physical competing saddle. Both assignments have arbitrarily small projective curvatures as \(N\) grows. On the projective small-cap domain, a continuous path cannot change the winding of the local lift data: lift the link path on the interval, and each face stays in its chosen signed half-trace hemisphere unless it exits the cap. Relabeling individual endpoint lifts only adds a spatial center coboundary to the prescribed future signs after the past signs are fixed. Thus accepted and rejected starts can belong to distinct components for the same frozen exterior.

Dropping the winding tests before a low-action approximation can therefore remove an exact order-\(\beta N\) penalty in this exterior, even though every projective face in the rejected fixture is flat. This is an action comparison at fixed exterior, not a bound on normalized Gibbs likelihood or on the remaining signed reader. The original determinant and sources have not been replaced and no score is implied.
