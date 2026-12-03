# What would improve the native short-depth curvature bound

In the native positive equal-time slice distribution, for a contractible \(\ell\)-square keep the actual same-history ordered plaquette tiling, as in [short-depth matching](RG_NATIVE_SPATIAL_FLOW_SHORT_DEPTH_MATCHING.md). Let \(Q_i=(1-D_i,b_i)\) be the oriented root-conjugated quaternion of the \(i\)-th unit face, \(H_{i-1}=\prod_{j<i}Q_j\), and \(U_i=H_{i-1}(0,b_i)\) in quaternion coordinates. The exact telescope is
\[
 H-1=\sum_i U_i-\sum_i D_i H_{i-1},\qquad 2D_H=\|H-1\|^2 .
\]
The native one-face first and second moment bounds supply \(\sum_i E\|U_i\|^2\le C\ell^2/\beta\) and \(\|\sum_i D_i H_{i-1}\|_{L^2}\le C\ell^2/\beta\). Root conjugation, the original surface order, and the unit norms remain in these expressions. Thus the missing gain past the deterministic tiling scale is control of \(\sum_{i\ne j}E\langle U_i,U_j\rangle\), not covariance of scalar elementary face traces. For example, if the actual off-diagonal inner products are bounded above by \((C/\beta)(1+d(i,j))^{-\kappa}\) in two-dimensional face distance, shell summation gives
\[
 E D_H\le C\left[\ell^4/\beta^2+
  (\ell^2/\beta)\begin{cases}
    \ell^{2-\kappa}&0<\kappa<2,\\
    1+\log\ell&\kappa=2,\\
    1&\kappa>2 .
  \end{cases}\right].
\]
Here the one-face moments are native at the original angular strip; for other observables, such as a flowed field, their second moment must be established separately. Summable dressed covariance would reach \(\ell\ll\sqrt\beta\). This is a conditional estimate, not a decay claim.

An alternative exact formulation reveals the conditional drift. For the genuine ordered face filtration \(\mathcal F_i\), \(d_i=E(U_i\mid\mathcal F_{i-1})\), the martingale difference sum has squared \(L^2\) norm at most \(C\ell^2/\beta\) using orthogonality and the same diagonal budget. It suffices to bound \(\|\sum_i d_i\|_2\) at the desired square scales. The prefixes must be retained; one cannot assume that each raw color vector conditional mean is zero by single-site gauge invariance.

One piece of conditional drift has a genuine native bound, but it concerns a link rather than the ordered face. On an angular-good whole positive fiber, freeze all but one link with Wilson staple stiffness \(s\ge c\beta\), rotate to its Wilson maximizer, and write \(h=(\cos\theta,\sin\theta\,n)\). Its density is proportional to \(e^{s\cos\theta+V(h)}\), with \(\operatorname{osc}V+\operatorname{Lip}V\le C\) by the site Green log-Pf bounds. Under the central Wilson factor the vector mean is exactly zero; subtract the value \(e^{V(1)}\) before taking the tilted expectation. Both \(|\sin\theta|\) and that likelihood difference cost \(O(\theta)\), and the normalized second angle moment is \(O(\beta^{-1})\). Thus even the actual fermion-tilted **staple-centered** vector drift is \(O(\beta^{-1})\), uniformly on that exterior; its variance and radial deficit are also \(O(\beta^{-1})\). This does not bound the conditional orientation of the fluctuating staple relative to the face prefix, which is part of \(d_i\). No conclusion about the complete signed Ward current or the fixed heavy endpoint follows.

## A controlled same-history staple substitution at longer path scales

On a frozen angular-good exterior, take \(J\) stiff pivots with no common active plaquette. Each staple center is exterior determined. After factoring all fixed path factors and the staple centers, the relative difference between the actual and staple-replaced ordered paths is an ordered product \(\prod_i h_i\) of center-relative residuals, conjugated by fixed factors and inverted where path orientation requires. The complete conditional law of each pivot given all the other pivots still has the preceding one-link drift and variance bounds: the pure Wilson center is unchanged and the actual log-Pfaffian oscillation and Lipschitz bounds are uniform in the remaining pivots. Therefore \(\|E(h_i-1\mid\mathcal F_{i-1})\|\le C/\beta\) and \(E(\|h_i-1\|^2\mid\mathcal F_{i-1})\le C/\beta\) by the tower property for the path filtration. The sum of centered, prefix-multiplied increments is a martingale with squared norm at most \(CJ/\beta\); the summed drifts have norm at most \(CJ/\beta\). This proves the true positive-fiber path comparison
\[
 E\|H-H_{\rm staple}\|^2\le C(J/\beta+J^2/\beta^2),
\]
also for the maximum partial residual via the martingale maximal inequality. No mixed-Hessian or assumed independence is needed.

For stiffness at least \(3\beta\), if the six-staple norm is \(<3\) then at any value of the pivot the sum of the six real plaquette half-traces is \(<3\). Some deficit is \(>1/2\); the reduced-coupling single-face estimate bounds the **absolute** original vacuum cost by \(O(J e^{-\beta/4})\) after a union over the prescribed pivots and their faces. On a spatial straight path of length \(\ell\) one can choose pivots at spacing \(C\sqrt\beta\), with all mandatory cuts padded in the angular proof. Then \(J\asymp\ell/\sqrt\beta\), and the bound vanishes for \(\ell=o(\beta^{3/2})\). It compares the actual original path and its particular staple-replaced version on good fibers; once the exterior is integrated, the excluded signed contribution is controlled in absolute vacuum units. Since staple centers may depend on neighboring time slices, do not assert that this normalized signed comparison of two paths is a globally positive equal-time norm. Nor does the estimate imply identity concentration of the staple path itself, or suppression of the actual geometric face drift.
