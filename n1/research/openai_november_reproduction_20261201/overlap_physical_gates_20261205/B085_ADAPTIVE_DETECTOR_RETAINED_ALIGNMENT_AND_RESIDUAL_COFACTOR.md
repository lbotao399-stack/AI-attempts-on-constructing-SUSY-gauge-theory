# Actual adaptive low-rank detector pressure: retained alignment and residual cofactor criterion

Use the actual native AP overlap mass \(D_m=mI+(1-m)D\), canonical retained \(P=Q_b^\dagger Q_b\), and \(A=D_m+\alpha P\) on the actual Haar histories. Here \(\alpha=b^{-1}/c_b\); an added detector has width \(\eta=O(b^{-1})\). Write \(p(A)=\operatorname{Pf}(CA)\) in the original physical orientation. The [right-source adaptive detector](B085_GROWING_PIVOT_GAP_AND_ADAPTIVE_RANK4_REENTRY.md) is an actual rank-at-most-four projection \(E\) compatible with chirality and the quaternion Majorana structure. This note gives exact sufficient criteria for its **actual conditional pressure**, not proof of the presently needed physical detector alignment.

## Energy relative contacts have a uniform physical Pfaffian bound

Let \(H=\operatorname{Re}A\). On invertible fields \(H\) is positive (the only possible common kernel is \(\ker D\cap\ker P\) at \(m=0\)); \(\operatorname{Re}(H^{-1/2} A H^{-1/2})=I\). Consequently
\(\|H^{1/2}A^{-1}H^{1/2}\|\le1\).
For any positive compatible rank-\(s\) contact \(V\le cH\), the true compressed determinant identity and accretive orientation imply
\[
 p(A+V)\le (1+c)^{s/2}p(A).
\]
Indeed the compressed norm \(\|V^{1/2}A^{-1}V^{1/2}\|\le c\) bounds each of the \(s\) singular values of its identity augmentation; take the positive square root in the Pfaffian ratio. At a zero of \(p(A)\) the common kernel lies in \(\ker H\) and is preserved by \(V\), so both Pfaffians vanish, with no divided massless vacuum. The same conclusion follows by a positive scalar approximation with the actual orientation.

## Exact retained/residual separation at zero mass as well

Set \(\delta=\|(I-P)E\|\), and let \(F\) be the orthogonal projection onto \(\operatorname{ran}((I-P)E)\) (zero if \(\delta=0\)); \(F\) is compatible since \(P,E\) are. Positivity and the quadratic triangle inequality give
\[
 E\preceq 2PEP+2(I-P)E(I-P)\preceq 2PEP+2\delta^2F .
\]
The [native compatible positive contact expansion](OVERLAP_MIRROR_PARITY_LITERAL_SOURCE_POSITIVE_COFACTOR_COMPARISON.md) gives Pfaffian monotonicity, including actual zeros. Apply it first to this split; then apply the energy-relative contact bound to \(2\eta PEP\) **after** adding the residual \(2\eta\delta^2F\), since the latter only increases \(\operatorname{Re}A\) and \(PEP\le P\). For \(r=\operatorname{rank}E\le4\),
\[
 \boxed{\ p(A+\eta E)\le (1+2\eta/\alpha)^{r/2}\,
                      p(A+2\eta\delta^2F)\ .\ }
\]
This bound is exact through physical zeros. The retained part of an adaptive exit incurs only a deterministic constant; the unresolved cost is precisely the residual contact area in the native cofactor weight. In particular a detector in \(P\) has bounded ratio on every original coarse fiber, with no control of an exterior inverse required.

Pointwise the residual determinant is a polynomial of degree at most two in its positive contact size, with nonnegative coefficients \(q_1(U;F),q_2(U;F)\):
\[
 p(A+sF)=p(A)+s\,q_1+s^2 q_2
\]
(with missing degrees zero). For the true conditional Haar integrals with the original Wilson/collar weight \(W_\beta\), write \(Z_A=\int W_\beta\,p(A)\) at that fixed coarse fiber. Then with \(C=(1+2\eta/\alpha)^2\) a uniform rank-four constant,
\[
 \frac{Z_{\rm det}}{Z_A}\le C\left[
 1+\frac{2\eta\int W_\beta\,\delta^2 q_1}{Z_A}
  +\frac{4\eta^2\int W_\beta\,\delta^4 q_2}{Z_A}\right].
\]
The residual direction \(F\) may depend measurably on the actual fine gauge history and right exit. If its range is known to be contained in a larger compatible source space, its coefficients are bounded by those for the corresponding contact projection by the same nonnegative mixed expansion. The numerator includes original zero-body histories if a residual contact saturates them; they are not silently removed by a vacuum ratio. Small \(\delta\) under the bare or original body probability alone does not control these **cofactor-weighted** integrals.

For positive physical \(m\), \(H\ge mI+\alpha P\), so the direct energy-relative bound is
\[
 p(A+\eta E)\le
 (1+2\eta/\alpha+2\eta\delta^2/m)^{r/2}p(A).
\]
At \(b\asymp N\), \(\alpha,\eta\asymp N^{-1}\), \(m\asymp N^{-2}\), it is sufficient to have \(\delta=O(N^{-1/2})\) pointwise. This is not inferred for the actual adaptive exit from plaquette concentration or the previously proved mesoscopic block statements.

There is a truly massless substitute for this alignment condition. If every unit \(e\in\operatorname{ran}E\) admits \(e=Py+D^\dagger z\) with \(\|y\|+\|z\|/\sqrt b\le C\), the detector is uniformly energy-relative at \(\eta\asymp1/b\). Indeed
\(\|H^{-1/2}P\|\le\alpha^{-1/2}\), \(\|H^{-1/2}D^\dagger\|\le1\), since \(H=D^\dagger D+\alpha P\) at \(m=0\). This proves the energy-relative bound on the invertible sector. The decomposition is perpendicular to the common zero sector as well, and there the contact cannot lift it. Again the estimate is a criterion on the actual adaptive exit, not a source-independent inverse norm.

## Why a rank bound and small angle alone do not prove the physical comparison

An exact finite GW/quaternionic model shows the residual pressure issue. Put \(D=I\) on a retained compatible four-plane, and \(D=(I+\sigma^{-1}J_0)^{-1}\) on a second compatible four-plane outside it, where \(J_0^\dagger=-J_0\), \(J_0^2=-I\) and \(J_0\) is chirality-odd with the same charge reality. Use the graph detector which is the corresponding copy of \(\sqrt{1-\delta^2}\) times the retained plane plus \(\delta\) times the second plane. Its compressed inverse is \(cI+(\delta^2/\sigma)J_0\), where \(c=(1-\delta^2)/(1+\alpha)+\delta^2\). The exact detector Pfaffian ratio is
\[
 (1+\eta c)^2+(\eta\delta^2/\sigma)^2 .
\]
It can diverge even as the residual angle tends to zero. This is a compatible Gaussian algebra control, **not** an assertion that this particular field family occurs in the original gauge measure. The viable quantitative targets are the actual residual cofactor budgets or an energy-aligned right exit. There is no claimed bound for physical-terminal \(b\asymp N\), full Ward current matching, or a score change.

## Right-exit version: only one positive derivative for the unresolved part

Let \(T=(A+\eta E_{\rm guard})^{-1}\) be the actual stable comparison used only for the source estimate, and for the retained right source \(\nu\) let \(v=E_{\rm guard}T Q^\dagger\nu\), \(v_\perp=(I-P)v\). From the exact resolvent difference and the physical accretivity energy,
\[
 \|\Delta A_b\nu\|^2
 \le C\alpha\eta^2\,\operatorname{Re}\langle v,A^{-1}v\rangle .
\]
The harmless canonical \(c_b^{-1}\) factor is absorbed in \(C\) for \(b\ge3\). The real part of \(A^{-1}\) is positive, so its quadratic Cauchy–Schwarz splits the two true exit components. Since \(\|P A^{-1}P\|\le\alpha^{-1}\), the retained term is at most \(2\alpha^{-1}\|Pv\|^2\). For the unresolved part use the **unnormalized** compatible orbit covariance
\[
 J_{v_\perp}=\frac14\sum_{g=1,\Gamma,\mathcal J,\Gamma\mathcal J}
            |g v_\perp\rangle\langle g v_\perp|,\qquad
 {\cal D}_{v_\perp}p(A)=\left.\partial_s p(A+sJ_{v_\perp})\right|_{s=0}.
\]
Here \(\mathcal J\) denotes the actual commuting charge antiunitary, and \(\operatorname{Re}A^{-1}\) commutes with the orbit operations. The positive raw derivative therefore equals \(\frac12 p(A)\operatorname{Re}\langle v_\perp,A^{-1}v_\perp\rangle\) wherever \(p(A)>0\). It is a native polynomial at zeros. Thus
\[
 p(A)\|\Delta A_b\nu\|^2
 \le C\eta^2\|Pv\|^2 p(A)+C\alpha\eta^2 {\cal D}_{v_\perp}p(A).
\]
At \(p(A)=0\), use the vanishing original coarse-only density and positivity of the derivative, not an inverse. The guard range estimate \(\|v\|\le Cb e^{-cR}\|\nu\|\) when available makes the first term \(O(e^{-2cR})\|\nu\|^2\) in the unchanged conditional body law. The remaining error is only the *first* derivative for the actual unresolved exit. There is no inverse of a tiny exit norm, no normalized leakage surrogate and no assertion about arbitrary marked spectators on invisible kernels. A useful bound for this raw derivative still needs proof. See [the first derivative equality and sharpness for the full exit](B085_PHYSICAL_TERMINAL_ADAPTIVE_DETECTOR_FIRST_DERIVATIVE.md).

Independent scoped audit and 894 exact graph, block determinant and projection checks in the companion replay. The exact tests verify the algebra and do not model gauge-field occupancy.
