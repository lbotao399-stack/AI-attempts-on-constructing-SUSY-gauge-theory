# Relative native marked Gibbs influence through actual Wilson fields

Fix a true one-link \(SU(2)\) conditional from the original full Wilson Haar measure. With original mark \(A=\sum_j\lambda_j|F_j|\), its law is \(d\pi_h^A=e^{h\cdot q} A(q)d\mathcal H(q)/Z\). Each raw signed \(F_j\) is a genuine real polynomial function of the quaternion \(q\) of degree at most \(d\); the absolute mark is not identically zero. This applies to the bounded-degree native Pfaffian/cofactor rows, not to rational normalized readouts with poles. We bound two practical conditional influence contributions without requiring pointwise positivity of \(A\), exterior row magnitudes bounded away from zero, or an artificial exterior-independent Wilson law.

## Actual field derivative: no nodal or log loss

Write \(H=|h|\), align \(h/H\) with the real quaternion direction, and put \(Y=1-q_0\). For every fixed integer \(k\ge0\),
\[
 \mathbb E_{\pi_h^A}(Y^k)\le C_{d,k}(1+H)^{-k}.
\]
The constants are uniform in the mark coefficients, the number of marked polynomials and the positive weights. The same assertion for the unsigned Wilson law alone is not enough to prove this marked result.

Use the stereographic chart \(q(v)=(1-|v|^2,2v)/(1+|v|^2)\), \(r=(1+H)^{-1/2}\). For a row \(F\), let \(C_r(F)\) be the coefficient \(\ell^1\) norm of \(Q(r z)=(1+r^2|z|^2)^d F(q(r z))\), a polynomial of degree at most \(2d\). Under **normalized** Wilson law \(W_h\), the scaled density in \(z\) is bounded below by an absolute constant on \([-1,1]^3\): Haar stereographic density is bounded below there, \(H(1-q_0(rz))\le6\), and \(\int e^{-H Y}d\mathcal H\le C(1+H)^{-3/2}\) by the axial Haar semicircle density. Norm equivalence of fixed-degree polynomial \(L^1\) on the unit cube and coefficient norm, as in WARD_NATIVE_ABSOLUTE_MARK_POLYLOG_ACCEPTANCE, gives \(\mathbb E_{W_h}|F|\ge c_d C_r(F)\).

For \(q_0\ge0\), \(|v|^2=Y/(2-Y)\le Y\); evaluating each monomial yields \(|F(q)|\le C_r(F)(1+Y/r^2)^d\). On \(q_0<0\) the global stereographic numerator envelope gives \(|F|\le r^{-2d}C_r(F)\), which is bounded by the same expression as \(Y\ge1\). Sum the two inequalities with the original positive weights before dividing. Thus \(A/\mathbb E_{W_h}A\le C_d(1+(1+H)Y)^d\) on the whole sphere. The unmarked tilted axial \(Y\) for \(H\ge1\) is \(\Gamma(3/2,H)\) reweighted by the decreasing factor \(\sqrt{2-Y}\mathbf1_{Y\le2}\), so every increasing moment is bounded by the corresponding Gamma moment. Expand the degree-\(d\) positive bound and apply this through degree \(k+d\); for \(H<1\) use \(0\le Y\le2\). This proves the claimed mark concentration even for \(F=(1-q_0)^d\), which vanishes to maximal stereographic order at the Wilson mode.

For a differentiable actual field path \(h(t)\) and **fixed** mark \(A\), differentiation under the finite integral gives \(\partial_t\pi=\big(\dot h\cdot q-\mathbb E_{\pi}(\dot h\cdot q)\big)\pi\), with no division by marks at nodes. With parallel and transverse parts relative to \(h(t)\), use \(|q_\perp|^2\le 2Y\) and the first two moment estimates:
\[
 \|\pi^A_{h(1)}-\pi^A_{h(0)}\|_{\rm TV}
 \le C_d\int_0^1
 \left(\frac{|\dot h_\perp|}{\sqrt{1+|h|}}+
       \frac{|\dot h_\parallel|}{1+|h|}\right)dt .
\]
At zero field use the direct Euclidean estimate and any splitting. In particular a change in strength of a common large aligned staple costs order \(|\Delta H|/H\), not an \(e^{|\Delta H|}\) comparison. A simultaneous mark change can be split by a triangle inequality, or treated directly below.

## Changed mark: two-exterior Gram certificate with exact staple factors

Let \(h_*=(h_1+h_2)/2\), \(g=(h_1-h_2)/2\), \(W_*=W_{h_*}\), \(X_j=e^{g\cdot q}F_{1j}\), \(Y_j=e^{-g\cdot q}F_{2j}\). These are the two actual signed row systems at their actual exteriors. Their absolute sums \(A_X,A_Y\), each divided by its own \(z_i=\mathbb E_{W_*}A_i\), are the two conditional densities relative to \(W_*\). For any common \(c>0\) and independently chosen \(\epsilon_j\in\{-1,1\}\),
\[
 {\rm TV}\le
 \min\left(1,\frac{\sum_j\lambda_j
 \sqrt{E_{W_*}(X_j-c\epsilon_jY_j)^2}}
 {\max(L_X,cL_Y)}\right).
\]
Indeed for arbitrary nonnegative densities \(f_1,f_2\) with respective masses \(z_1,z_2\), \(\left\| f_1/z_1 - f_2/z_2 \right\|_{1}/2\le \|f_1-f_2\|_1/\max(z_1,z_2)\): normalize their difference by the larger mass and pay its absolute mass difference at most once by triangle. Apply to \(A_X,cA_Y\), use the reverse triangle for absolute values row by row, then Cauchy–Schwarz. Valid positive lower bounds \(L_X,L_Y\) for \(z_1,z_2\) are obtained by summing the rowwise maximum of \(|E X|\) and \(( (E X^2)^3/E X^4 )^{1/2}\) with their \(\lambda_j\); zero rows give zero. The latter follows from \(L^1,L^4\) interpolation to \(L^2\); in particular sign cancellation in the row mean does not invalidate normalization. No normalized row is evaluated at a node.

For fixed \(c\), the exact best signs in this displayed quadratic bound are \(\epsilon_j=\operatorname{sgn}E(X_jY_j)\) (either at zero). This only exploits the **absolute** proposal reference; the original signed readout remains \(F/A\), with no row signs modified in that observable. A common scaling of a whole mark is cancelled by \(c\). All scalar moments are exact Wilson polynomial moments with shifted staples: \(E_{W_*}X_j^s= [Z_W(h_*+sg)/Z_W(h_*)] E_{W_{h_*+sg}}F_{1j}^s\), and likewise at \(h_*-sg\) for \(Y_j\); the cross moment is exactly \(E_{W_*}(F_{1j}F_{2j})\) because the two exponential factors cancel. Rotation and finite-degree spherical moments with radial Bessel weights evaluate these quantities, retaining physical shared exteriors. In directed arithmetic replace each Gram square by an upper interval endpoint and each positive lower normalization by a lower one.

For a cheap analytic choice of \(c\), preassign positive weights \(t_j\). By another Cauchy–Schwarz, the numerator is at most \((\sum_j\lambda_j t_j)^{1/2}(a-2bc+dc^2)^{1/2}\) with \(a,b,d=\sum_j(\lambda_j/t_j)(E X_j^2,|E X_jY_j|,E Y_j^2)\). Below \(c_*=L_X/L_Y\) the denominator is constant and the stationary minimum is at \(b/d\), clipped to the interval; above \(c_*\), use the reciprocal variable \(1/c\) and minimize the quadratic \(a/c^2-2b/c+d\) on \((0,1/c_*]\). Include the endpoints as limits. Certifying any fixed positive \(c\), chosen before an interval replay, needs no exact optimization. This bound can see negligible absolute-mark influence if cofactor changes are predominantly a common vacuum rescaling, or if differing Wilson fields are closely compensated by actual signed rows; a rejection count based on worst masses has no such sensitivity.

These are pointwise, non-asymptotic influence bounds for the exact native conditional. They are compatible with the earlier Gibbs coupling and do not establish that a worst-case Dobrushin sum is below one, that the true exterior is drawn at a useful cost, or that any unrestricted signed Ward endpoint or score gate closes. The companion replays deterministic integer algebra fixtures for the relative influence inequalities and stereographic growth estimate; it does not evaluate a physical native cofactor pair.

Exact integer replay: 200,294 comparisons, including 60 exact rescaling/sign cancellations and 4,988 strict row-sign alignments.
