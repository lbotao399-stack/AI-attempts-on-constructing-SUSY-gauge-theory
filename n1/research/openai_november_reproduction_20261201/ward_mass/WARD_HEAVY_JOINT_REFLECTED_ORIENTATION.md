# Joint heavy Ward signs from reflected diagonal clocks and central balance

Keep the original heavy mass \(m=-1/2\), coupling \(4\log N\), signed thermal normalization, and complete clovers on both AP arcs. All physical readings are the actual gauge-integrated \(G_{\sigma,YZ}\) (not same-field products). Use the six readings in [the reflected test](WARD_HEAVY_REFLECTED_INTERPOLATION.md), and one additional **central balance inequality** involving the two full-current norms \(p_\sigma=G_{\sigma,\chi\chi}(t)\), where \(\chi=E+B\). This is not a seventh ordinary diagonal reading; a code path can either evaluate both central marks or use the corresponding independent-history contrast described below.

Let \(A_\sigma=D_\sigma(j)>0,\ j=t-1\), and use the reflected test's \(a=j+2h, b=N-j,\theta=2/(b-a)\). Let \(s_\sigma,r_\sigma,L_\sigma\) be its certified upper bounds, \(D=1-s_\sigma>0,\ K=\sqrt{1+s_\sigma^2}\), \(T=L_\sigma^\theta(r_\sigma^2)^{1-\theta}\). Define, separately in each spin,
\[
 H=2D(1-r)-(r-D)_+^2,\qquad
 J=2[Kr-r^2+(r-K/2)_+^2+T].
\]
Write \(x_\sigma,y_\sigma\) for the normalized early-minus-middle differences of the full norm and of major-minus-minor. In the early spectral space let \(u=\langle d,Xd\rangle,\ v=\|m_{\rm minor}\|^2\), \(V=v-\langle m_{\rm minor},Xm_{\rm minor}\rangle\), \(C=2\operatorname{Re}\langle(1-X)d,m_{\rm minor}\rangle\). Then
\[
 x+y=2(1-u)+C\ge H,\qquad x-y=2V+C\ge -J .
\]
For the first bound use \(C\ge-2r z\), \(z=\sqrt{1+s^2-2u}\ge D\), and minimize \((1-s^2)+z^2-2rz\) over this half-line. For the second use \(V\ge v-T\), \(C\ge-2K\sqrt v\), and minimize \(v-K\sqrt v\) over \(0\le\sqrt v\le r\). The coefficients use opposite-spin reflected log convexity only through \(T\). No unknown phase or off-diagonal positivity is assumed.

In the convention of [the folded orientation analysis](WARD_HEAVY_FOLDED_JOINT_SIGN_CERTIFICATE.md), let \(\delta=\widehat{\delta}/Z_N^2\) in vacuum-normalized units. Its original source identity is
\[
 \delta=\big[p_-A_+(x_++y_+)+p_+A_-(x_--y_-)\big]/2.
\]
Thus for \(p_->0\) and \(p_+ A_-/(p_- A_+)\le b_c\) one has \(\delta/(A_+p_-)\ge (H_+-b_cJ_-)/2\). Positivity of \(-P\) is certified separately by the \(X,Y\) formula in the reflected test. For \(b_c=5/4\), the additional constraint is a single contrast \(5A_+p_--4A_-p_+\ge0\). With a raw two-history estimator, the factors in each product must come from independent gauge histories (including the same physical normalization and both original clovers); a shared-field product would instead measure a covariance-contaminated quantity. The sufficient comparison uses a central mark for a real reason: derivative-only folded data can miss a zero-gap contribution.

## Compact error budgets and unbounded tail

At all 20 admitted cutoffs \(36\le N\le93\), use the selected \(h\) from the reflected test. Require each early minority and late majority ratio to be at most three times its compact value, and the early major balance within a factor two of its compact value. There are no lower comparator bounds on the late norms. Given the above central constraint, the directed 48-digit replay [checks](check_ward_heavy_joint_reflected_orientation.mjs) common lower margins \(0.06\) for \(-P/(A_+A_-)\) and \(0.04\) for \(\delta/(A_+p_-)\).

For \(N\ge96\), use \(h=2\), each upper minority and late ratio at most twice compact, and the actual early major balance \(A_+/A_-\in[1/3,3]\). The [earlier all-period compact envelopes](../majorana_elimination/ward_two_clock_diagonal_endpoint.md) bound the upper ratios by \(0.047148,0.066267\) in either spin. Take \(r^2=0.095\), \(s=0.365\), \(L=0.399\) and \(\theta\le1/15\). Then \(T\le0.106\) follows from \(399\cdot95^{14}<106^{15}\), in common units, and \(K<1.065,\ r<0.309\). Both positive-part penalties vanish at these tail bounds. The same replay uses exact rational inequalities to certify \(-P/(A_+A_-)>0.06\) and \(\delta/(A_+p_-)>0.013\). Unlike the older tail certificate, only upper late comparisons and the actual cross-spin balance are needed.

These are sufficient budgets for the two separate heavy signs on every admitted period. Neither the actual original interacting diagonal ratios nor the required central balance is asserted here. No conclusion about the physical bare cap or the near-pole critical trajectory transfers automatically.