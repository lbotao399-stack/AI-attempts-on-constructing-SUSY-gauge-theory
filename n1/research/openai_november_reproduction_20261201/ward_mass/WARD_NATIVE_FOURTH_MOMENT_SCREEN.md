# Sharp fourth-moment screening for half-staple acceptance

Keep the native half-staple conditional sampler, original oriented polynomial row \(p\), certified bound \(S\ge\|p\|_\infty\), and exact normalized Wilson tilt. For \(S>0\) put \(X=(p/S)^2\), \(a=E X\), \(b=E X^2\); \(a^2\le b\le a\). These are precisely the moments already used for the earlier lower acceptance certificate. For \(0<a<1\) the sharp interval over probability laws of \(X\) with this information is
\[
 \frac{a^{3/2}}{\sqrt b}\ \le\ E\sqrt X\ \le\
 \frac{a+s}{1+s},\qquad
 s=\sqrt{\frac{a-b}{1-a}}.
\]
For \(a=0,1\) it is a point. If \(b=a\), \(X\) is supported on \(0,1\) and both bounds equal \(a\). If \(b=a^2\), \(X=a\) almost surely. A zero row contributes exactly zero.

For the lower bound let \(c=b/a\). The polynomial \(3x/(2\sqrt c)-x^2/(2c^{3/2})\) is a minorant of \(\sqrt x\), since with \(t=\sqrt x\) the residual is \(t(t/\sqrt c-1)^2(t/\sqrt c+2)/2\). Its expectation gives the lower bound, attained by the law supported on \(0,c\) with mass \(a^2/b\) at \(c\). For the upper bound when \(s>0\), take the quadratic \(Q\) interpolating \(\sqrt x\) at \(s^2,1\) and its derivative at \(s^2\). The polynomial identity
\[
 Q(t^2)-t=\frac{(t-s)^2(1-t)(t+1+2s)}{2s(1+s)^2}
\]
proves majorization. The law supported on \(s^2,1\), with weight \((1-a)/(1-s^2)\) at \(s^2\), has the two specified moments; hence its mean absolute value gives \(E Q(X)\) and attains the upper bound. These extremizers certify sharpness of the information bound, not realizability by the particular Wilson polynomial.

For outward moment intervals, clamp \(a_-,a_+,b_-,b_+\) to \([0,1]\); use \(a_-^{3/2}/\sqrt{b_+}\) as lower bound (zero if \(a_-=0\)). An upper bound for \(0<a_+<1\) is the formula at \(a_+\) and \(b_*=\max(b_-,a_+^2)\) if \(b_-\le a_+\). The upper formula before the \(a_+^2\) clamp increases in \(a\) and decreases in \(b\), because \((a-b)/(1-a)\) has these monotonicities. If the clamp is active, use Jensen directly: the formula at \(b_*=a_+^2\) equals \(\sqrt{a_+}\). If \(b_->a_+\), the moment bounds are inconsistent. Use 1 when \(a_+=1\). Endpoints and directed square roots require no higher polynomial degree. When converting to the absolute integral, use the actual positive factor \(S Z(H)\) and the original proposal denominator, taking an outward interval if those also have certified uncertainty.

A decision threshold can be tested without evaluating the radicals for exact rational moments. For \(q\in[0,1]\), an upper bound strictly below \(q<1\) follows exactly when \(q>a\) and \((q-a)^2(1-a)>(1-q)^2(a-b)\) (for \(0<a<1\)); a lower bound strictly above \(q\) follows exactly when \(a^3>b q^2\). Thus with exact moments, no transcendental evaluation is needed for a row-level decision. Sum row intervals with the original positive weights; only if the resulting acceptance interval straddles the decision threshold refine it with the earlier Chebyshev method. For the Haar test \(p=q_1^2-q_2^2,S=1\), the actual \(a=1/6,b=3/40\) certify \(0.248<E|p|<0.375\); the upper bound beats \(\sqrt{1/6}\).

The same bound can reduce a one-copy shell hinge query to exact first, second and fourth moments. Under the true normalized capacity law, write \(z=\kappa-h\): \(E(z_+)=(E z+E|z|)/2\). Bound the absolute term from the second and fourth moments and its certified sup norm. If projecting \(h=E_{\rho_0}[v\cdot f\mid Y]\) is expensive, first apply conditional Jensen to \(E[(\kappa-v\cdot f)_+\mid Y]\), valid when the capacity weight is nonnegative and \(Y\)-measurable. The residual presented to the bound is then the unprojected original complete tape direction. This use is a conservative hinge upper, not a claim of sharpness with a specified signed mean. No ambient mixing, numerical native acceptance or score credit follows.
