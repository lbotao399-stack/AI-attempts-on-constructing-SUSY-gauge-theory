# Fixed StepData coarse field: signed denominator and all-degree source bound

A conditional bridge from the original finite C14/#161 sign comparison to the actual W5 coarse likelihood; it does not claim a physical conditional margin or a W5 Hit estimate. Inputs are the [historical StepData predictor/tag readback](hit_prediction_historical_readback.md), [same-action original sign bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fe3a95ba380e4e41a9bc63ec133606887c303193/n1/research/shaoyang-verified-evidence-20261126/C14/c14_finite_average_sign_mass_reflection.md), and [#156 original ratio Eq. (23)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L423-L447).

## Why the unconditioned transfer comparison is not automatically a conditional one

Fix a real coarse \(V\). The actual tagged density uses \(\mathrm{likelihood}(U,t)\,\mathrm{noise}(\mathrm{prediction}(U,t),V)\). Historical Block.lean 36–51 reads endpoint patch frames and connector transport, and multiplies site and bond class masses; the patch radius is \((J+3)L\), potentially covering multiple fine time slices. The tag-summed \(K(U,V)\) is positive. But the original thermal trace comparison uses a particular positive single-step transfer with Gauss-law restriction and a common congruence. Positive \(K(U,V)\) multiplying the Haar integrand does not by itself prove that the modified history weight admits that positive time factorization or that it preserves the original transfer inequality. No such factorization appears in these sources. This is not a proof that conditioning breaks positivity for any specific physical \(V\); it is a missing premise for importing the original comparison. If the actual conditional input \(b\) is already pointwise positive with positive integral as assumed by a9013875, the signed issue below is unnecessary for that input, but must not be used to declare a different physical Pfaffian measure positive.

## Exact sign-oscillation bridge retaining the original law

Write \(b(U)=w(U)P_-(U)\) when using the same original regulator, negative mass and gauge action as the C14 bridge. Let \(Z=\int b\,dU>0\), \(Z_{\rm abs}=\int |b|\,dU\), and \(s=Z/Z_{\rm abs}\). For the actual conditional density define
\[
 Z_V=\int b K(U,V)\,dU,\quad Z_{\rm abs,V}=\int |b|K(U,V)\,dU.
\]
If \(0<m\le K(U,V)\le M\) under the original contour, bounding separately the actual positive and negative masses gives
\[
 Z_V\ \ge\ \frac{Z_{\rm abs}}2\big[(m+M)s-(M-m)\big].
\]
Thus \(s>\tanh(\tfrac12\log(M/m))\) is sufficient. This is the best universal signed-denominator lower bound from only \(s,m,M\), since it is attained by the extremal assignment of \(m\) on the positive and \(M\) on the negative stratum. That assignment need not be realized by StepData. In fact the conditional average sign has the sharper ratio lower bound
\[
 s_V=\frac{Z_V}{Z_{\rm abs,V}}
 \ \ge\
 \frac{m(1+s)-M(1-s)}{m(1+s)+M(1-s)} .
\]
This follows because \((P-N)/(P+N)\) is increasing in \(P\ge0\) and decreasing in \(N\ge0\) and the respective masses satisfy \(P\ge mZ_{\rm abs}(1+s)/2,\ N\le MZ_{\rm abs}(1-s)/2\).

The original normalized tags sum to one, and each real SU(2) price lies in \([0,2]\). At a fixed finite volume this gives \(M/m\le e^{2\beta\,\mathrm{penalty}\,n_c}\), where \(n_c\) is the number of coarse bonds (the common noise normalizer cancels). Combining this with the original transfer lower bound \(s\ge[(1-\delta)/(1+\delta)]^{6V_{\rm fine}}\) is formally valid and can be very weak; it is not asserted to prove \(Z_V>0\) at any supplied admitted choice.

A more useful local variant requires just one actual signed coarse-base margin. If \(s_{V_0}>0\) has been certified on the original conditional law, vary the *real* coarse field to \(V\) without changing \(b\), predictor or tags. The pointwise Eq. (23) ratio inside each tag is between \(e^{-g},e^g\) with
\[
 g=\beta\,\mathrm{penalty}\sum_b\|V_b-(V_0)_b\|_{\mathrm{op}} .
\]
Positive tag weights imply the same bound on \(K(U,V)/K(U,V_0)\). Hence \(s_{V_0}>\tanh g\) ensures positivity of the new actual denominator and gives the preceding ratio lower bound with \(m=e^{-g},M=e^g\). This is local in the changed coarse directions and bypasses a whole-volume kernel-ratio deficit, but a certified \(s_{V_0}\) is not supplied by the geometry.

## Finding a positive coarse base in an independently admitted set

StepData normalization is in the *coarse output variable*: for every fixed fine \(U\), each tag-conditional product noise integrates to one in \(V\) by Haar translation, and the original tag likelihoods sum to one. Consequently \(\int K(U,V)\,dV=1\). Absolute integrability permits Fubini for both \(b\) and \(|b|\), giving \(\int Z_V\,dV=Z\) and \(\int Z_{\rm abs,V}\,dV=Z_{\rm abs}\). In particular, with \(d\mu_{\rm c}(V)=Z_{\rm abs,V}\,dV/Z_{\rm abs}\), the exact original sign is
\[
 s=\int s_V\,d\mu_{\rm c}(V).
\]
There is no unweighted Haar average in this statement. At finite volume \(Z_{\rm abs,V}>0\) whenever the original absolute mass is nonzero, because the real StepData kernel is strictly positive.

For a measurable independently admitted real coarse set \(A\), let \(q=\mu_{\rm c}(A^c)\). If \(q<s\), then
\[
 \mathbb E_{\mu_{\rm c}}[s_V\mid A]\ge m_A:=\frac{s-q}{1-q}>0
\]
since \(s_V\le1\) on \(A^c\). Thus there is an admitted base with \(s_{V_0}\ge m_A\) (equivalently a positive-measure set at or above that threshold; if equality holds almost everywhere on \(A\), those points suffice). The bound is sharp from only \(s,q\): assigning sign \(1\) on \(A^c\) and \(m_A\) on \(A\) attains it. More practically, for any threshold \(t<m_A\), \(t<1\), the admitted conditional measure of \(\{s_V>t\}\) is at least \((m_A-t)/(1-t)\), by bounding values above the threshold by 1. If \(q\ge s\) global positivity alone does not certify a positive base in \(A\).

If only certified bounds \(s\ge s_{\min}\), \(q\le q_{\max}<s_{\min}\) are known, use \(m_A\ge(s_{\min}-q_{\max})/(1-q_{\max})\), since the ratio is decreasing in \(q\) for \(s\le1\). To turn existence into a **usable chart**, choose \(V_0\) in an admission region with an independently certified open margin, or formulate \(A\) itself as such a region. Positivity then extends for changes satisfying both the chart-margin requirements and \(g<\operatorname{arctanh}(m_A)\) by the previous same-kernel comparison (for \(m_A=1\) there is no finite \(g\) constraint from the sign). A measurable admitted set alone need not contain a usable neighborhood. The true missing practical input is a bound on *excluded absolute mass* \(q\) under this same regulator/action/StepData/source history, or a directly certified \(V_0\); neither a Haar fraction nor a geometric admission predicate supplies it. The existence proof does not locate a particular numerical base or certify the subsequent marked Hit tests.

## One original denominator admits all-degree coefficient inversion

At a certified real base with \(Z_V>0\) put \(T=Z_{\rm abs,V}/Z_V\). The real normalized **signed** joint tag law has total variation \(T\), since tag weights and noise are nonnegative and the sign comes only from \(b(U)\). For complex auxiliary ordered marks, use the original per-tag ratio \(R(z)\) of Eq. (23). On positive radii \(r_i\), let \(\|F\|_{\mathbf r}\) be the nonnegative coefficient sum \(\sum_\alpha\|F_\alpha\|\,\mathbf r^\alpha\) in the original coefficient algebra. Put \(\tau_b=\sum_i r_i\|\mathrm{colorMat}(A_{i,b})\|\) and \(L=\beta\,\mathrm{penalty}\sum_b(e^{\tau_b}-1)\). Matrix exponential products and the trace inequality give, coefficientwise after absolute values, \(\|\log R\|_{\mathbf r}\le L\) and \(\|R-1\|_{\mathbf r}\le e^L-1\). Use finite marked directions with the actual support/regularity where defined; this is not a new infinite-direction radius.

The same-law denominator \(D(z)=E_V^{\rm tag}R(z)\) has \(D(0)=1\), and
\[
 \|D-1\|_{\mathbf r}\le T(e^L-1)=\eta.
\]
If \(\eta<1\), the coefficient algebra gives \(D^{-1}=\sum_{n\ge0}[-(D-1)]^n\) with norm at most \(1/(1-\eta)\), and \(\|\log D\|_{\mathbf r}\le-\log(1-\eta)\). For a genuine physical source factor \(F\) with a verified complete norm, keeping its \(h,\rho\) and the same original signed law gives
\[
 \left\|\frac{E_V^{\rm tag}[R F]}{D}\right\|_{\mathbf r}
 \le \frac{e^L}{1-\eta}\int \|F(U,t)\|_{\mathbf r}\,d|P_V^{\rm tag}|(U,t).
\]
Here \(F\) must carry all its actual contact and restoration factors; nothing is dropped into a redefined denominator. This is a scalar-source-normalizer bound valid at all coefficient degrees when the hypotheses hold. It supplies neither spatial rooted sums nor original label prices for a C15 handoff.

**First physical gate:** provide a real \(V_0\) and an independently certified same-action signed conditional mass ratio \(s_{V_0}\) (or a real time-factorization deriving it, or an admitted absolute-mass certificate as above plus a verified open-margin base), then test the actual allowed ordered mark radii against \(\eta<1\). To close C15 one still needs the actual source-stable original label identity and complete priced coefficients/supports including the complement. No such physical evidence is produced here.
