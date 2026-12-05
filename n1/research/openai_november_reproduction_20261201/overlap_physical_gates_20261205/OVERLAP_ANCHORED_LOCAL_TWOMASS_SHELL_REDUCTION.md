# Local two-mass contrast on the original anchored overlap shell

This is an exact reduction of the missing *local* supplier in the rooted spectral-power clip. Keep the original AP overlap \(D\), its positive root anchor \(W=J^2\) (site-diagonal scalar on the actual chosen chirality blocks), \(p_W=\mathrm{Pf}(\mathcal C[D+W])\), and the original normalized Haar integral restricted to the actual shell \(\mathcal E\). Its zero-grade pressure is \(P_0=Z_0^{-1}\int_\mathcal E p_W\,d\mu_g\). No measure is changed below and exact physical zero sectors are not excised.

## Exactly positive analytic contrast, with the kernel canceled

For \(0<m\le1/2\) let \(G_m=(m+(1-m)D)^{-1}\) on the same field and \(F_m=\Re G_m-I\). The actual GW circle gives, on an original singular slot \(s=\sigma(D)\),
\[
 F_m(s)=\frac{m(1-m)(1-s^2)}{m^2+(1-m^2)s^2},\qquad 0\le s\le1.
\]
Use a fixed \(0<\theta<1\), e.g. \(\theta=1/2\), and \(c_m=\theta(1-m)/(1-\theta m)\). Define
\[
 \mathcal B_m=\frac{F_m-c_m F_{\theta m}}{m}.
\]
This is evaluated with **both** inverses at the original gauge field and then integrated against the **same** \(p_W\), not against the two massive vacuum laws. The exact scalar multiplier is
\[
 \mathcal B_m(s)=
 \frac{(1-m)(1-\theta^2)s^2(1-s^2)}
 {[m^2+(1-m^2)s^2][\theta^2 m^2+(1-\theta^2m^2)s^2]} .
\]
It is nonnegative and zero at the exact kernel, because \(F_m(0)=m^{-1}-1\) and the coefficients were chosen to cancel it. It also vanishes at \(s=1\), where the odd inverse vanishes. Its size is comparable, with fixed numerical factors, to \(s^2(1-s^2)/(m^2+s^2)^2\) throughout the admitted real history. Consequently no pointwise spectral projection or saturation completion is needed to evaluate this local marker.

For the previous native clip \(C_{1,p}\), \(m=p^{-1/2}\le1/2\), the exact squared scalar multiplier is
\[
 |C_{1,p}|^2(s)=\frac{1-s^2}{s^2}\,[1-(1+s^2)^{-p}]^2
\]
off zero, zero at zero. The elementary bounds \(c\min(p s^2,1)\le1-(1+s^2)^{-p}\le\min(p s^2,1)\) follow from \(\log(1+s^2)\ge s^2/2\) and \(1-e^{-v}\asymp\min(v,1)\). Therefore \(|C_{1,p}|^2\asymp\mathcal B_m\) as positive operators, with no constant depending on Nyquist modes, exact kernel dimension or \(N\). The required actual normalized shell **weighted unweighted-column** budget is exactly comparable to
\[
 {\cal I}_m=Z_0^{-1}\int_\mathcal E p_W \operatorname{Tr}(W_-\,\mathcal B_m)\,d\mu_g .
\]
Here \(W_-\) is the actual opposite-chirality anchor, extended by zero on the other chirality. The comparison only uses \(K_-^{\rm reg}\preceq W_-\) in the clip upper bound; \(\mathcal I_m\) is a sufficient local test, not necessarily sharp for every rooted row and not a replacement for \(K_-^{\rm reg}\) in the exact observable.

## Raw selected scalar marking, and physical threshold test

On each field \(K_m=W_-^{1/2}\mathcal B_m W_-^{1/2}\succeq0\). It gives a bona fide undivided raw Pf source marker without dividing by a possibly vanishing bare Pf:
\[
 [z]\ \mathrm{Pf}\big((I+zK_m)^\mathsf T\mathcal C(D+W)(I+zK_m)\big)
 =p_W\operatorname{Tr}K_m
\]
in the same charge normalization, by the skew congruence rule \(\mathrm{Pf}(R^\mathsf T A R)=\det R\,\mathrm{Pf}(A)\). This representation gives an orientation-correct positive scalar rooted mark even at original massless zero fields; it is not an assertion that a new mass-deformed gauge measure or local Ward term equals this congruence. The fieldwise algebra retains the original anchor and physical zero saturation in \(p_W\), while only the operator marker vanishes on zero directions.

In the weighted-column clip proof, choose \(p\asymp b^2\log b\) so the literal residual for \(s\ge c/b\) is suppressed by \(b^{-A}\) after increasing the constant in \(p\). A sufficient bound to control the undressed Q clip down to this physical threshold is
\[
 {\cal I}_m\le C P_0 b^{1-\delta}(\log b)^L,\qquad m=p^{-1/2},
\]
for fixed \(\delta>0,L<\infty\). To see this at the actual shell, inside spatial radius \(C\sqrt p\log b\) apply Cauchy to the unweighted column square using the local contrast above; the lattice volume factor is at most \(Cp^2(\log b)^4\). The bounded definite overlap weighted-column tail covers the complementary radius with a negligible error after choosing its constant. The actual root row contributes \(b^{-4}\) in the squared cost, and physical \(t\asymp b^{-1}\) makes it \(O(b^{-\delta}{\rm polylog}\,b)P_0\). This is a one-scale nonnegative rooted scalar test; no assertion is made that \(P_0\) itself is bounded. The contact on exact-null dressing of \(V_+\) still needs its separate controlled matrix moment.

For comparison: if one wants a uniform cumulative spectral local criterion, \(F_m-(m^{-1}-1)P_{\ker D}\), not the two-mass contrast alone, detects **all** nonzero \(s\le m\) with lower weight \(c/m\). With the same raw shell law, its weighted trace \(O(P_0 m^\delta)\) is equivalent to weighted mass \(O(P_0 m^{1+\delta})\) across all those thresholds, for \(0<\delta<1\): dyadic upper shells have factors \(2^{j(\delta-1)}\). The two-mass contrast is better adapted to the clip because it suppresses ultrasoft nonzeros with exactly the same power as the actual clip and eliminates the explicit kernel projector.

## What the known global count cannot prove

An exact algebraic obstruction is the normal overlap test block
\[
 G_a=\begin{pmatrix}I&aI\\-aI&I\end{pmatrix},\qquad D_a=G_a^{-1},
\]
where each \(I\) is one quaternionic line, \(\Gamma=\mathrm{diag}(I,-I)\), and both singular values are \((1+a^2)^{-1/2}\) with four complex slots total. Anchor this fixed local block with \(W=wI\), \(w>0\) constant. Compare two abstract configurations with \(a=0\) and \(a\asymp 1/m\), equally weighted before the Pfaffian, and any common compatible complement. The soft block has bare Pf \((1+a^2)^{-1}\), so its probability under the bare vacuum is suppressed like \(a^{-2}\), and its bulk count is only \(4/V\). But \(p_W\ge w^2\) on that block and the actual anchored local \(\operatorname{Tr}(W_-\mathcal B_m)\) is order \(m^{-2}\). Thus no formal use of positivity, quaternionic symmetry and a global moderate count gives the local bound. This is an abstract overlap algebra fixture, **not** a native Wilson-gauge counterexample. It also does not rule out a direct two-root Q–anchor propagation bound: a localized soft mode can be heavily weighted at the anchor yet poorly captured by the broad Q. The unresolved step is precisely anti-concentration (or actual rooted propagation instead) on the original marked shell. No score conclusion.