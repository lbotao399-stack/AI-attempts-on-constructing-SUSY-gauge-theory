# Physical overlap hard terminal-source removal, relative on the native shell

Keep the actual one-cut positive overlap estimating numerator with \(B=J^2+tP\), where \(P=Q^\dagger Q\) is the specified fixed-rank terminal selection (complete row normalization, \(r=\operatorname{rank}Q\), \(\|Q\|\le1\)), \(J=J^\dagger\) is the original compatible fixed patch contact, and \(t=\xi_b\) is the actual physical cut strength. In the running family \(t\lesssim b^{-1}\). All row matrices and original link variables stay on the same history. No statement is made for an arbitrary signed source when it lacks this positive estimating numerator. In particular do not replace the original action by a hard contact law.

Use the original overlap \(D\), normal with \(\Re D=D^\dagger D\), \(D_m=m+(1-m)D\) for analysis, \(G_m=D_m^{-1}\) for \(m>0\). Let \(E_h=1_{\{|D|\ge\eta\}}\) in the ORIGINAL field and \(E_l=1-E_h\), and write \(G_{m,h}=G_mE_h\), \(G_{m,l}=G_mE_l\). The eigenvalues \(\lambda\) of \(D\) satisfy
\[
 |m+(1-m)\lambda|^2=m^2+(1-m^2)|\lambda|^2.
\]
Therefore \(G_{m,h},G_{m,l}\) are accretive by spectral calculus and \(\|G_{m,h}\|\le 2/\eta\) for \(0<m\le1/2\), with this same fixed fieldwise split independent of \(m\). No inverse of \(D\) at a zero is used.

## Exact relative interpolation with the deep matrix kept intact

Write the actual rooted Gram map as \(T=\binom{J}{\sqrt t\,Q}\), so \(T^\dagger T=B\). Let \(L=T G_{m,l} T^\dagger\) be the full genuine deep/soft block, including its J–Q and Q–Q terms, and leave \(L\) unchanged. With \(T_s=\binom{J}{s\sqrt t\,Q}\), define
\[
 A_s=I+L+T_s G_{m,h} T_s^\dagger,\quad 0\le s\le1 .
\]
Every \(A_s\) has \(\Re A_s\succeq I\), so \(\|A_s^{-1}\|\le1\) and \(d\log|\det A_s|/ds=\Re\operatorname{Tr}(A_s^{-1}\dot A_s)\). Differentiating only the hard block gives two offdiagonal derivatives of operator norm at most \(\sqrt t\,\|J\|\|G_{m,h}\|\), each with rank at most \(r\), and a terminal diagonal derivative of norm \(2s t\|G_{m,h}\|\) with rank at most \(r\). Thus
\[
 \left|\frac d{ds}\log|\det A_s|^{1/2}\right|
 \le r\|G_{m,h}\|(\sqrt t\,\|J\|+s t).
\]
There is no deep norm, inverse, or source expectation in this bound. Sylvester's identity and the positive oriented Pfaffian convention identify the original rooted contact numerator as \(p_m|\det A_1|^{1/2}\) in the native charge units. Define the auxiliary comparison density \(p_m^{\rm keep}=p_m|\det A_0|^{1/2}\); it removes the terminal source only from hard and is NOT used as a new probability law. Then pointwise
\[
 e^{-\varepsilon}p_m^{\rm keep}\le p_m(D_m+B)\le e^{\varepsilon}p_m^{\rm keep},\qquad
 \varepsilon=(2r/\eta)(\sqrt t\,\|J\|+t/2).
\]
Notation in the middle means the original **unnormalized** oriented Pfaffian of \(C(D_m+B)\), not multiplication by a massless quotient. This shows that a fixed actual J-contact can keep its hard response; only the selected slowly transported terminal source is inexpensive to remove from hard. One must not remove it from deep, nor replace \(L\) by independent row products.

This comparison extends through all physical zeros. The true raw contact numerator is continuous as a Pfaffian polynomial. The square of \(p_m^{\rm keep}\) is the absolute value of a finite-real-parameter Laurent rational determinant times \(p_m^2\), so its finite limit exists: the two-sided relative bound to the continuous true raw numerator rules out a pole, including all exact-zero fibers. Use that nonnegative limit as the comparator at \(m=0\), before integrating; do not re-express zero sectors by a vacuum Radon quotient. This respects any positive-bare-measure zero sector.

## Conditional shell pressure and slow contact coefficients

Use any original event \(\mathcal E\) (in particular the proved action shell, an actual original cut image, or its intersection with a topological sector) and original gauge density \(d\mu_g\), with \(Z_0\) the unchanged massless vacuum. The pointwise result gives relative error \(e^\varepsilon-1\) in the two shell pressures. More generally for any actual, possibly signed bounded source test \(F(U)\),
\[
 Z_0^{-1}\big|\int_{\mathcal E}F(p_{\rm true}-p^{\rm keep})\,d\mu_g\big|
 \le (e^\varepsilon-1)Z_0^{-1}\int_{\mathcal E}|F|p^{\rm keep}\,d\mu_g
\]
with a uniform bound on \(\varepsilon\) there. This is absolute in the original shell-weighted norm for signed \(F\), not relative to its possibly canceling expectation. It does not require a conditional lower bound or a change of physical law.

Choose \(F\) to include any literal slow-marked coefficient of the original fine/coarse Gaussian contact. Its unequal-depth axial contact is \(\theta_{ij}C^{-1}Q_{j\leftarrow i}^\mathsf{T}\), \(\theta_{ij}=\frac12(1+b_i^{-1})\sqrt{b_i/b_j}\). On a fixed coarse root the \(E\)-marked coefficient has norm at most
\[
 M_E=\theta_{ij}(b_i/b_j)^2\sqrt{n_E}\prod_{e\in E}\|X_e\|
\]
by the actual rooted tree, with \(n_E\) the number of retained coarse-i roots below the deepest marked edge of a common branch, and zero for incomparable branch marks. The lifted fine rays retain their actual underlying paths. For a fixed fine–coarse distant two-edge entry at \(b_i=1\) the literal scale is \(b_j^{-5/2}\); it is not assigned exponential donor decay. Keeping this coefficient as a spectator in the last inequality gives a quantitative bound \(M_E(e^\varepsilon-1)\) times the actual comparator pressure on the SAME shell. Do not replace a true mixed term by the derivative of this bound: if differentiating in link variables, include the genuine literal donor derivatives and the actual \(Q\)- and \(N\)-product-rule contacts separately.

At \(t\lesssim b^{-1}\), \(\eta\gtrsim\beta^{-1/8}\) (the moderate rooted window), and \(b=N/32\) with fixed terminal rank, the hard terminal removal cost is \(O_r(\beta^{1/8}b^{-1/2})=o(1)\). This does not bound the residual deep pressure or make the physical full Ward contraction positive. It supplies finite physical hard-source splitting retaining signed/local operator normalization until the verified positive source norm supplier, not a score claim.
**No coefficient extraction from a whole-contact bound.** The estimate holds at actual fixed physical \(t=\xi_b\); even with positivity it cannot be divided by \(t^2\) and sent to \(t\to\infty\) to compare original quartic coefficients, since \(\varepsilon\) grows at least like \(t/\eta\). Nor does pointwise comparison of two positive real values imply a comparable signed jet at \(t=0\). Such a coefficient claim needs an exact raw source derivative argument. The slow coefficient here is the actual bounded multiplicative contact test, not a surrogate derivative of the hard stripping inequality.
