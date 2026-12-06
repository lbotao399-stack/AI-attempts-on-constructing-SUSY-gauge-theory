# B08.5: two-link PV contrast separates a connected resolvent from the ordered four-pin return

This combines the original square-root mixed heatbath criterion with the PV endpoint contraction. All four gauge corners are actual admitted histories on one conditional heatbath cube. No Pfaffian is read outside the shell; the separate corner-crossing budget still applies.

Let \(M_{ab}=D_{ab}+W_{ab}\), \(G_{ab}=(M_{ab}+\delta I)^{-1}\), \(T_{ab}=I-\delta G_{ab}\) for \(a,b\in\{0,1\}\), with fixed positive hard regulator \(\delta\) and the true Majorana reality/transpose conventions. Set \(L_b=M_{1b}-M_{0b}\), \(Y_a=M_{a1}-M_{a0}\), \(\Delta M=L_1-L_0\), and use the mixed difference \(\Delta T=T_{11}-T_{10}-T_{01}+T_{00}\). Exact ordered endpoint resolvent identities give
\[
 \Delta T=\delta G_{00}\big[\,\Delta M-Y_0G_{01}L_1-L_0G_{10}Y_1\,\big]G_{11}.
\]
To verify, subtract \(\delta G_{00}L_0G_{10}\) from \(\delta G_{01}L_1G_{11}\) and telescope three factors in this exact order. In the true Wilson kernel the increments in two distinct link variables add, so its mixed resolvent change contains only two ordered two-pin returns (take \(M\) to be the Wilson kernel and repeat the same inverse identity). The literal overlap \(\Delta D\) is their signed \(\Gamma/(2\pi)\) imaginary-axis resolvent integral. Any native \(\Delta W\) remains explicit.

If each \(W\)-increment is supported within a fixed distance of its own link and \(\Delta W=0\), with bounded local response, these connected two-pin terms are exponentially small in spatial-temporal distance between changed links, with fixed hard \(\delta\) and a donor collar gap. Indeed the gapped finite-range Wilson resolvents have weighted bounds by conjugation with \(e^{\mu\,\mathrm{dist}}\); the middle resolvent between disjoint fixed pin sets therefore gives \(Ce^{-c\,\mathrm{dist}}\), and the imaginary-axis norm factors at large frequency make the two-pin integral convergent. The same weighted argument applies to \(G_{ab}\) since \(D_{ab}\) has uniformly summable exponential tails and \(W_{ab}\) is then local with uniformly bounded norm. Here one expands each single \(D\) variation through its own exact Wilson-link pins, so multiplication by \(L_b\) and \(Y_a\) is not assumed site-local. The endpoint rank and localization give a cutoff-independent trace-norm factor. This is only a connected return estimate, with canonical source locality and admissibility kept as explicit hypotheses.

Do not infer a small full Pfaffian contrast from \(\Delta T\). Use the real bilinear interpolation
\[
 T(s,t)=(1-s)(1-t)T_{00}+s(1-t)T_{10}+(1-s)tT_{01}+stT_{11}
\]
on the square. Convexity keeps it firmly accretive and Majorana compatible throughout, but it is not a synthetic gauge history or a new law. Its positive oriented Pfaffian \(r(s,t)=\mathrm{Pf}(C T(s,t))/\mathrm{Pf}(C)\) has the exact second-contrast identity
\[
 \Delta r=\frac{1}{\mathrm{Pf}(C)}\int_0^1\!\!\int_0^1
   \left\{D\mathrm{Pf}(CT)[C\Delta T]
        +D^2\mathrm{Pf}(CT)[C\partial_s T,C\partial_t T]\right\}\,ds\,dt .
\]
The second term is an **ordered four-pin complement**, not a derivative of the connected two-pin return alone. Pfaffian differentiation is polynomial, so this remains true when any interpolated block is singular. In the two-block example \(CT=\operatorname{diag}(a(s)J_2,b(t)J_2)\) with positive scalars in \([0,1]\), \(\Delta T=0\) but \(\Delta r=(a_1-a_0)(b_1-b_0)\). Positive square roots still have generically nonzero mixed contrast. For literal \(\sqrt{a\,r}\) with anchor \(a\), the actual anchor mixed variation and scalar square-root cross terms must likewise be paid, not dropped. The reduction identifies what can be bounded from link separation and what requires a genuine normalized mixed physical pressure. No log-scale Dirichlet or milestone result follows.
