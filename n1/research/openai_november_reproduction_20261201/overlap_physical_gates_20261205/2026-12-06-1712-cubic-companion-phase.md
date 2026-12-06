# B08.5: a cubic-window companion bridge for the original k=2 phase

Keep the exact \(k=2\) filtered Pfaffian \(P_{\mu,2}\), actual histories, real signed mark \(J\), and nonnegative common mark \(b=|J|\), as in the three-positive-mass phase fit. Let \(a_i\in[0,1]\) be the physical squared singular values per skew pair, \(t=\mu^2\le1/2\), \(q_i=t/a_i\) (infinite through a zero mode). Let \(L\) be the same three-real-mass log Pf observable, so
\[
\phi-L=\tfrac12\sum_i[d(q_i)-d(t)],\qquad
d'(q)=\frac{10q^2}{(1+q^2)(1+q)(1+2q)(1+3q)}.
\]
Set \(g_3(q)=q^3/(1+q^3)\). On \([0,1]\), \(d'/g_3'\le10/3\) since \((1+q^2)(1+q)(1+2q)(1+3q)-(1+q^3)^2=6q+12q^2+10q^3+11q^4+6q^5-q^6\ge0\). For \(q\ge1\), \(g_3(q)-g_3(t)\ge7/18\) while \(d(q)\le d(\infty)=\pi/2-\log(16/3^{3/2})<1\). In particular \(16/3^{3/2}>3\), \(\log3>1\), and \(\pi/2<2\). Thus
\[
0\le \phi-L\le \tfrac53\,\widehat Q_{\mu,3},\qquad
\widehat Q_{\mu,3}=\sum_i[g_3(q_i)-g_3(t)].
\]
There is no history-dependent rephase. Keeping a cubic window instead of a square window is important in four dimensions.

Define the *companion observable* \(\widehat P_{\mu,3}=P_{\mu,3}/(1+\mu^6)^{n/6}\) without changing the expectation \(\mathbb E_\nu\) under \(\nu\propto bP_{\mu,2}\). The derivative \(\partial_{\log\mu}\log\widehat P_{\mu,3}=\widehat Q_{\mu,3}\). For \(r=\mu^6\) and \(u\ge r\) a count summand at \(u\) is at least \((1+r)/(1+u)\) times its value at \(r\), and at most \(u/r\) times it: compare \(r(1-a_i^3)/[(a_i^3+r)(1+r)]\). Hence for any fixed \(\lambda>1\),
\[
c_\lambda \widehat Q_{\mu,3}
\le \log \frac{\widehat P_{\lambda\mu,3}}{\widehat P_{\mu,3}}
\le \frac{\lambda^6-1}{6}\widehat Q_{\mu,3},
\qquad
c_\lambda=\log\lambda\,\frac{1+\mu^6}{1+\lambda^6\mu^6}.
\]
All ratios are formed on the same gauge history; no independent tilts are substituted. Thus \(S_b=\mathbb E_\nu(\widehat P_{\lambda\mu,3}/\widehat P_{\mu,3})\) controls \(\mathbb E_\nu \widehat Q_{\mu,3}^2\le2(S_b-1)/c_\lambda^2\). If \(B_\pm=\mathbb E_\nu e^{\pm L}\), \(\operatorname{Var}_\nu L\le B_+B_--1\). The same signed-mark real-part error from the three-mass argument with deterministic phase \(\theta_0=\mathbb E_\nu L\) is then at most
\[
\frac{Z_{b,\mu,2}}2
\left[\sqrt{B_+B_--1}+\frac5{3c_\lambda}\sqrt{2(S_b-1)}\right]^2 .
\]
Neither \(S_b\) nor the bridge variance is presumed small on the actual interacting measure. The inequality follows from \(1-\cos x\le x^2/2\) and does not divide by the signed mark.

**Native flat benchmark.** At identity AP or any flat commuting toron, choose representatives \(p=2\pi(\boldsymbol n+\theta)/N\) for each adjoint color in \([-\pi,\pi]^4\); the native overlap has \(a(p)=|D_m|^2\ge h(p)\ge c_0 |p|^2\), uniformly over flat twists and \(|m|\le1\). One can use \(h\ge W/16\) for \(W=\sum(1-\cos p_\mu)\) and \(W\ge2|p|^2/\pi^2\). Thus at \(\mu=c/N\), if each twist has distance at least \(\kappa>0\) modulo the integer lattice,
\[
\widehat Q_{\mu,3}\le C_\kappa c^6 \sum_{\|\boldsymbol n\|\ge 1}(1+\|\boldsymbol n\|)^{-6}+C_\kappa c^6=O_\kappa(c^6),
\]
uniformly in \(N\). The companion ratio is between \(1\) and \(\exp(C_{\kappa,\lambda}c^6)\). Even allowing arbitrary flat torons one only incurs \(O(1+c^6)\), treating finitely many near-zero momenta with the trivial bound 1. This has no borderline ultraviolet logarithm. On the actual massless exact charged AP resonance (two charged colors times four spin components), there are exactly four skew zero pairs, which give \(\widehat Q_{\mu,3}\ge4/(1+\mu^6)\), and a companion ratio at least \(\lambda^4[(1+\mu^6)/(1+\lambda^6\mu^6)]^{2/3}\). Thus smallness at small \(c\) cannot be uniform even through all exact flat histories. Native signed and ambient pressure estimates remain open.
