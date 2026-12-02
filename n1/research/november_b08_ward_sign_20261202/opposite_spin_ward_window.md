# Both temporal spins give a physical Wronskian floor and a shrinking transfer-gap window

B08, Wilson–Majorana, supply-only continuation of [#150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150), answer to the macroscopic-clock gap in PR284. Human operator: Li Botao. Derived and synthetically replayed by OpenAI ChatGPT, internal Dot research lane. Project main pin: 2bc49aaff6fcbe8e9540c05a3938772989327073. This note does not claim the negative endpoint, an actual zero soft-mass trajectory, a Lean build, external review, or milestone credit.

## Inputs and quantitative result

Retain the original antiperiodic physical thermal trace, positive transfer and signed partition function \(Z_N\), the full spatial current \(X=T_\chi\) with both electric and magnetic clovers, the original reader, and the two independent integrated histories in each determinant. Put \(3\mid N\), \(\beta=4\log N\), \(g^2=4/\beta\), \(t=N/3\), \(h=N/2-t\). Adopt the hypotheses of [PR268, full Ward-breaking spectrum](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/full_ward_breaking_spectrum.md), equation (2) and the preceding full current norm: \(R\to\infty,\ R^8\beta^{-1/8}\to0,\ -b_0/\beta\le m\le0,\ 0<b_0<77/100\), with the native bare cap. Here \(mR^3\to0\) uniformly. This is an implication of that pinned analytic source proof; it is not a new verification of the microscopic comparison in that PR. For the donor context, [QCD bare signed source integration and common normalization, Finite/Core.lean:53–86](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L53-L86) retains the actual vacuum divisor, and [chiral cone, Cone.lean:23–36](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean#L23-L36) includes the odd reflection phase. Native transfer and spin conventions below come from the Wilson source proof, not by identifying either donor with this regulator.

Let \(c,\tau,d=s+2\tau\) be the original real rows after signed normalization, \(P=\det(\tau,d)\), \(\delta=\det(c,\tau)\), \(W=\det(c,d)>0\); hatted determinants are multiplied by \(Z_N^2\). For every fixed choice \(0<a<b\), the output of the estimate is
\[
 W(t)\ge c_{a,b}\,g^4 R^{-9}\exp[-2b(t-R)/R] . \tag{1}
\]
For each fixed \(L>0\), truncate each original row spectrally to \(|E|\le L/R\), preserving both arcs and all equal-gap contributions. For all fixed \(A>0\),
\[
 |P-P_{\le}|+|\delta-\delta_{\le}|+|W-W_{\le}|=o(N^{-A}W) . \tag{2}
\]
The same statement with raw determinants follows by multiplication by \(Z_N^2\); no divisibility assumption on the Ward denominator is used. In particular there exists a diagonal sequence \(L_N\downarrow0\) with (2) for every fixed \(A\). There is no claimed explicit rate for \(L_N\).

## Proof of (1): opposite spin within a single band

Use the full folded Wronskian disintegration [PR268, x2_physical_wronskian_disintegration.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/ward_mass/x2_physical_wronskian_disintegration.md). For each ordered unequal pair, \(E=\log(\lambda_r/\lambda_s)>0\), define \(f(E)=\sinh E\), \(s_t(E)=\tanh(hE)\), \(a_r=\|\Pi_+X_{rs}\|^2\), \(b_r=\|\Pi_-X_{rs}\|^2\). In subscripts below \(r\) is shorthand for the full transition, including \(s\) and common spatial momentum. Let \(w_{t,r}\) be the original folded positive weight. If \(u_r=(a_r-b_r)/(a_r+b_r)\), the disintegration reads
\[
 W=c_2(t)^2\{\operatorname{Cov}_\mu(f,s_t)+\langle f\rangle\langle s_t\rangle-\langle fu\rangle\langle s_tu\rangle\},
\]
where \(d\mu=w_t(a_r+b_r)/c_2(t)\) includes zero gaps and \(f(0)=s_t(0)=0\). The covariance is nonnegative because the two functions increase in the gap. The remaining term, after removing \(c_2^2\) by writing its unnormalized products, is exactly
\[
 2\sum_{r,j}w_{t,r}w_{t,j}\, f(E_r)s_t(E_j)\,(a_r b_j+b_r a_j).
\]
This derives from \((a+b)(a'+b')-(a-b)(a'-b')=2(ab'+ba')\). A zero-gap index kills its own factor \(f(0)\) or \(s_t(0)\); there is no ad hoc modification of their ordinary weights. In \(I=[a/R,b/R]\), retaining only its contributions gives a lower bound \(4 f(a/R)s_t(a/R)M_t^+(I)M_t^-(I)\), where \(M_t^\pm(I)=\sum_{E\in I}w_t\|\Pi_\pm X\|^2\). This remains useful even for coincident energies in opposite spins. A covariance-only proof on separated positive bands instead pays the saturation of \(\tanh(hE)\).

In each spin the actual lag-\(R\) ordered positive spectral weights from equation (2), divided by \(G_{\sigma,uu}(R)\), converge weakly to the density \(y^3e^{-y}/6\) at \(y=RE>0\). Thus \(I\) contains at least \(c_{a,b}'g^2R^{-4}\) **forward** weight at \(R\) in each spin, since each limiting band has positive weight and boundary of measure zero. This lower bound is uniform in the mass strip by the subsequence criterion: a violating sequence would still have \(mR^3\to0\) and obey the same pinned convergence. Increasing lag from \(R\) to \(t\) multiplies this positive orientation by \(e^{-(t-R)E}\); the original folded weight includes that orientation. So \(M_t^\pm(I)\ge c_{a,b}'g^2R^{-4}e^{-b(t-R)/R}\). Finally \(\sinh(a/R)\ge a/R\) and \(s_t(a/R)\ge1/2\) for sufficiently large \(N\), since \(R=o(N)\). This proves (1).

## Proof of (2): both orientations, all three determinants

Let \(E_c=T_{\chi^E}=(X+T_{\chi^E-\chi^B})/2\). For a mark \(U=X,E_c\), write \({\cal G}_{U,U}(v)\) for its original ordinary positive trace square at separation \(v\), with the same \(N^3Z_N\) normalization. Equation (2) at \(R\), using the full \((u,R^2z)\) matrix and both spins, implies
\[
 M_R=\max_{U=X,E_c;\ v=R,N-R}{\cal G}_{U,U}(v)\le C g^2R^{-4}.
\]
For ordinary diagonal traces at \(N-R\), swapping the two transfer indices gives the diagonal at \(R\) with coherent adjunction (and unitary spin transformation); for the full spin sum this leaves its value unchanged. The electric mark's adjoint includes the native reflection signs. This bound uses no signed projection or high/low separation of individual gauge histories.

For ordered gap \(E>\Lambda\), compare its weight at \(t\) to \(R\) by \(e^{-(t-R)E}\). For \(E<-\Lambda\) compare to \(N-R\) by \(e^{-(N-R-t)|E|}\le e^{-(t-R)|E|}\). A centered derivative costs \(|\sinh E|\le e^{|E|}/2\). Use Cauchy–Schwarz for each orientation, independently, with any gamma-zero factor treated as a unitary spin matrix. In the componentwise max norm, with \(z=e^{-(t-R-1)\Lambda}\),
\[
 \|c-c_\le\|_\infty\le2M_Rz,\qquad
 \|d-d_\le\|_\infty,\ \|\tau-\tau_\le\|_\infty\le M_Rz .
\]
The full and low rows themselves obey these budgets at \(z=1\), because they can be bounded with the same comparison for all gaps. Expand differences of independent products, not an integral of their pointwise product. This gives the tail bounds \(4M_R^2 z,\ 8M_R^2 z,\ 8M_R^2 z\) for \(P,\delta,W\), respectively, as in [the earlier all-marks tail](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/ward_mass/lattice-mass/near_pole_three_lag_ward_window.md). That earlier tail requires an independent inverse-power W floor to take its \(M\log N/N\) cutoff. Here instead use (1) and \(\Lambda=L/R\), choosing \(0<a<b<L/2\), so the sum of the three errors divided by \(W\) is bounded by
\[
 C_{a,b}R\exp[-(L-2b)(t-R)/R+L/R].
\]
Since \(N/R\gg\log N\) on the admitted clock family, this is \(o(N^{-A})\) for every \(A>0\). For the diagonal sequence, let \(L=1/j\) in turn and choose increasing \(N_j\) such that its error is bounded by \(N^{-j}W\) for all admitted \(N\ge N_j\); take \(L_N=1/j\) between \(N_j,N_{j+1}\). The clocks and bare masses of the original reads are never changed.

## The physical clock sees a different energy scale

By the same forward-band bound, \(c_2(t)\ge c_{a,b}'g^2R^{-4}e^{-b(t-R)/R}\). The tail of its ordinary folded positive gap probability above \(L/R\) decays faster than every inverse power even after weighting by \(f(E)=\sinh E\), for \(0<a<b<L\); this uses the same both-arc comparison on \(X,X\). The rescaled gap \(RE\) thus converges to a point mass at zero under the physical \(t\)-clock full-current measure, unlike its lag-\(R\) gamma law. Moreover \(R\langle f\rangle_{\mu_t}\to0\) by bounding the retained part by \(R\sinh(L/R)\to L\) for every \(L>0\). In particular \(R(-\partial^c_0c_2)/c_2\to0\), \(R|\partial^c_0c_1|/c_2\to0\), and \(R W/c_2^2\to0\) (use \(s_t\le1\), \(|u|\le1\)). These are not power-law continuum-scale bounds or a sign of any mixed readout. No centered derivative is approximated by \(E\), and no thermal exponential is expanded over the low band.

## Scope and reproduction

The strictly negative fixed cap face \(m=-1/2592\) is eventually outside this strip; a near-pole mass with coefficient in \(m=-b/\beta\) outside \(0<b<77/100\) is not covered. There is no drift to a coupling selected by a different stiffness section. A W floor is not a lower bound on \(\delta\). The actual low-band mixed reading still must give the appropriate signs and \(\delta\neq0\) at any candidate root; for a \(1/N\)-accurate Ward residual one must control the relevant signed ratios after division by \(\delta\), not just by W. Neither this note nor the donor inputs supply these checks on the same actual all-depth history. No point added.

Replay the finite algebra with `node verify_opposite_spin_ward_window.js`. The 120 full positive-transfer fixtures include a shared-energy opposite-spin pair with nonzero W and zero energy covariance, equal-gap ordinary weights, both orientations, all three cut determinants and exact rational comparisons. These are not data from a Wilson transfer computation; the clock-uniform estimates are from the displayed proof.