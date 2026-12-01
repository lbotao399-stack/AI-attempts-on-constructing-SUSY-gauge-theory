# Separate mass covariance bounds at every fixed blocking depth

Use the actual double-kernel result and Wilson normalization in [the two-level proof](b08_second_covariance.md). Fix \(k\ge 2\) before the fine volume and coupling, take \(3^k\mid N\), and fix only the terminal gauge links \(U_k=I\). Integrate every compact link at levels \(U_0,\dots,U_{k-1}\) with the original normalized 81-path kernels at common \(g\) and \(\kappa=1\). The fermion measure includes the full first-block pin Pfaffian from \(U_0\), the thermal seam, and \(|m|\le1/5184\). The mass probe is the same transported first-block scalar \(M_x(U_0,U_1;m)\). This is a history of gauge integrations for that one fermion-block probe.

The same-sea scalar has a simple \(O_k(g^2+e^{-c_kN})\) root in the fixed mass interval for sufficiently small \(g^2+e^{-c_kN}\). The absolute sum of the mass covariance contributions resolved by the successive retained histories is \(O_k(g^4)\), with constants independent of fine volume.

## Compact history stability

In the nested forest chart put \(A_j=S_W(U_j)\), \(V_j=\sum_e V_g(U_{j+1,e},U_j)\), and \(\mathscr A=A_0+\sum_{j<k}V_j\). The compact Wilson transfer inequality gives \(A_{j+1}\le2706A_j+96V_j\). Thus \(A_j\le2706^j\mathscr A\), since \(96\le2706\) and each \(V_i\) enters its iterated inequality once. The relative staircase proof and \(S_W(E(U_{j+1}))=9A_{j+1}\) give
\[
 R_j=\sum_e\|U_{j,e}-E_e(U_{j+1})\|^2
       \le1704(2A_j+18A_{j+1}+V_j).
\]
Set \(D_j=\sum_e\|U_{j,e}-I\|^2\), with \(D_k=0\). There are 27 occurrences of a given coarse edge in its staircase, so \(D_j\le2R_j+54D_{j+1}\). Hence
\[
 \sum_{j=0}^{k-1}D_j\le C_k^{\rm geom}\mathscr A,\qquad
 C_k^{\rm geom}
 =3408\sum_{j=0}^{k-1}\sum_{\ell=j}^{k-1}
          54^{\ell-j}(2\cdot2706^\ell+18\cdot2706^{\ell+1}+1).
\]
These bounds keep all configurations. Extend each coarser gauge transformation constantly through its fine cells before applying it. This keeps the previously fixed forests and the terminal links at identity, and preserves exact gauge invariance.

The compact principal angular form is bounded below by \((\pi^2 C_k^{\rm geom})^{-1}\sum |u_e|^2\). The local squared upper bound follows from \(V_j\le4(1-q_j)\) and the finite paths. Group all the levels in their top cells. Each cell contains \(244\sum_{j=0}^{k-1}81^j\) independent nonforest three-vectors. The ranges, analytic chart near identity and incidence counts in the two-level proof depend on \(k\) but are uniform in volume. The compact Pfaffian first angle derivative vanishes at joint identity, and its uniform second derivative bound only uses \(U_0\). These are the Ruelle and finite polynomial whitening inputs from the [two-level proof](b08_second_covariance.md#2-uniform-moments-and-replica-connectivity-on-the-complete-two-level-law), with the new lower constant and per-cell dimension. The residual quadratic and long-atom exponential tails beat the polynomial costs of the good threshold at fixed \(k\), and \(g\) is chosen last. This yields the simultaneous angle moments and exponential replica connectivity with constants \(C_k,c_k>0\).

The observable derivatives in that proof only use levels 0 and 1. Applying its two-derivative estimate and summing the replica connectivity bounds gives
\[
 |\operatorname{Cov}(O_a,O_b)|\le C_k g^4e^{-c_k d(a,b)}
\]
for the same scalar and Pfaffian mass-mark families, with distance in fine units. The free estimate and seam comparison for the mean and explicit mass derivative are unchanged.

## Resolve the covariance into the retained histories

Write \(H=\partial_m\log p_m(U_0)\). Use the original retained gauge-field sigma algebras before making the forest coordinate changes. Let \(\mathcal F_j=\sigma(U_j,\dots,U_{k-1})\) be their decreasing sequence and \(\mathcal F_k\) be trivial. Set
\[
 \Delta_j X=\mathbb E[X\mid\mathcal F_j]-\mathbb E[X\mid\mathcal F_{j+1}],
 \qquad j=0,\dots,k-1.
\]
The measure, \(H\), and these history sigma algebras are invariant under translations by \(3^k\) fine sites, with the usual spin conjugation for a moved thermal seam. Let \(M_{\rm av}\) average \(M_x\) over this orbit of \(V/3^{4k}\) anchors. Each term separately obeys
\[
 \mathbb E[\Delta_j M_x\,\Delta_j H]
     =\mathbb E[\Delta_j M_{\rm av}\,\Delta_j H].
\]
Exponential summability gives \(\operatorname{Var}M_{\rm av}\le C_k g^4/V\) and \(\operatorname{Var}H\le C_k Vg^4\). The conditional differences are mutually orthogonal in \(L^2\). Their sum is the original centered variable. Applying Cauchy–Schwarz first within each increment and then across increments gives
\[
 \sum_{j=0}^{k-1}
       \left|\mathbb E[\Delta_j M_x\,\Delta_j H]\right|
 \le\left(\sum_j\|\Delta_j M_{\rm av}\|_2^2\right)^{1/2}
     \left(\sum_j\|\Delta_j H\|_2^2\right)^{1/2}
 \le C_k g^4.
\]
The signed sum is exactly \(\operatorname{Cov}(M_x,H)\). At \(k=2\) the two terms are the expected inner covariance and the covariance of the two conditional means. The full same-sea derivative is \((1+m)^{-2}+O_k(g^2+e^{-c_kN})\). Strict signs at masses of opposite signs and magnitude a sufficiently large multiple of \(g^2+e^{-c_kN}\) give the simple root. For \(g^2=K/\log N\), this applies at each fixed \(k\) and all sufficiently large compatible \(N\).

The constants depend on \(k\), including the displayed coercivity denominator. A growing-depth limit, integration of the terminal field, identification with the original thermal Ward root and a common critical physical mass domain remain open. This result carries no milestone credit.
