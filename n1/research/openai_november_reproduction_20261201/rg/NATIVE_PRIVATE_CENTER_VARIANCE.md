# Private center elimination for the full translated signed source rows

This is an exact coarse integration and a bound on the fluctuations **removed** by it. It applies to the original fixed negative mass interval of [regular reference Ward moments](../majorana_elimination/regular_reference_ward_moments.md), \(m=-d\), \(0<d_0\le d\le1/2592\), with \(\beta=4\log N\), \(t=N/3\ge12\). It retains both centered derivative clocks, the AP seam, the undivided physical cofactor, and both independent histories. Constants can depend on \(d_0\). It is not a bound on total Monte Carlo variance, the signed partition ratio, or the Ward sign.

## Exact signed projection

Fix the adjoint links and freeze the fundamental center signs except for a set \(I\) of private links with disjoint incident plaquette families. Under the positive regular reference \(\nu_*\) of the cited note, the signs \(\epsilon_e\) for \(e\in I\) are conditionally independent with mean \(\tanh b_e\) for the original staple field \(b_e\). Every source-free Pfaffian, the regular reference determinant, and the saturated cofactor matrix depend only on the adjoint links. Each individual fundamental clover leaf is its reference vector times its center plaquette product. The conditional expectation of the physical normalized signed source kernel is consequently **exact**, by replacing each odd private sign by \(\tanh b_e\), and each even power by one, before summing the rows. The marginal law of the frozen variables remains that of the original reference. In particular this integrates out the private signs in the original signed partition and pairings, not in a new bare-reference model.

## A stronger normalized bound for the discarded private-sign component

For a one-history raw row \(w\) after space and time translation averaging as in the donor, write its contribution at a single lag \(\ell\in\{t-1,t,t+1\}\) as
\[
 w_\ell=\frac1N\sum_h r_h^T M_{h,h+\ell}s_{h+\ell}.
\]
Use periodic time indices with the donor's transported AP signs. The two rows have site amplitudes \(O(N^{-3/2})\), uniform \(\ell^2\) norms \(O(1)\), and neighboring-link spatial/temporal extent bounded by the clovers. At fixed adjoints the rectangular restriction of the **complete** matrix \(M\) is center independent. In the donor's notation, the full matrix is
\[
 M=\frac{p}{|p_*|}A_*^{-1}
  +\frac{p_*}{|p_*|\operatorname{Pf}(-B^{-1})}
           (A_*^{-1})^T JQJ^TA_*^{-1},\qquad Q=\operatorname{Pf}(K)K^{-1},
\]
read by polynomial continuation when \(K\) is singular. In the second term the transpose on the left is that of \(J^TA_*^{-1}r^T\), and \(Q\) already has the original Grassmann ordering. In particular the norm of \(Q\) is at most one, and signs or phases outside this matrix do not affect the estimates. No physical Pfaffian is divided out.

For a single private sign flip let \(\delta_e r_h\) denote its effect on a source. At each \(h\), this is supported on a bounded number of row entries near \(e\), each with magnitude \(\le C N^{-3/2}\). Conversely each row entry can be incident to only a bounded number of such link changes. Hence for any **fixed** vector \(v\) on the source slice,
\[
 \sum_{e\in I}|\delta_er_h^T v|^2\le C N^{-3}\|v\|^2,
\]
and likewise for \(s_h\). No simultaneous flip can reach the two sources in any one summand because their cyclic separation is at least \(t-1\) and each clover spans at most neighboring time slices. Thus the mixed source increment vanishes for that flip and lag, and the vector tested by each varied row is evaluated at the same unflipped configuration for all \(e\). Each fixed link affects only \(O(1)\) translations \(h\) at the lag. Cauchy--Schwarz over this bounded number and then the preceding incidence inequality give
\[
 \sum_{e\in I}|\delta_e w_\ell|^2
 \le C N^{-5}\sum_h \left(
       \|M_{h,h+\ell}s_{h+\ell}\|^2+
       \|M_{h,h+\ell}^{T}r_h\|^2\right).
\]
All finite spin components and both derivative clocks are handled by finite Cauchy--Schwarz with constant factors; this is not a bound on one clover surrogate.

The regular part is off-diagonal between the macroscopic separated slices, so its two norms are \(O_{d_0}(e^{-a_{d_0}(t-1)})\). For the singular part the unrestricted operator norm of \((A_*^{-1})^TJQ\) and its transposed counterpart is bounded by \(C_{d_0}\). The remaining leakage is \(J^TA_*^{-1}s_{h+\ell}\), respectively \(J^TA_*^{-1}r_h\). The donor's exponential slice sum gives the average over \(h\) of its squared norm \(\le C_{d_0}|S|/V\), with \(S\) the active sites and \(V=N^4\). Transposition of the regular antisymmetric inverse replaces \(A_*^{-1}\) by \(-A_*^{-1}\) and preserves all norms, including in complex components. Uniformly in every center assignment,
\[
 \sum_{e\in I}|\delta_e w|^2\le C_{d_0}N^{-4}B,\qquad
 B=e^{-a_{d_0}(t-1)}+|S|/V .
\]
For the private conditional Efron--Stein inequality, resampling a sign either leaves the kernel unchanged or gives its specified flip. Therefore
\[
  {\rm Var}_{I}\bigl(w\mid{\cal F}\bigr)\le C_{d_0}N^{-4}B,\qquad
  \|w-\mathbb E_{\nu_*}[w\mid{\cal F}]\|_{L^2(\nu_*)}^2
       \le C_{d_0}N^{-4}\beta^{-2}.
\]
Here \({\cal F}\) is the frozen adjoint and spectator-center information. The last inequality uses the donor's active fraction moment, not independence under the signed Wilson theory.

For an ordered determinant or numerator \(D=w_1v_2-w_2v_1\) on two complete independent histories, apply the same private resampling on each history. The other-history rows are uniformly bounded by \(C_{d_0}B_2\), respectively \(C_{d_0}B_1\), by the undivided source estimate. Hence
\[
 \operatorname{Var}_{I_1,I_2}(D\mid{\cal F}_1,{\cal F}_2)
 \le C_{d_0}N^{-4}(B_1 B_2^2+B_1^2B_2),\qquad
 \|D-\mathbb E[D\mid{\cal F}_1,{\cal F}_2]\|_2
 \le C_{d_0}N^{-2}\beta^{-3}.
\]
Reversing histories, or averaging their two orders, obeys the same estimates. The proof does not equate the remainder's norm with the variance of the retained estimator. The latter may contain a leading contribution from the adjoints or frozen center signs. The exact mean is still \(P/Z_*^2\) or \(\hat\delta/Z_*^2\); comparing to the actual signed scale requires an independent floor, and no sign has followed. The fixed-\(d_0\) regular resolvent constants do not establish stability near the tuned logarithmic mass.

Replay checks the incidence inequality, exact weighted-sign projection, and sharp \(1/V\) conditional variance in an independent translated sparse matrix example. The example is algebraic, not a Wilson field assertion.

