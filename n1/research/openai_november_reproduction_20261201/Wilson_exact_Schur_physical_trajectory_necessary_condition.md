# A physical weighted-resolvent condition on exact same-history Wilson trajectories

This is a necessary condition for nonzero original separated clover–gluino current on the actual fully compact same-bond or sufficiently spaced-array gauge chart, at the prescribed \(\beta_N=4\log N\) and \(m_N=-b/\beta_N+O(1/N)\), \(b>0\). It is not a no-go for the unrestricted Wilson gauge configurations. No approximated Gaussian density, bare replacement for a generated source, or extra bare wave knob is used.

The same-chart heavy-to-log-pole theorem already bounds the true weighted propagator by \(C\mu^{-2}\) for \(\mu=\min(|m|,1/2)\). Here sharpen this to the physically mass-scale bound \(C/\mu\), then use exact source-carrying Schur algebra to bound all small canonically lifted local counterterms at once.

## Sharpening the full weighted inverse, not just the cavity compression

Use the original temporal weight \(W=e^{\lambda d(t,S)}\) with \(\lambda=\mu/16384\); for a common mass interval use a lower bound \(\mu_*\le\mu\) throughout and \(\lambda=\mu_*/16384\). Below write \(\mu\) for this common lower bound. Put \(A=WG_0W^{-1}\), so \(\|A\|\le2/\mu\), and use the genuine directed bond representation \(D_U=D_0+XB_UY\). The prior proof gives \(\|Y A X\|<.4991\) even on the full spaced array, with \(\|B_U\|\le2\).

For a single bond \(a\), spatial Fourier normalization gives, for any endpoint driving vector \(\xi\),
\[
 \| A X_a\xi\|^2
  =N^{-3}\sum_p \|A_p X_{a,p}\xi\|^2
  \le 4 \langle s_p^{-2}\rangle\,\|\xi\|^2
  <8\|\xi\|^2.
\]
Each endpoint spin map is an isometry (or contraction after time selection), and all phases are kept. The same proof for \(A^\dagger\) and \(Y_a^\dagger\) gives \(\|Y_a A\|^2<8\). The estimate is not \(\|A\|\|X_a\|\): using Parseval at this step is essential to the right bare-mass scale.

For an array consider the positive Gram blocks \(X_a^\dagger A^\dagger A X_b\) and \(Y_a AA^\dagger Y_b^\dagger\). Their diagonal bound is still 8. The auxiliary spatial weight \(V=\exp(\tau d_{\rm sp}(\cdot,\operatorname{supp} b))\), \(\tau=\mu/24\), commutes with \(W\); either sign of the spatial weight gives \(\|V^{\pm1}A V^{\mp1}\|\le3/\mu\) from the exact combined free hopping bound. The adjoint hence obeys the same estimate, so the product bound between spatial endpoint sets is \(9\mu^{-2}e^{-\tau(jR-1)}\) at shell \(j\). The packed shell count and \(\sum_{j\ge1}(j+1)^3 2^{-(j-1)}=102\) give both off-diagonal Gram row/column sums below \(10^7\mu^{-2} e^{-\tau R}\le1/(1000\mu)\) under the actual spacing \(R\ge(24/\mu)\log(10^{10}/\mu)\). The auxiliary weight is only a kernel estimate; it is not included in the physical current. Thus
\[
 \|AX\|\,\|YA\|\le 8+\frac{1}{1000\mu}\le\frac{4.001}{\mu}.
\]
For one bond the same bound holds through the diagonal estimate alone. The exact full compact weighted Woodbury identity now gives
\[
 \left\| WG_UW^{-1}\right\|
 \le \frac2\mu+\|AX\|\,
       \frac{2}{1-2(.4991)}\,\|YA\|
 \le \frac{10^4}{\mu}.
\]
This holds all masses covered by the prior full positive-Pfaffian chart, both AP arcs, every supported configuration, and a common mass segment with fixed spacings. No additional typicality hypothesis is introduced.

## Exact Schur/source bookkeeping and canonical pullback of a local correction

After a fixed sequence of exact charge-compatible eliminations with an orthogonal splitting, identify the resulting retained fermionic space as a canonical orthogonal projection \(P\) of the original fields, or transport it back by the exact canonical isometry to that space. In a finite Gaussian Majorana chart the associated Schur complement \(S\) of the eliminated invertible block is exact. For ordinary inverse notation (with fixed charge conjugation restored at physical sources),
\[
 S^{-1}=P D_U^{-1}P^\dagger,\quad
 j_R^{\rm right}=j_R-D_{RE}D_{EE}^{-1}j_E,\quad
 j_R^{\rm left}=\tilde j_R-\tilde j_E D_{EE}^{-1}D_{ER}.
\]
The exact source-source contraction is the induced complement contact \(\tilde j_E D_{EE}^{-1}j_E\) plus \(j_R^{\rm left} S^{-1}j_R^{\rm right}\). In particular exact blocking can generate long coarse source legs, but their sum cannot turn an exponentially small original kernel into a nonzero physical one. A single term on a coarse representation is not this sum. The complete vacuum Pfaffian factor also factorizes by the exact determinant-one elimination congruence in the skew representation; no reduced law substitutes for it.

If one really changes only the quadratic retained block by \(\Delta_R\) while preserving all original sources and the eliminated block, the unique corresponding finite quadratic modification in this canonical splitting is \(D_U\mapsto D_U+\Delta_f\), \(\Delta_f=P^\dagger\Delta_RP\). This assertion is exact: the other three block matrix entries stay fixed and the new Schur complement is precisely \(S+\Delta_R\). It applies after any exact depth with the chosen canonical projection. For nested orthonormal retained spaces, altering several levels can be expressed as the sum of their individual canonically lifted block modifications if no other action or elimination data is changed; the bound below applies directly to the net exact physical lift, avoiding any dependence on how bookkeeping distributes coefficients over shells. With a noncanonical rescaling the norm to check is on the actual physical lift, not the naive coarse diagonal coefficient. Likewise a change to the eliminated block, projection, retained embedding or total interaction is not covered by treating it as a diagonal coefficient.

## Necessary trajectory condition

Use \(\Delta^\lambda_f=W\Delta_fW^{-1}\), which equals \(\Delta_f\) for exact time-diagonal local corrections. Let \(L_U^\lambda=W G_U W^{-1}\). The genuine perturbed physical propagator is
\[
 W(D_U+\Delta_f)^{-1}W^{-1}
   = (I+L_U^\lambda\Delta_f^\lambda)^{-1} L_U^\lambda .
\]
If uniformly on the chart \(\|\Delta_f^\lambda\|\le\mu/(2\cdot10^4)\), the right side is at most \(2\cdot10^4/\mu\). Reality and continuous original Pfaffian orientation are preserved for real physical Majorana corrections if they are connected to zero by this bound: every intermediate operator remains invertible. A gauge-only local counterterm that changes the positive vacuum weights but leaves the chart/Dirac operator unchanged cannot undo a pointwise bound either, regardless of its density.

For source and sink supported at clock distance \(d_N\ge cN\) with actual same-mark norms bounded by \(C N^a\) including normalization, the exact same-history full expectation is then bounded by \(C N^{2a}\mu^{-1}e^{-\mu d_N/16384}\). It vanishes faster than all powers at the required log-pole mass. In particular \(o(|m_N|)\) time-local quadratic counterterms suffice neither individually nor in net physical lift: a chart-preserving successful trajectory may not satisfy the displayed bound for all large \(N\). A coarse counterterm of range \(\ell\) is assessed through its actual weighted physical norm: for example, an orthogonal same-time-slab block lift supported in disjoint slabs of span \(\ell\) costs at most \(e^{\lambda\ell}\|\Delta_f\|\) (shift the center of \(W\) by a scalar within each block). Arbitrary time-nonlocal generated kernels cannot be assumed to have this cost or a small bare-size weighted norm.

More invariantly, suppose an actual same-chart retuned theory has a positive/full conditional normalization at the prescribed \(m_N,\beta_N\), and the original same-mark expected contraction has absolute value \(\ge c_0>0\) after the stipulated polynomial normalization. Let \(d\nu_{N,\Delta}\) denote its exact normalized law, positive/full by hypothesis. The physical lift must satisfy, at those \(N\),
\[
 \int\|(I+L_U^\lambda\Delta_f^\lambda)^{-1}\|\,
      d\nu_{N,\Delta}(U)
 \ \ge\ C_0\,\mu N^{-2a}\exp(\mu d_N/16384).
\]
This follows from the exact physical weighted identity and source-sink separation after bound on \(L_U^\lambda\), not from any ratio of separately suppressed rows. It allows nonuniform fields and makes precise the missing spectral amplification on this chart. In particular, if the weighted preconditioned defect stays at norm \(\le1-N^{-K}\) on the entire support for any fixed \(K\), the same nonzero current is still impossible. This does not infer a pole on every typical field, a second bare counterterm in the unrestricted theory, or a particular mobility edge. A successful alternate route can leave the sparse chart, use a coherent interacting band or a nonlocal effect with large weighted amplification, or truly move the effective physical mass-scale spectrum. Merely changing a paper coordinate, matching scalar ratios of vanishing sources, or retaining only diagonal local counterterms smaller than the bare log-pole scale cannot give the desired current on this actual chart.

The Majorana factorization uses a splitting into full skew site/spin/color pairs (or its exact charge-conjugation-compatible canonical image), so the eliminated skew block is even-dimensional. The fixed-gauge algebra and ensuing full gauge expectation do not assume the gauge-integrated coarse action remains quadratic. The quadratic lift test addresses only propositions that add a quadratic retained correction with the original eliminated action fixed; a generated higher Grassmann-degree interaction must not be replaced by that tested ansatz.

The exact verifier `check_Wilson_exact_Schur_physical_trajectory_necessary_condition.mjs` passed 8,595 modular and rational checks, zero singular skips, including both transported source legs and contact, full skew Pfaffian factorization before and after correction, exact canonical physical lift and weighted inverse after retuning, and rational Gram/inverse constants.
Independent audit: the weighted Gram bounds, exact original source contacts and physical lift were reviewed. General soft or nonlinear block maps are not automatically an orthogonal splitting.