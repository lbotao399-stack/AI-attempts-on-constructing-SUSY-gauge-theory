# Strict stiffness dependence of the fixed-terminal October mass

Fix an October history of depth \(k\ge2\), with scale factor \(L=3^k\) and identity terminal gauge links. Multiply every October gauge noise penalty coefficient by the same auxiliary stiffness \(\rho>0\). Keep the bare Wilson action, the predictors and their tag probabilities, and all W5 fermion penalties unchanged. Each noise kernel keeps its own Haar normalizer. Write \(\alpha_k(\rho)\) for the leading positive scalar mass shift in [PR 194][mass]. The scalar root in that result is
\[
m_{\mathrm{sc}}(\rho;g,N)=-\alpha_k(\rho)g^2+
 O_{k,\rho}(g^3+e^{-c_{k,\rho}N}).
\]

For every positive compact stiffness interval \(J\) there is \(c_{k,J}>0\) such that
\[
 \alpha_k(\rho_1)-\alpha_k(\rho_2)
 \ge c_{k,J}(\rho_2-\rho_1),\qquad \rho_1<\rho_2,\quad \rho_1,\rho_2\in J .
 \tag{1}
\]
In addition, \(\alpha_k(\rho)\) is continuous, diverges at order \(\rho^{-1}\) as \(\rho\downarrow0\), and decreases to a strictly positive finite limit \(\alpha_{k,\infty}\) as \(\rho\uparrow\infty\). The calculation uses the smooth predictors of the actual October conditional law. The pinned physical thermal Ward functional is independent of \(\rho\) after the normalized histories have been fully integrated. Consequently any given physical Ward mass trajectory on \(g^2=K_0/\log N\), \(K_0>0\), can agree with this family of scalar roots to \(o(g^2)\) at at most one fixed stiffness. Identifying a matching stiffness requires an independent physical Ward trajectory.

## The actual Hessian and the scalar energy

Use the periodic spin reference for \(\alpha_k\), as in [PR 194][mass]. Denote by \(X\) the real space of integrated nonforest angle histories. Extend each angle \(u_j\) in \(u\in X\) by zero on its forest, with \(u_k=0\). Let \(A_j\) be the derivative at identity of the actual smooth best October link prediction, as a map on full real Pauli angle arrays before this zero extension. That smooth prediction is unique and independent of all tags near identity by the [tagged gauge proof][tags]. Write \(d_j\) for the directed plaquette curl at level \(j\).

Let \(w_j>0\) be the square root of the unscaled level-\(j\) noise Hessian coefficient in principal Pauli angles. For example, a noise action coefficient \(b_j/g^2\) multiplying \(\operatorname{price}(U_{j+1,e}Q_j^{\rm g}(U_j)_e^{-1})\) gives \(w_j=\sqrt{b_j}/2\), since \(\operatorname{price}(\exp(iu\cdot\sigma/2))=|u|^2/8+O(|u|^4)\). Define
\[
 (Du)_j=w_j(u_{j+1}-A_j u_j).
\]
At the pinned identity history every smooth defect vanishes. The Haar normalizers and the common smooth tag weights add no angle Hessian. The actual gauge-only Hessian of the exponent after extracting \(g^{-2}\) is therefore
\[
 H_\rho=H_{\rm W}+\rho D^T D,\qquad
 H_{\rm W}=\frac{b_{\rm W}}4d_0^T d_0 ,
 \tag{2}
\]
where \(b_{\rm W}/g^2\) is the bare Wilson plaquette coefficient and \(d_0\) on \(X\) acts only on \(u_0\). The [fixed-depth gauge stability estimate][history] bounds \(H_\rho\) above and below by fixed positive multiples of \(I\), uniformly in large volume and \(\rho\in J\). Equivalently one can use the lower bound at the smallest stiffness and the upper bound at the largest stiffness, since \(D^TD\) is positive.

Let \(B\) be the real symmetric matrix such that \(u^TBu\) is the sum over twelve orthonormal constant spin-color vectors of the quadratic Taylor terms of the fixed-history Schur energy in [PR 194, equations (2)–(3)][mass]. It is independent of \(\rho\) because the fermion map and the stationary identity history are independent of \(\rho\). Those equations and the adjoint color cross-product identity give
\[
 B\succeq c_k d_0^Td_0 .
 \tag{3}
\]
For example \(\sum_q\|J(b)q\|^2=8|b|^2\), summing over four spin and three adjoint color indices with the Pauli convention of PR 194. Its equation (3) then gives \(c_k=L^{-4}/6\). With \(V_k=(N/L)^4\), the same Gaussian contraction as in [PR 193][correction] and [PR 194][mass] yields the periodic finite-volume coefficient and its exact derivative,
\[
 \alpha_{k,N}(\rho)=\frac{\operatorname{Tr}(BH_\rho^{-1})}{12V_k},
 \qquad
 -\alpha'_{k,N}(\rho)=
 \frac{\|B^{1/2}H_\rho^{-1}D^T\|_{\rm F}^2}{12V_k}.
 \tag{4}
\]
It remains to show that the numerator detects a positive density of transverse directions. A uniform slope requires an extensive lower bound for this norm.

## A transverse direction survives the full prediction history

For a vector of residuals \(f=(f_0,\ldots,f_{k-1})\) in the full link codomains of \(D\), set
\[
 Rf=d_k\sum_{j=0}^{k-1} A_{k-1}\cdots A_{j+1}\,w_j^{-1} f_j,
 \qquad
 Z=RD=-d_k A_{k-1}\cdots A_0\,u_0 .
 \tag{5}
\]
The last equality is exact by telescoping and \(u_k=0\). The empty product is the identity on terminal links. Every \(A_j\) is finite range, has bounded matrix entries at the fixed patch size, and commutes with translations by cells on its scale. In terminal cell units \(R\) thus has uniform row and column bounds and \(\|R\|\le C_k\).

The derivative of the covariant prediction maps a fine gradient of site angles to the coarse gradient of their restrictions to the cell roots. This follows by differentiating the exact two-endpoint gauge transformation at the identity. It applies locally upon extending the gauge parameter from any finite patch containing the supports. For an output row of \(Z\), place all its fine links in a fixed rectangular box on the cover. A fine array with all face curls zero in that box is a gradient there, by coordinate path integration and elementary plaquette exchanges. After iterating the prediction covariance, its terminal curl in that row vanishes. The row therefore factors through the fine curls in the box. Finite-dimensional linear algebra on that fixed box and bounded overlap of the row boxes give
\[
 \|Zu\|\le C_k\|d_0u_0\|,
 \qquad B\succeq c'_k Z^TZ .
 \tag{6}
\]

An affine cochain gives an exact nonzero test of a row of \(Z\). First use all fine links on the cover. A constant link angle in direction \(\mu\) is the gradient of an affine site angle on every relevant patch. Under \(A_j\) its direction is unchanged and its angle is multiplied by three from the spacing of the roots. For distinct \(\mu,\nu\) and a fixed unit color vector \(v\), set \(u_{0,\mu}(x)=x_\nu v\), with the other components zero. A translation by \(LX\) changes this fine cochain by a constant \(LX_\nu v\) in direction \(\mu\). Terminal translation covariance then gives
\[
 (A_{k-1}\cdots A_0u_0)_\eta(X)
 = (A_{k-1}\cdots A_0u_0)_\eta(0)
     +\mathbf1_{\eta=\mu} L^2 X_\nu v .
\]
Thus the \((\nu,\mu)\) terminal plaquette curl at the anchor is exactly \(L^2v\), up to the chosen orientation. Only finitely many entries of the affine test array are used.

An infinitesimal fine forest gauge choice changes \(u_0\) by the gradient of site angles vanishing at every first-level root. It sets every fine forest angle to zero by following the tree from its root, and it leaves \(A_0u_0\) unchanged by prediction covariance. On the finite row support, the norm of this forest-fixed affine array is bounded by a constant \(M_k\) depending only on the cover radius, the forest lengths and the number of fine links in the row box. The row thus has squared norm at least \(b_k=L^4/M_k^2>0\) on the actual domain \(X\). For every sufficiently large torus its coefficients agree with the same finite row template up to indexing. Terminal translations give one such row per terminal cell.

## A volume-independent stiffness slope

Let \(\Lambda_{k,J}\) be an upper spectral bound for \(H_\rho\). By (5),
\[
 (ZH_\rho^{-1}D^T)R^T=ZH_\rho^{-1}Z^T
       \succeq \Lambda_{k,J}^{-1}ZZ^T .
\]
Each of the \(V_k\) translated output rows gives a diagonal entry of \(ZH_\rho^{-1}Z^T\) at least \(b_k/\Lambda_{k,J}\). The Frobenius norm of the matrix dominates the Euclidean norm of those diagonal entries. Hence (6) implies
\[
 \|B^{1/2}H_\rho^{-1}D^T\|_{\rm F}^2
 \ge c'_k\|ZH_\rho^{-1}D^T\|_{\rm F}^2
 \ge \frac{c'_k b_k^2}{\|R\|^2\Lambda_{k,J}^2}\,V_k.
 \tag{7}
\]
Equations (4) and (7) give \(-\alpha'_{k,N}\ge c_{k,J}\) uniformly on \(J\). Integrate between two fixed stiffnesses and pass to the pointwise thermodynamic limits of [PR 194][mass]. This proves (1) without interchanging a derivative and the limit. The same proof of PR 194 moves the spin seam away from the anchor and gives the exponentially small leading-coefficient difference. The actual thermal conditional roots therefore satisfy
\[
 \frac{m_{\mathrm{sc}}(\rho_2;g,N)-m_{\mathrm{sc}}(\rho_1;g,N)}{g^2}
 \longrightarrow \alpha_k(\rho_1)-\alpha_k(\rho_2)
 \ge c_{k,J}(\rho_2-\rho_1)
\]
on \(g^2=K_0/\log N\).

## The range of the scalar shift

For \(0<\rho_1\le\rho_2\), equation (2) also gives \(H_{\rho_1}\preceq H_{\rho_2}\preceq(\rho_2/\rho_1)H_{\rho_1}\). Taking inverse contractions in (4) and then the coefficient limits yields
\[
 (\rho_1/\rho_2)\alpha_k(\rho_1)\le \alpha_k(\rho_2)\le\alpha_k(\rho_1).
 \tag{8}
\]
This proves continuity and the \(C_k/\rho\) upper bound for \(0<\rho\le1\).

Let \(P_0\) be the orthogonal projection in \(X\) onto \(\ker d_0\). In the variational formula \(v^TH_\rho^{-1}v=\sup_u(2v^T u-u^TH_\rho u)\), restrict \(u\) to \(\ker d_0\). The penalty on that space is bounded by \(\rho\|D\|^2\|u\|^2\). It follows that \(H_\rho^{-1}\succeq(\rho\|D\|^2)^{-1}P_0\).

For a lower bound on \(\operatorname{Tr}(BP_0)\), choose a terminal cell \(X_*\) and a unit color angle \(v_*\). Let the fine site angle \(\theta\) be \(v_*\) throughout that cell and zero outside it. Choose the direction \(h\in X\) with \(h_0=\nabla\theta\) and all \(h_j=0\) for \(j>0\). Its fine curl vanishes, and its fine forest angles vanish because each forest lies inside a terminal cell. The fine angle perturbation is supported on the boundary links of \(X_*\). Every fermionic pin path is internal to a terminal cell on its scale, so each \(Q_j'(I;h)\) is zero in this direction.

For a constant external spin-color vector \(q\), use the differentiated Schur solution from [PR 194][mass]. Put \(p_j=x'_{j+1}-Q_j(I)x'_j\) with \(x'_k=0\), and \(z=x'_0+L^{-2}J(\theta)q\) with the fine gradient convention of the Schur energy. The quadratic term in the energy is exactly \(\tfrac12\|\nabla z\|^2+\sum_j a_j\|p_j\|^2\). Iterating the pin relations and using their operator norms one gives
\[
 L^2\|\bar x'_0\|_2
   =\|Q_{k-1}(I)\cdots Q_0(I)x'_0\|_2
   \le\sum_j\|p_j\|_2 ,
 \tag{9}
\]
where \(\bar x'_0\) denotes the array of fine arithmetic means on terminal cells. For a neighbor \(Y_*\) of \(X_*\), bounded-length coordinate paths in their union give \(\|\bar z(X_*)-\bar z(Y_*)\|\le C_k\|\nabla z\|_2\). Taking the difference of the cell means of \(z-x'_0\) and using (9) yields
\[
 L^{-2}\|J(v_*)q\|\le
 C_k \left(\tfrac12\|\nabla z\|_2^2+\sum_j a_j\|p_j\|_2^2\right)^{1/2}.
\]
At least one basis vector \(q\) has \(J(v_*)q\ne0\). Thus \(h^TBh\ge c_k>0\) independently of volume, and \(\|h\|^2\) is a fixed number of fine boundary links. A set of at least \(V_k/9\) mutually nonadjacent terminal cells exists by greedy selection on the eight-neighbor graph. Their fine boundary link supports are disjoint, so normalizing these directions gives an orthonormal set in \(\ker d_0\). Hence \(\operatorname{Tr}(BP_0)\ge c'_kV_k\) and \(\alpha_k(\rho)\ge c''_k/\rho\).

For an estimate at the opposite endpoint, put \(P_{\mathrm{s}}=P_{\ker D}\). Restricting the same variational formula to \(\ker D\) gives \(H_\rho^{-1}\succeq \|H_{\rm W}\|^{-1} P_{\mathrm{s}}\) for all \(\rho>0\). Let \(V_0=N^4\). The finite geometry yields
\[
 \operatorname{Tr}(d_0^Td_0)=18(3+1/81)V_0,\quad
 \|d_0^Td_0\|\le24,\quad
 \operatorname{rank}(I-P_{\mathrm{s}})
 \le 12\sum_{j=1}^k V_j\le 3V_0/20 .
 \tag{10}
\]
For the trace there are \((3+1/81)V_0\) nonforest fine links, each with three color components and six plaquette incidences. The operator norm follows by applying the four-entry Cauchy–Schwarz inequality in each plaquette and summing the same six incidences. The rank bound counts every three-color residual row at each level and uses \(V_j=81^{-j}V_0\). These give \(\operatorname{Tr}(d_0^Td_0P_{\mathrm{s}})\ge50V_0\). Equations (2)–(4) now yield
\[
 \alpha_k(\rho)\ge \frac{25}{216 b_{\rm W}}>0
 \qquad(\rho>0),
\]
since \(V_k=L^{-4}V_0\) and \(\|H_{\rm W}\|\le6b_{\rm W}\). By strict monotonicity and continuity, the exact range of \(\alpha_k\) is \((\alpha_{k,\infty},\infty)\).

## Why the physical thermal functional stays fixed

For every nonzero \(\rho\), each exact joined October kernel has integral one in its output links and tags. The noise integral is invariant under translation by the predictor, and the tag probabilities sum to one in their original order. Independently, each W5 Majorana kernel has Berezin integral one in its output variables. Starting at the final layer, integrate successively through all auxiliary output variables and tags. For any original fine observable or its undivided source coefficient, the integral is then the original compact Haar–Berezin integral. In particular this holds for each of the six bare Ward amplitudes with the complete clovers and thermal spin seam, and for the normalization. Thus the physical determinants \(P=Z_N^2(s_2\tau_1-s_1\tau_2)\) and \(\widehat\delta=Z_N^2(c_1\tau_2-c_2\tau_1)\) are individually independent of \(\rho\), in the notation of the [pinned physical Ward construction][ward]. This follows at every finite \(N,m,g\), including when the ratio is undefined. It uses the terminal integration, while the scalar roots compared above come from the law with identity terminal gauge links and external terminal fermions.

If a single chosen physical trajectory were \(o(g^2)\)-close to the two scalar roots at distinct fixed stiffnesses, their difference would be \(o(g^2)\), contrary to (1). The argument supplies a quantitative obstruction to identifying the conditional scalar coefficient with the physical Ward coefficient by an auxiliary-kernel-independent identity. If an independent thermal Ward proof supplies a trajectory \(m_{\rm W}=-\beta_{\rm W}g^2+o(g^2)\) with a finite constant \(\beta_{\rm W}\), a fixed October stiffness can reproduce its leading scalar coefficient exactly when \(\beta_{\rm W}>\alpha_{k,\infty}\). Equation (1) gives uniqueness whenever that inequality holds.

## Review and scope

Wilson–Majorana B08 under [Issue 119][issue] and [Stage 45][stage]. Main base 1393f147044ca7e3357b55e805cbdd4beca172c6 with PRs 189, 193 and 194 pinned. Human operator liukn-thp. OpenAI Codex analyzed the exact history response. A separate OpenAI Codex agent reviewed the affine transverse witness, the fine curl and rank counts, both endpoint bounds, and the unchanged physical Ward integral. The finite plaquette and adjoint replay in PR 194 was rerun. The physical Ward coefficient remains open. The canonical score is 40/100.

[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/194
[correction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/193
[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b6280b6573905014680c3f9149aee7f08199d6c7/n1/research/stage45_october_signed_history_20261128/october_history_gauge_stability.md
[tags]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/october_identity_covariance.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
