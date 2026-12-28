# Exact conditional source sewing with a three-crossing remainder

Author: `/root/conditional_cancellation`, OpenAI ChatGPT, GPT-6 Astra Pro; human operator Guo Shaoyang. The coordinating `/root` independently derived the two-potential identity and proposed the actual-marginal covariance variant below. Bounded P02 result; original B08 owner unchanged.

Keep the original positive-mass Wilson–Majorana gauge law and normalized Pfaffian ratio of `conditional_dependence.md`. All expectations below use the same mass and original coupling. The source anchor remains a signed, unevaluated integral. No physical endpoint sign is claimed.

## 1. Two exact local changes of the original Wilson matrix

Fix every original link outside disjoint link blocks E and F; call this exterior omega. Choose reference values u0,v0 for these two blocks. They define an original Wilson matrix D0 with the same mass, field content and antiperiodic seam. Put

\[
D(u,v)=D_0+V_E(u)+V_F(v),\quad \mathcal R_0=D_0^{-1},\quad \mathcal R=D(u,v)^{-1}.
\]

Let A and B be the respective endpoint site sets of E,F, with d(A,B)>0. The original coordinate projections satisfy \(V_E=P_AV_EP_A\), \(V_F=P_BV_FP_B\). All exterior fermionic coordinates remain inside \(\mathcal R_0\) and \(\mathcal R\); no fermion integration is discarded. Define

\[
\begin{aligned}
L_E&=(I+\mathcal R_{0,AA}V_E)^{-1},&
R_F&=(I+V_F\mathcal R_{0,BB})^{-1},\\
T_F&=V_F(I+\mathcal R_{0,BB}V_F)^{-1},& K&=\mathcal R_{0,AB}.
\end{aligned}
\tag{1}
\]

These inverses exist without a smallness assumption. The matrices \(D_0+V_E\) and \(D_0+V_F\) are original positive-mass Wilson matrices. Their resolvent identities give

\[
L_E=I-(D_0+V_E)^{-1}_{AA}V_E,
\qquad R_F=I-V_F(D_0+V_F)^{-1}_{BB}.
\tag{2}
\]

If \(\|V_E\|\le v_E\), \(\|V_F\|\le v_F\), write \(\ell_E=1+v_E/m\), \(\ell_F=1+v_F/m\). Then \(\|L_E\|\le\ell_E\), \(\|R_F\|\le\ell_F\), \(\|T_F\|\le v_F\ell_F\). A single changed link admits v=2. Any number of changed original links admits v=8: for each of the four directions, the old and new projected covariant hopping operators are unitaries, so their difference has norm at most two. This bound is independent of the block volume.

The two block equations in \(\mathcal R=\mathcal R_0-\mathcal R_0(V_E+V_F)\mathcal R\) imply the exact ordered identity

\[
\boxed{\mathcal R_{AB}=L_E K R_F+
L_E K T_F \mathcal R_{0,BA}V_E \mathcal R_{AB}.}\tag{3}
\]

Indeed the AA contribution is absorbed into LE, while the BB equation gives
\(I-V_F\mathcal R_{BB}=R_F+T_F\mathcal R_{0,BA}V_E\mathcal R_{AB}\). Substitution proves (3). Matrices retain their displayed order; no commutativity or infinite scattering expansion is used.

Let kappa be any common bound for the off-diagonal resolvents \(\mathcal R_{0,AB},\mathcal R_{0,BA},\mathcal R_{AB}\). The graph bound gives \(\kappa=m^{-1}r_m^d\). For temporally separated source slabs, the directional bound in the companion gives the stronger \(\kappa=m^{-1}q_m^{d_0}\), where \(q_m=(1+m)^{-1}\) and d0 is their periodic temporal support distance. Equation (3) yields

\[
\boxed{\|\mathcal R_{AB}-L_EKR_F\|\le
v_Ev_F\ell_E\ell_F\kappa^3.}\tag{4}
\]

Thus the full open source line has an exactly separated leading term, and the residual contains three traversals between the two source supports. The leading term itself has one traversal and is not discarded.

## 2. A constructive signed anchor under reference conditional factors

Assume that no Wilson plaquette meets both E and F, as holds for the separated source slabs. Let \(w_\omega(u,v)\) be the original positive conditional weight, including the normalized full Pfaffian ratio. Define positive reference one-block probability laws

\[
\nu_E(du)=\frac{w_\omega(u,v_0)dH_E(u)}{\int w_\omega(\tilde u,v_0)dH_E(\tilde u)},
\quad
\nu_F(dv)=\frac{w_\omega(u_0,v)dH_F(v)}{\int w_\omega(u_0,\tilde v)dH_F(\tilde v)}.
\]

Their product is an auxiliary integration law, not a replacement physical measure. With

\[
h_\omega(u,v)=\frac{w_\omega(u,v)w_\omega(u_0,v_0)}
 {w_\omega(u,v_0)w_\omega(u_0,v)},
\quad \nu=\nu_E\otimes\nu_F,
\]

the original conditional law is exactly \(d\mu_\omega=h_\omega d\nu/\mathbb E_\nu h_\omega\). The companion cross-ratio theorem gives \(|\log h_\omega|\le\epsilon\), with
\(\epsilon=4\pi^2|E||F|m^{-2}q_m^{2d_0}\) in the temporal case. Therefore

\[
\|\mu_\omega-\nu\|_{TV}\le\tanh(\epsilon/2).\tag{5}
\]

Let a(u) and b(v) be the complete source row and column, respectively, supported on A and B and depending on their own link block and the fixed exterior. They may be matrices; retain all spinor/color entries. Absorb the original constant charge-conjugation matrix C and its inverse into these rows in their original order. Assume bounds \(\|a\|\le A_*\), \(\|b\|\le B_*\), in compatible operator norms. The exact reference-factor anchor is

\[
\mathcal A_\omega=
\mathbb E_{\nu_E}[aL_E]\ K\ \mathbb E_{\nu_F}[R_Fb].\tag{6}
\]

Combining (3)-(5) gives the full conditional source estimate

\[
\boxed{\begin{aligned}
\|\mathbb E_{\mu_\omega}[a\mathcal R_{AB}b]-\mathcal A_\omega\|
&\le A_*B_*\ell_E\ell_F
\left[v_Ev_F\kappa^3+2\kappa\tanh(\epsilon/2)\right]\\
&\le A_*B_*\ell_E\ell_F\,m^{-3}
\left[v_Ev_F+4\pi^2|E||F|\right]q_m^{3d_0}.
\end{aligned}}\tag{7}
\]

The second line uses \(2\tanh(\epsilon/2)\le\epsilon\). This error includes both the source-dependent resolvent remainder and the change from the true conditional density to the explicitly controlled reference product. Taking only the vacuum cross-ratio and assuming that the cofactor is an exclusive product would miss the first term in (7).

For arbitrary link blocks one may replace q_m,d0 by r_m,d. No condition such as \(\|V_E\|\|V_F\|\kappa^2<1\) is needed anywhere.

## 3. An alternative using the actual conditional marginals

The coordinating root's variant retains the actual block marginals of mu_omega. Set \(F(u)=a(u)L_E(u)\), \(G(v)=R_F(v)b(v)\), and

\[
\widetilde{\mathcal A}_\omega=(\mathbb E_{\mu_\omega}F)K(\mathbb E_{\mu_\omega}G).
\]

The companion maximal-correlation bound with \(\tau=\tanh(\epsilon/4)\) extends componentwise to matrix-valued functions. With Hilbert-Schmidt variances \(\sigma_F^2=\mathbb E\|F-\mathbb EF\|_{HS}^2\) and analogously for G,

\[
\|\mathbb E[FKG]-\widetilde{\mathcal A}_\omega\|_{HS}
\le\tau\|K\|\sigma_F\sigma_G.\tag{8}
\]

To see the dimension-free factor, test the output against a matrix Z of HS norm one. The induced bilinear form on the entries of F,G has operator norm at most \(\|Z\|\|K\|\le\|K\|\). Its singular-vector decomposition and the scalar maximal-correlation inequality give (8) by Cauchy-Schwarz over those singular directions. Apply (4) to the full source remainder to complete this alternative enclosure. No equality between actual and reference block marginals is assumed.

## 4. Explicit source-envelope precision at the original positive endpoint

Take the original mass \(m_+=1/2592\), the two full five-slice source slabs of the companion, \(|E|=|F|=19N^3\), and temporal separation \(d_0=N/3-4\). Use \(v_E=v_F=8\), \(\ell_E=\ell_F=20737\), and \(\kappa=2592(2592/2593)^{d_0}\). The error in (7), divided only by the explicit source norm bounds A_*B_*, is at most

\[
e_N=20737^2\left[64+1444\pi^2N^6\right]\kappa^3.
\]

For every admitted \(N\ge600006\), the exact conservative bound is

\[
\boxed{e_N<10^{-12}\kappa.}\tag{9}
\]

At the first stated N, d0=199998 and \(2d_0\ge154\cdot2593\). The five-term rational binomial certificate in the companion implies \((2592/2593)^{2593}<37/100\); substituting \(\pi<22/7\) gives
\(20737^2[64+1444(22/7)^2N^6]2592^2(37/100)^{154}<10^{-12}\).
Both \(q^{2d_0}\) and \(N^6q^{2d_0}\) decrease beyond this cutoff, as follows from \(\log q\le-1/2593\). The bound therefore holds for all larger admitted periods and every exterior, at the original coupling.

This is precision relative to a proved operator envelope \(\kappa\), not relative to the signed anchor, the actual current c2, the B08 numerator, or its determinant. Cancellation inside the exterior-integrated anchor can be larger than this error. Equation (9) alone certifies no endpoint sign.

## 5. Return to the original B08 readouts and two histories

The original c_i,s_i,tau_i readouts have linear current insertions at the two separated source regions. Their full clover coefficients, electric plus magnetic parts and centered time differences fit the source-row setup above when the complete five-slice link slabs are used. The coefficient of a shifted temporal clover is retained in the outermost spatial slice. Form the full row before estimating it; do not estimate electric/magnetic pieces independently and then substitute a smaller denominator.

The original B08 numerator is defined directly by \(p=s_2\tau_1-s_1\tau_2\). The alternative formula with b_i,m and all Wilson/cubic/source contacts is the exact fully integrated Ward identity, already established on the original law before this conditional decomposition. Using the defining linear-current readouts here omits no term from that identity. A direct treatment of b_i would have to retain its full four-gluino minors separately; equation (7) alone is not asserted for an arbitrary cubic insertion.

Integrate (6) or its actual-marginal variant against the original exterior marginal \(d\mu_{m,\mathrm{ext}}(\omega)\), and integrate the bounds in (7) or (8) against that same marginal. The exterior is not fixed to a reference history and its signed contribution is not declared positive. This gives per-readout anchors \(x_j=a_j+e_j\), with actual enclosures \(|e_j|\le\eta_j\). Products forming p and the determinant use two independent full histories. In particular

\[
p_0=a_{s_2}a_{\tau_1}-a_{s_1}a_{\tau_2}
\]

is a product of integrated anchors, never a same-exterior average of their product. Its error is bounded by the sum of
\(|a_{s_2}|\eta_{\tau_1}+|a_{\tau_1}|\eta_{s_2}+\eta_{s_2}\eta_{\tau_1}\)
and the corresponding (s1,tau2) expression. The determinant anchor/error follows from the same formula with s replaced by c and its original index order.

A positive endpoint still requires \(p_0>\eta_P\) and the original determinant margin; a negative endpoint requires \(p_0<-\eta_P\) on the same admitted mass interval. Neither inequality has been evaluated here. The new result is an exact source-inclusive conditional decomposition with a quantitative three-crossing error, rather than a claimed endpoint or an extrapolation from a finite model.

## 6. Validation scope

`verify_source_sewing.py` checks (1)-(4) on exact rational noncommuting finite blocks, including the dependence of both diagonal dressings, both cross directions and the entire inverse. It verifies that changing the ordered matrix products gives a nonzero discrepancy and that deleting the three-crossing remainder fails. This finite algebra fixture supplements the original-Wilson analytic proof; it does not compute the physical gauge integral or determine a signed anchor.
