# Same-history block composition with a running native scalar source

Use the original 4d Wilson–Majorana AP model, \(\beta=4\log N\), \(m=-.48/\beta\). The input is the good-fiber staple replacement, the same-history drift comparison, and the joint heat/action expansion from [the joint native heat/action note](RG_NATIVE_JOINT_HEAT_ACTION_AND_SCALAR_SOURCE.md). This note strengthens the true scalar response and provides a simultaneous block-scale comparison of the source family and its derivatives. The local mass-source clock below is not the tuned uniform bare mass.

## Uniform lower bound for a physical onsite source

Let \(S\) be a nonempty deterministic site set, \(|S|=o(\beta/\log\beta)\), and \(P_x=|x\rangle\langle x|\otimes I_4\otimes I_3\). Use the *actual* original \(D_{\mathbf u}=D+\sum_{x\in S}u_x P_x\), with \(0\le u_x\le U\) for fixed \(U\), and let \(p_{\mathbf u}=\operatorname{Pf}(CD_{\mathbf u})/\operatorname{Pf}(C)\) and \(Z_{\mathbf u}=\int e^{-\beta E}p_{\mathbf u}\). \(CP_x\) is skew; each site's support has six skew pairs with unit singular values in the unitary charge convention.

On the common good compact pivot fiber \(B=\theta W+c/\beta\preceq\Re D_{\mathbf u}\), with fixed positive \(\theta,c\) from the near-pole retained kinetic form (adding these scalar sources only improves accretivity). Diamagnetic scalar heat domination and the 4d on-site heat bound imply \(\|(B^{-1})_{yy}\|\le C\) uniformly: integrate \(C[(1+t)^{-2}+N^{-4}]\) against the positive mass damping. Cauchy–Schwarz for the positive \(B^{-1}\) bounds its off-diagonal blocks likewise. For any unit on-site component \(e\) put \(v=D_{\mathbf u}^{-1}e\); then
\[
 1=|\langle D_{\mathbf u}^{*}e,v\rangle|^2
 \le\langle D_{\mathbf u}^{*}e,B^{-1}D_{\mathbf u}^{*}e\rangle\,\langle v,Bv\rangle.
\]
The first factor is uniformly bounded: \(D_{\mathbf u}^{*}e\) has only the central and eight nearest sites, with \(\ell^2\) norm bounded by \(C+U\). Thus
\[
 \Re\langle e,D_{\mathbf u}^{-1}e\rangle
 =\langle v,\Re D_{\mathbf u}v\rangle\ge c_U>0.
\]
The anchored site Green bound (exponential weight perturbation does not affect the site-diagonal source) gives the corresponding upper bound. Consequently the native mass marks \(M_x(\mathbf u)=\tfrac12\Re\operatorname{Tr}(P_xD_{\mathbf u}^{-1})=\partial_{u_x}\log p_{\mathbf u}\) satisfy \(0<c_U\le M_x(\mathbf u)\le C_U\) uniformly on all good fibers. In particular \(p_{\mathbf u}\ge p_0>0\) on good fibers.

Use the original clipped angular/weak-staple bound on bad exteriors from [the same angular and weak-staple comparison](RG_NATIVE_JOINT_HEAT_ACTION_AND_SCALAR_SOURCE.md#genuine-source-normalized-global-comparison): \(\int_{\mathrm{bad}}e^{-\beta E}H_a/Z_{\mathbf0}\le\eta\), with \(\eta=C[e^{-c\beta^2}+J e^{-\beta/4}]\), \(a=c_b/\beta\), and \(J\) the total number of pivots. The positive scalar source is not assumed to remain positive on that set. Expanding its \(\le6|S|\) charge-skew pairs and \(F_j\le a^{-j}H_a\) gives the original absolute bad margins
\[
 \frac{\int_{\rm bad}e^{-\beta E}|p_{\mathbf u}|}{Z_{\mathbf0}}
 \le (1+U/a)^{6|S|}\eta,\qquad
 \frac{\int_{\rm bad}e^{-\beta E}|\partial_{u_x}p_{\mathbf u}|}{Z_{\mathbf0}}
 \le 6a^{-1}(1+U/a)^{6|S|-1}\eta .
\]
These are raw polynomial estimates even at Pfaffian zeros. For polynomial \(J\), the margins are exponentially small because \(|S|=o(\beta/\log\beta)\). The bad-set constants are uniform in \(\mathbf u,x\). Therefore \(Z_{\mathbf u}>0\) and
\[
 0<c'_U\le \partial_{u_x}\log Z_{\mathbf u}\le C'_U.
\]
This follows by writing good and bad pieces, bounding the good derivative by \(c_U,C_U\) times the good source mass, and using that this mass is \(\ge (1-\eta)Z_{\mathbf0}\). In particular \(s\mapsto |S|^{-1}\log[Z_{s\mathbf1}/Z_{\mathbf0}]\) is an actual uniformly bi-Lipschitz source clock on \([0,U]\). No sign assumption on the discarded region or inference from a bare proxy is used.

## Finite and growing sequences of scales on one original history

For a simple straight, nonwrapping segment choose pivots at spacing \(K\) (\(K\to\infty,K=o(\beta)\)), with \(J=O(\beta\log\beta)\) total. The [single-line retained-form proof](RG_NATIVE_DENSE_STAPLE_REPLACEMENT_NARROW_GAP.md) applies because each transverse slice contains at most one selected endpoint and all transverse bonds are retained. Its bound is independent of length before wrap. \(JK=o(N)\). All pivots share no plaquettes, their staple centers and stiffnesses \(s_i=\beta a_i\), \(3\le a_i\le6\), are fixed at the common exterior, and angular positivity holds on the full admitted compact fiber. The same weak staple/angle exception is for this entire fiber. Choose an ordered partition of the sequence into \(B_\beta=O(\log\beta)\) blocks, each of \(\asymp\beta\) pivots (a last remainder can be combined with the previous block). The same formulas allow any nested regrouping of those blocks. This uses one gauge path rather than choosing independent histories at separate scales.

Expand the native ordered residual by exterior anchor prefixes, reusing the same full AP inverse at the all-center configuration for the fixed compensator \(m_i^*\); do not recompute it with a positive scalar source inserted. In block \(b\), keep its product in the induced anchor frame and the actual action drop accumulated via \((y_i-3/2)/\sqrt{J_b}\) where \(J_b\) is that block's size. Denote the block output tuple by \(Y\). Concatenation of compensated group factors and additive recombination of action sums are deterministic pushforwards of the same tuple. The joint reference \(\mathcal K_E\) at exterior \(E\) gives independent block heat increments of time \(T_b=\sum_{i\in b}s_i^{-1}\) and independent centered Gaussians of variance \(3/2\) per block. The transported anchors and clocks are functions of the *same* frozen exterior. For any bounded \(F\) on the tuple, with uniformly bounded \(C^4\) derivatives in each single block variable, set \(A_F(E)=\int F\,d\mathcal K_E\). The conditional comparison is
\[
 \big|E_0[F(Y)\mid E]-A_F(E)\big|
 \le \epsilon_\beta\max_b\|F\|_{C^4_b},
 \qquad
 \epsilon_\beta=C\left(\frac{J}{\beta^{3/2}}+
                       \frac{J}{\beta\sqrt K}+
                       \frac{J}{\beta^2}\right).
\]
Indeed apply the joint heat/normal one-pivot Taylor estimate at the original raw prefix, with predictable \(m_i\) at each step. Its error is \(C\beta^{-3/2}\) because \(J_b\asymp\beta\). In the backward telescoping test the future reference increments are independent of the actual prefix conditional on \(E\), and heat, normal convolution and right translations preserve the uniform derivative bound in the currently edited coordinates. This avoids needing that each whole block remain independent after conditioning on other active blocks. Replace all predictable \(m_i\) by \(m_i^*\) using the same-history \(O((\beta\sqrt K)^{-1}+\beta^{-2})\) mean per pivot and the unitary word telescope (the action mark is unchanged). For \(K=\lceil\beta^\kappa\rceil\), \(0<\kappa<1\), comparison tends to zero even at total heat time of order \(\log\beta\). Regrouping by deterministic product/sum maps gives a simultaneous hierarchy with the same error on the pulled-back test class, not a list of unrelated endpoint estimates.

## Preserve the physical source and its response along the composition

Put all source sites at distance at least \(d\) from the selected pivots. On good fibers the AP site estimate gives
\[
 |\partial_i M_x(\mathbf u)|\le C_Ue^{-2c d/\beta},\quad
 |\partial_i\log(p_{\mathbf u}/p_0)|
 \le C_U |S|e^{-2c d/\beta}.
\]
The first uses the exact \(-\frac12\Re\operatorname{Tr}(P_xG_{\mathbf u}(\partial_iD)G_{\mathbf u})\); the second integrates the first over the straight source homotopy. Since \(M_x\ge c_U\), the same bound with \(|S|+1\) holds for \(\log(\partial_{u_x}p_{\mathbf u}/p_0)\). Thus for either positive conditional mark \(Q=p_{\mathbf u}/p_0\) or \((\partial_{u_x}p_{\mathbf u})/p_0\), its pivot log oscillation is at most \(r=C_U(|S|+1)J e^{-2cd/\beta}\). The same-historical conditional integral obeys
\[
 \big|E_0[Q(F(Y)-A_F(E))\mid E]\big|
 \le E_0[Q\mid E]\left(\epsilon_\beta\max_b\|F\|_{C^4_b}
                         +\|F\|_\infty(e^r-1)\right).
\]
This follows by subtracting \(Q\)'s conditional mean and using the relative oscillation; no absolute correlator denominator is substituted. Extend the bounded observables off the good exterior arbitrarily, independent of \(\mathbf u\). Integrate the last estimate with the actual \(p_0\) exterior weight, and use the raw bad bounds above. With \(\mathcal E\) denoting the parenthesis plus \(O(\|F\|_\infty)\) times both bad bounds, all of
\[
 \begin{aligned}
 |\langle F(Y)-A_F(E)\rangle_{\mathbf u}|&\le C_U\mathcal E,\\
 \frac{\big|\int (F(Y)-A_F(E))\,\partial_{u_x}p_{\mathbf u}\,e^{-\beta E(U)}dU\big|}
 {\partial_{u_x}Z_{\mathbf u}}&\le C_U\mathcal E,\\
 \left|\partial_{u_x}\langle F(Y)-A_F(E)\rangle_{\mathbf u}\right|&\le C_U\mathcal E
 \end{aligned}
\]
hold in the original signed native normalization \(\langle H\rangle_{\mathbf u}=\int H p_{\mathbf u}e^{-\beta E(U)}dU/Z_{\mathbf u}\). The last estimate is the exact quotient derivative with the previous two estimates and the bounded physical log slope. In particular the derivative of the source-tilted distribution of exterior anchors is retained, not differentiated away; the observables themselves have fixed exterior compensator at zero source. The estimates imply convergence for remote support \(d\asymp N\). Both \(Z_{\mathbf u}\) and its native derivative are actual integrated positive normalizers, but the signed Ward numerator, the long-distance mass pole and the kinetic wave normalization are not controlled by this positive scalar source family.

## Optional: two local mass/kinetic response clocks

The same argument permits a genuine local Wilson kinetic source on a remote oriented bond \(e=(x,y)\). Let \(B_e v=v_x-\operatorname{Ad}(U_e)v_y\), acting independently in spin, and set \(P_e=B_e^\dagger B_e/2\). Since \(B_eB_e^\dagger=2I\), \(P_e\) is a real rank-12 orthogonal projection, spin scalar and gauge covariant; \(CP_e\) is skew. This changes the coefficient of that bond's Wilson half-Laplacian, not the first-order Dirac kinetic term. Allow nonnegative sources of bounded strength on a deterministic bond set \(\mathcal B\), with \(|S|+|\mathcal B|=o(\beta/\log\beta)\). Source overlap is allowed. The sum has uniformly bounded norm because each vertex belongs to at most eight distinct bonds. The accretivity and massive site Green arguments hold with the original lower form \(B\); under exponential conjugation the bounded new hopping contributes only an additional bounded-degree perturbation \(O_U(c/\beta)\) that is absorbed by choosing a smaller \(c\). For a unit vector in \(\operatorname{im}(P_e)\), the inverse-energy proof now has support of at most eighteen sites after \(D_{\mathbf u,\mathbf w}^\dagger\), still uniform. Hence the actual logarithmic kinetic slopes are positive and bounded independent of \(\beta\), both on good fibers and globally by the same absolute bad estimate. For the raw Pfaffian bound expand each charge-skew pair of every individual \(CP_e\) or \(CP_x\). They are unit pairs in each own support; selected pairs from overlapping sources have exterior volume at most one by Hadamard, so the same binomial bound with \(6(|S|+|\mathcal B|)\) remains valid. When the bond and its endpoints are remote from the pivot collection, the ordered response \(\partial_i\operatorname{Tr}(P_eD_{\mathbf u,\mathbf w}^{-1})\) has the same two Green legs: \(P_e\) depends on a frozen link, not the moved pivot.

For comparable nonempty \(|S|,|\mathcal B|\), introduce the actual partition coordinates
\[
 r_m(t)=|S|^{-1}\log\frac{Z_{t\mathbf 1,0}}{Z_{0,0}},\qquad
 r_W(t,w)=|\mathcal B|^{-1}\log\frac{Z_{t\mathbf 1,w\mathbf 1}}{Z_{t\mathbf 1,0}}.
\]
This triangular map is uniformly bi-Lipschitz onto its image on a positive bounded source rectangle. Its diagonal slopes are bounded above and below; the cross slope of \(r_W\) in \(t\) is bounded by \(2C|S|/|\mathcal B|\), a difference of two globally bounded mass slopes per site. These are two positive local response coordinates of the same native action and same source tilt. Their existence is not a proof of a wave renormalization constant or global critical tuning.
