# B08.5: a linear Kramers spectral pressure and the exact native angular Schur criterion

December 5, 2026. Original massless AP adjoint body at \(b\asymp N\), with literal coarse \(Q\), \(P=Q^\dagger Q\), \(A=D+\alpha P\), \(\alpha\asymp b^{-1}\). The actual body law is \(d\nu_A=W p_A\,d\mu_g/Z_A\), with the full original Wilson/collar weight and original fiber. These results concern the original pivot gap \(g=b\sigma_{\min}(A)\), not bare \(D\)-zeros or a different gauge law.

## The minimal adaptive pressure is linear, not a positive guard

Let \(H=\Gamma A\). It is Hermitian and commutes with the original quaternionic antiunitary \(\mathcal J\). For a regular pivot choose a Kramers line \(P_u\) inside a minimum-\(|\lambda|\) eigenspace of \(H\), with \(u,\mathcal J u\) its two complex directions. At ties choose the sign by an invariant ordering and average the line uniformly in the exact eigenspace to keep the scalar construction gauge equivariant. Use the signed charge-allowed diagnostic contact
\[
 A_{\rm lin}=A+\eta\operatorname{sgn}(\lambda)\Gamma P_u,\qquad
 \Gamma A_{\rm lin}=H+\eta\operatorname{sgn}(\lambda)P_u,\qquad \eta\asymp b^{-1}.
\]
This is **not a positive accretive guard**. It preserves the actual skew charge form; in the original Pfaffian coordinates the displayed Hermitian perturbation commutes with the quaternionic structure. Only one Kramers pair shifts, from \(\lambda\) to \(\lambda+\eta\operatorname{sgn}\lambda\), without changing its sign. Thus
\[
 \frac{|p(A_{\rm lin})|}{p_A}
 =1+\frac{\eta}{|\lambda|},\qquad |\lambda|=\sigma_{\min}(A).
\]
This is the exact original body with one actual singular factor removed, not a changed dynamical gauge ensemble. On a zero-body field it can be kept zero for the normalized ratio convention, or defined by shifting one true zero Kramers pair to \(+\eta\); the latter gives the corresponding nonnegative raw deflated term (other zero pairs remain). Thus when \(\eta b\) is bounded above and below, relative boundedness of this rank-two spectral pressure is **equivalent** to \(\mathbb E_A[g^{-1}]=O(1)\) for the normalized convention. It supplies \(\Pr_A(g<t)\le C t\,Z_{\rm lin}/Z_A\). It does not have the gap function of the earlier positive comparison, and was not proposed as a physical contact.

There is a genuine extra cost in the earlier PSD rank-four spectral orbit. Write \(\chi=\langle u,\Gamma u\rangle\), \(q=\sqrt{1-\chi^2}\). For \(|\chi|<1\), take the two quaternionic lines obtained from \(u\) and \(v=(\Gamma u-\chi u)/q\); the actual orbit projector \(E\) has rank four. The compressed \(H^{-1}\) is diagonal with real quaternionic scalars \(\lambda^{-1},\rho=\langle v,H^{-1}v\rangle\) (the off-diagonal vanishes since the first line is an exact eigenspace line). In the same basis \(\Gamma\) has real matrix \(\bigl(\begin{smallmatrix}\chi&q\\q&-\chi\end{smallmatrix}\bigr)\), each entry copied on the two complex quaternionic components. Thus the PSD diagnostic ratio is exactly
\[
 \frac{p(A+\eta E)}{p_A}
 =1+\eta\chi(\lambda^{-1}-\rho)-\eta^2\lambda^{-1}\rho.
\]
Accretivity of the compressed \(S=A^{-1}=H^{-1}\Gamma\) requires
\[
 -\chi^2\rho/\lambda\ \ge\ (1-\chi^2)(\lambda^{-1}+\rho)^2/4 .
\]
For \(|\chi|\le1/2\) it forces \(-\lambda\rho\in[1/3,3]\), so the quadratic positive pressure is truly of order \((\eta/\lambda)^2\) when the pivot pair is strongly nonchiral. This is not cured by using an imaginary scalar sign. At \(|\chi|=1\) the orbit instead has rank two and the PSD ratio is linear. The exact original field condition
\(\lambda\chi=\|Du\|^2+\alpha\|Q u\|^2\) confirms the compatible signs and shows why bare-zero capture and chirality cannot be replaced by each other. The signed spectral test above therefore removes a potentially unnecessary extra inverse susceptibility from the actual small-gap probability question.

## A conditional genuine arc test controls this linear pressure without transversality assumptions

Take one actual measurable Haar coordinate arc \(\theta\in[-\ell/b,\ell/b]\), with fixed \(\ell>0\), changing a fixed, finite set of physical gauge links and keeping the literal coarse fiber and \(Q\) fixed. For example one may use within a local SU(2) chart a link unused by either the native root averaging or the retained coarse paths. Fix all other Haar coordinates. This is not a new potential or a frozen gauge comparison. Require the **actual** nonfermion arc density (Haar Jacobian, Wilson factor, and collar) to be positive and comparable by a fixed factor on this arc. The actual Wilson factor variation from finitely many links is at most \(e^{C\beta/b}\); the collar condition needs an interior arc, or it must be separately verified at that arc. No condition is asserted on arcs outside this comparison.

At the actual center of the arc let \(V_s\) be an exact quaternionic spectral subspace of \(H(0)\) with complex dimension \(2q_s\) (fixed/controlled \(q_s\)), and suppose the complementary gap is \(\gamma/b\) and \(\|H(0)|_{V_s}\|\le C_s/b\). Hold only this subspace fixed as a decomposition; \(H(\theta)\), its high compression, and the full Schur complement are always those of the original varying gauge field. The original sign-resolvent calculus gives \(\|\partial_\theta H(\theta)\|_1\le C\) along an admitted coordinate arc of finitely many links: the donor derivative has fixed supported rank and trace norm \(O(1)\), and the two native resolvents at \(it\) each cost \(O((1+|t|)^{-1})\) in the sign derivative. The original contact is fixed. Thus for \(\ell\) sufficiently small relative to \(\gamma\), the actual high compression \(H_{hh}(\theta)\) remains invertible with \(\|H_{hh}^{-1}\|\le C b\), and the offdiagonal \(H_{sh}\) is \(O(\ell/b)\).

The exact quaternionic low Schur and its true high Pf body are
\[
 K(\theta)=H_{ss}(\theta)-H_{sh}(\theta)H_{hh}(\theta)^{-1}H_{hs}(\theta),\qquad
 p_h(\theta)=|\det H_{hh}(\theta)|^{1/2}.
\]
No high-to-low interaction is omitted. Triangular factorization with uniformly bounded matrices and inverses gives \(\sigma_{\min}(A)=\sigma_{\min}(H)\ge c\min(\gamma/b,\sigma_{\min}(K))\). With multiplicities counted by Kramers pairs and \(s_j=b\lambda_j(K)\), exact original pressure is
\[
 p_A(\theta)=b^{-q_s}p_h(\theta)\prod_{j=1}^{q_s}|s_j(\theta)|.
\]
Also \(\|bK\|\le C\), it is uniformly Lipschitz in \(u=b\theta\), and \(p_h(\theta)/p_h(0)\) stays in fixed positive bounds: differentiate the log using \(\|H_{hh}^{-1}\|\|\partial_\theta H_{hh}\|_1/2\le C b\) on the length-\(O(1/b)\) arc. The Schur derivative bound uses the same \(O(1)\) first-hop operator derivative and the bounded \(H_{sh}H_{hh}^{-1}\), including the \(H_{hh}'\) term.

If at **one actual angle** in this exact arc \(\sigma_{\min}(|bK|)\ge r_*>0\), the Lipschitz bound supplies a fixed positive subarc in \(u\) where every \(|s_j|\ge r_*/2\). Consequently
\[
 \frac{\displaystyle\int_{\text{arc}} W\, p_A\,g^{-1}\,d\mu_g}
      {\displaystyle\int_{\text{arc}} W\, p_A\,d\mu_g}
 \le C(\gamma,\ell,r_*,q_s,C_s,\text{actual arc density ratio}) .
\]
Indeed the numerator pointwise is at most \(C b^{-q_s}Wp_h[\prod_j|s_j|+\sum_i\prod_{j\ne i}|s_j|]\) by the exact bounded triangular factors. Those products are uniformly bounded in normalized arc coordinates; the denominator gains a genuinely positive product on the stated subarc. This proof also upper-bounds the nonnegative one-pair raw extension at original zeros by the same product expression, and does not demand a possibly impossible one-line sign crossing. If \(q_s=0\), the original gap bound is already enough.

This is a conditional bounded rank-two pressure in the **same** original body law and with actual high determinants, provided the chart supplies its spectral high gap, one non-small Schur sample, and true collar conditions. No such uniform angular chart decomposition or ambient tail bound is established. In particular a small body probability of an uncovered region alone is not enough to control its inverse-weighted deflated contribution. No B08.5 gate or score closure.


### What an actual link motion would have to do

The preceding arc condition can be tested with an original compressed derivative, but locality limits how often this particular test is plausible. On an actual fixed-link arc with \(Q\) fixed, let \(W_{\rm loc}=e^{a_0 d(\cdot,\mathcal R)}\) be the exponential spatial weight around those genuine link endpoints, with small fixed \(a_0>0\). Uniform native donor gap and the same sign-resolvent derivative give
\(\|W_{\rm loc} H'(\theta) W_{\rm loc}\|\le C\): conjugate the two outside resolvents by opposite weight signs; the donor derivative and both of its weights are supported at the actual endpoints. Uniform \(\|H''(\theta)\|\le C\) also follows on smooth fixed-order finite-link arcs from the second resolvent derivative, keeping the original \(Q\) fixed.

Write \(q_{\rm loc}=\|W_{\rm loc}^{-1}P_s\|\) for the actual centered soft subspace. The fixed compression has \(\|P_sH'P_s\|\le C q_{\rm loc}^2\) and \(\|H_{hs}(\theta)\|\le C|\theta|q_{\rm loc}\), since the offdiagonal is zero at the center and \(\|H'P_s\|\le C q_{\rm loc}\). Thus
\[
 \sup_{|\theta|\le\ell/b}\|bK(\theta)-bK(0)\|
 \le C(\ell+\ell^2/\gamma)q_{\rm loc}^2 .
\]
If the actual problematic centered subspace delocalizes away from these links (\(q_{\rm loc}\to0\)) and has a closing normalized Schur singular value, this entire finite-link \(O(1/b)\) arc cannot supply an order-one gap sample. No assumption about the thermal prevalence of delocalization is made; this is a precise geometric obstruction to certifying all arcs by one localized link motion.

In contrast, a concrete sufficient test is an actual centered matrix \(V_1=P_s H'(0)P_s\) with \(\sigma_{\min}(V_1)\ge v_*>0\) and \(\|bK(0)\|\le v_*\ell/4\). The true Schur Taylor estimate is
\[
 \| bK(u/b)-bK(0)-u V_1\|\le C_\gamma u^2
 \qquad(|u|\le\ell).
\]
The first remainder comes from native \(H''\), and the second from the full cross block squared against its actual inverse. If \(C_\gamma\ell\le v_*/4\), use \(u=\ell\) and singular-value perturbation to obtain an actual gap sample of size \(v_*\ell/2\). This is an amplitude/capture criterion, not an assumption that a simple radial eigenvalue must cross zero. Its validity for a particular original Ward gauge history must be verified separately.

The accompanying exact replay checks 795,396 Kramers and Schur algebra identities, including 340 singular original Schur fixtures. The native locality, arc-density comparison and conditional probability estimates are analytic; the replay gives no physical prevalence.
