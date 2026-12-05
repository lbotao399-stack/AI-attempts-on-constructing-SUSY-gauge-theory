# Actual unequal-half overlap RP: exact one-field chiral block and rank-two topological separation

For original massless adjoint overlap, split the physical one-fermion positive-half source family by the **donor grading** \(\Gamma=\mathrm{chir}\), not by temporal \(\gamma_4\). This yields an exact decomposition of the genuine signed unequal-half reflection Gram, including all physical Pfaffian-zero strata. The diagonal chirality blocks are the opposite-\(\Gamma\) cofactor channel with its positive four-row companion. The offdiagonal chirality blocks are entirely a **rank-two chiral zero-mode** channel, controlled by a distinct linear physical mass-response density. This does not prove positivity of either diagonal block or of general higher-degree words. All gauge integrals use the actual \(W_\beta\) measure and full AP seam.

## Literal reflected chirality and the exact mass contact identity

Use original \(D_m=mI+(1-m)D_0\), \(A_m=C D_m\), \(P_m=\operatorname{Pf}A_m\) in its physical positive orientation for \(m>0\), and \(J=\mathrm{spinJ}\). Then \(C=-J\Gamma\), \(C^{-1}=\Gamma J\), \(\Gamma D_m\Gamma=D_m^\dagger\). Primitive Majorana reflection \(R=-\gamma_4C\) anticommutes with \(\Gamma\) (the donor real \(C\) commutes with \(\Gamma\)); the positive-half linear source \(F_v=v^T\psi\) of chirality \(\sigma\) is therefore reflected into a row of chirality \(-\sigma\) on the negative half, with the standard anti-linear coefficient and reversal. It follows that a reflected Gram block with **equal source chirality labels** is the opposite-primitive-chirality channel, and a block with **opposite source labels** is the equal-primitive-chirality channel between disjoint supports.

Put \(K_m=D_m^{-\dagger}D_m^{-1}\) for \(0<m<1\). Normality of the literal overlap circle gives the exact operator identity
\[
 \operatorname{Re}D_m^{-1}
   =I+\frac{m}{1+m}(K_m-I),\qquad K_m-I\succeq0 .
\]
For an eigenvalue \(z=(1+m)/2+(1-m)e^{i\theta}/2\) this follows from \((1+m)\operatorname{Re}z=|z|^2+m\), not a perturbative expansion. Let \(u,v\) be primitive rows of the **same** donor chirality \(\sigma=\pm1\), with disjoint supports. Since the \(\Gamma\)-diagonal part of \(D_m^{-1}\) is its Hermitian real part and the identity contact vanishes between the supports, the literal two-row raw coefficient for the positive quadratic exponent is
\[
 I_{2,m}(u,v)=-\sigma\,u^T
   \left[\frac{m}{1+m}P_m (K_m-I)\right]Jv .
\]
The overall minus is the original ordered two-row Berezin sign (\(I_{2,m}/P_m=-u^T A_m^{-1}v\)). No mass trend, seam, or source sign has been replaced. In particular on invertible massless fields this coefficient vanishes exactly, whatever the gauge field.

## Exact zero-stratum identification and normalized mass derivative

Let \(\Pi_0(U)\) be the orthogonal zero-mode projector of \(D_0(U)\), \(z(U)=\operatorname{rank}\Pi_0\), and
\[
 g(U)=\left.\partial_m^+ P_m(U)\right|_{m=0}.
\]
The exact singular-value relation and positive orientation give
\(P_m=m^{z/2}\prod_{\sigma_j(0)>0}(\sigma_j(m))^{1/2}\). On the nonzero spectral part \(mP_m(K_m-I)\to0\); on the zero-mode part \(K_m=m^{-2}I\). Thus
\[
 mP_m(K_m-I)\ \longrightarrow\ g(U)\Pi_0(U),\qquad
 g(U)\ge0,\qquad g(U)>0\ \Leftrightarrow\ z(U)=2.
\]
Here \(g\) is the product of nonzero singular pair masses on the rank-two stratum, zero everywhere else. \(\Gamma\) preserves \(\ker D_0\), and each chirality of the kernel is a quaternionic \(J\)-invariant subspace, so if \(z=2\) there is a single Kramers pair in **one** chirality. Consequently the true physical opposite-source-label reflected block receives contributions exclusively from the correct chiral rank-two sectors. On \(z\ge4\) all two-row minors vanish. On any connected gapped-kernel component continuously linked to the flat field the index is zero, which already excludes \(z=2\). More generally a proved adjoint index divisibility by four for the entire actual support would suffice to erase these blocks exactly; no such all-components index premise is assumed here.

The weighted limit is also valid in the actual gauge integral: from the contact identity \(mP_m(K_m-I)=(1+m)(P_m\operatorname{Re}D_m^{-1}-P_mI)\), and \(P_mD_m^{-1}\) entries are finite ordered Pfaffian minors times the fixed \(C\). Thus this expression has a continuous finite-polynomial extension at fixed cutoff (on real \(m\)) and a bounded gauge-integrable limit. The resulting exact massless formula is
\[
 I_{2,0}(u,v)=-\sigma\,g(U)\,u^T\Pi_0(U)Jv .
\]
The normal orientation remains fixed on the actual Pfaffian zeros, not defined by a ratio there. Note that \(g\) is continuous as a mass coefficient; if it is nonzero on an interior admitted field, there is a rank-two sector of positive gauge weight, not simply a formal contribution from an exceptional measure-zero crossing.

For bounded source rows supported on deterministic site sets \(S_u,S_v\), gauge-field dependence allowed, at every \(m\in(0,1)\) the normalized same-primitive-chirality disjoint coefficient has the bound
\[
 \frac{\big|\int I_{2,m}\,d\mu_g\big|}{Z_m}
 \le \frac{2(1-m)\|u\|_\infty\|v\|_\infty
             \sqrt{|S_u||S_v|}}{V}\,\partial_m\log Z_m .
\]
Indeed the positive \(K_m-I\) gives Schwarz between local projected traces, then Schwarz under the actual \(P_m\)-weighted gauge integral. Translation invariance of the physical AP law (translate the seam and compensate by the even-dimensional fermion sign rephasing) replaces each local trace by \(|S|/V\) times the total trace. The exact earlier mass-square derivative gives \(\int P_m\operatorname{tr}(K_m-I)=4(1-m^2)\,\partial_{m^2}Z_m\), yielding the displayed factor. At \(m=0\) the same bound holds with \((1-m)=1\) and the one-sided derivative. It may also be seen directly: under the actual \(g\,d\mu_g\) weight, \(\operatorname{tr}\Pi_0=2\), and its normalized local trace has factor \(2|S|/V\); apply Schwarz to both supports. In particular
\[
 \frac{\big|\int I_{2,0}\,d\mu_g\big|}{Z_0}
 \le \frac{2\|u\|_\infty\|v\|_\infty
             \sqrt{|S_u||S_v|}}{V}\,
       \partial_m^+\log Z_m\big|_{0}.
\]
All these derivatives are of the original full normalized mass family, not an auxiliary positive-reference assembly. A nonzero rank-two mass coefficient also means \(\partial_{m^2}^+\log Z_{\sqrt{m^2}}\big|_0=+\infty\), so the finite mass-square cofactor-density criterion cannot simply assume away this different obstruction.

## What is signed, what is bounded by a positive companion

In the genuine Hermitian reflected one-field matrix on a mixed chirality source family, the same-source-chirality diagonal blocks remain **signed** opposite-primitive-chirality kernels. The previously proved four-row companion is genuinely positive, controls their insertion amplitudes and relative local gauge errors, and vanishes appropriately on the physical Pfaffian zero strata, but it does not imply either diagonal reflection block is positive. The offdiagonal blocks instead pair the two rank-two chiral zero-mode strata via physical reflection and are Hermitian adjoints of one another. They vanish exactly if the linear mass coefficient vanishes, or vanish in a localized normalized source limit if its linear mass-response **density** tends to zero with the required row scaling. If both diagonal blocks have lower error bounds and the offdiagonal norm is small, the elementary block operator estimate gives the combined lower bound with the sum of those errors; no sign was inferred from small absolute error in an untracked null direction.

This separates two distinct finite-source bottlenecks on the actual law: the positive four-row or mass-square susceptibility controlling opposite-chirality insertion estimates, and the linear mass coefficient from physical rank-two topological modes controlling opposite-label mixing. Neither establishes the needed signed diagonal bounds or full all-words B02. The exact replay checks 2,328 rational equal-chirality mass-contact, positivity and rank-two mass-power identities. No score claim.

## Exact spatial-parity reduction for parity-paired source bases

Reflect any one spatial coordinate \(x_i\mapsto-x_i\) and act on the primitive fermion by \(U_i=i\Gamma\gamma_i\). This is a unitary involution, commutes with the temporal \(\gamma_4\), and anticommutes with \(\Gamma\). It inverts the \(i\)-th Clifford vector and preserves the others, exactly compensating the inversion of the \(i\)-th temporal-independent spatial shift. In particular the literal donor \(D\), not just its continuum approximation, is spatial-parity covariant (the two \(\Gamma\)-signs in the overlap formula compensate). Donor spin identities give \(\gamma_i^T C\gamma_i=-C\), \(\Gamma^T C\Gamma=C\), and hence \(U_i^T C U_i=C\). Its determinant is \(+1\), and spatial site reordering also preserves the original Berezin orientation. The fundamental plaquette factors are central and invariant under orientation reversal, so the actual gauge-fermion weight is preserved, with no change to the time AP seam. Furthermore \(R\bar U_i=U_i R\) for \(R=-\gamma_4 C\), by \(C U_i=\bar U_i C\), so this spatial-parity transformation commutes with the actual anti-linear temporal reflection.

For a paired basis \(F_-=\mathcal P_iF_+\), the actual Hermitian one-field Gram therefore has the form \(\left(\begin{smallmatrix}A&B\\B&A\end{smallmatrix}\right)\) with \(A,B\) Hermitian. The two signed eigenproblems are exactly \(A+B\) and \(A-B\). Here \(B\) is the rank-two chirality-mixing linear mass-coefficient channel above; the symmetry equates the physical \(+\) and \(-\) diagonal spectra and pairs their rank-two zero-mode strata, but does not make \(A\) or \(B\) positive. This is an exact optional reduction for parity-paired source families, not a sign theorem.
## Original un-twisted overlap specialization: the rank-two block is absent

Use the assessed [actual A09 mod-four center-index law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/16b339afb085c1c1a8dfa6ca6f02ec49f55d221f/n1/research/overlap_adjoint_20261205/nonabelian_center_index.md) on the original untwisted gauge law. It gives \(\operatorname{index}D\equiv0\pmod4\) on every admitted component, with the original AP spin structure. The quaternionic structure makes each chiral kernel dimension even. Thus the *total* kernel dimension is also divisible by four, and a rank-two sector cannot occur. The rank-two diagnostic above remains relevant to a law allowing such sectors, but in the actual untwisted massless one-fermion reflected Gram the cross blocks between unequal **source** chiralities vanish identically. On an invertible field the only same-**insertion**-chirality term is the identity contact, absent between disjoint halves; on singular fields all two-row polynomials vanish by \(k\ge4\) saturation. No appeal to dividing by a zero or to cancellations between components is required. Actual diagonal chiral Gram signs and all higher-source reflection gates remain open. Independently scoped.
