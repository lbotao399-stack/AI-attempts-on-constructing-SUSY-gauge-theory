# B08.5: native thermal near-unit curvature returns and their actual suppression by the original body

December 6, 2026. Use the original adjoint AP overlap \(D\), terminal \(A=D+\alpha P\), \(P=Q_b^\dagger Q_b\), \(\alpha\asymp b^{-1}\), \(b=N/32\), \(\beta\asymp\log N\), and the same original \(Wp_A\,d\mu_g/Z_A\). The previous return criterion uses \(H=\Gamma A\), the actual one-Kramers-pair removed complement \(E\), \(B_0=E(H^2+\alpha^2P)E\), \(U_E=EUE\), \(B_1=B_0+U_E\). At each Feynman \(u>0\), set \(x=u s\), \(s=(R/(\delta b))^2\), \(R_1=(B_1+x)^{-1}\), and \(K=R_1^{1/2}U_E R_1^{1/2}\). Here the true donor curvature \(U\) is a fixed multiple of the adjacent plaquette maximum from the stiffness form, a scalar site potential. The original screened-weight measure uses \(\operatorname{Tr}R_1^{p+1}\mathbf1_{K\in\cdot}\) and \(p_A\), not the unweighted spectrum.

## Native thermal-energy construction showing that the weighted tail cannot be proved pointwise

Use the original [folded thermal Cartan many-mode construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/83eebcf0e3a099c2c10f2854e30777ecf715c015/n1/research/overlap_adjoint_20261205/physical_low_mode_multiplicity.md). It has real actual flux in planes \(12,34\), folded sign in \(34\), and the alternating \(14\) Cartan angle \(\pm2\theta\). At the actual folded center it obeys \(1<\beta E_W/V<2\), the true fundamental \(14\) deficit satisfies \(1\le\beta(1-\cos2\theta)\le3/2\), and each flux deficit obeys \(\beta(1-\cos(2\pi/n^2))\le1/4\). Thus the \(14\) chord strictly dominates, has magnitude comparable to \(\beta^{-1/2}\), and occurs next to every site. At that center \(U\) is a spatially constant scalar comparable to \(\beta^{-1/2}\). There are at least \(d\ge cV/\beta\) actual bare singular values \(\le \varepsilon_0=C e^{-c'N/\beta}\) on the invertible open charts of the cited construction. Shrink one such chart around the folded center if needed. The strict singular margins, original positive collar, positivity of \(p_D\) on a nonempty open set, and the actual uniform two-sided potential bound
\[
 u_0 I\preceq U\preceq C u_0 I,\qquad u_0\asymp\beta^{-1/2}
\]
persist there. No claim of a cutoff-independent open-chart measure is made.

Original \(A-D=\alpha P\) loses at most \(\operatorname{rank}P=r_Q\) of these small singulars. Removing one actual Kramers pair and then adding \(E\alpha^2PE\) in \(B_0\) loses at most \(2+r_Q\) more eigenvalues relative to \(H^2\), so at least \(d-2r_Q-2\) eigenvalues of \(B_0\) are \(\le\varepsilon_0^2\). These are all true finite-field interlacing steps, not assumptions about capture of the multiplied flux modes. For \(u\in[1/2,1]\), put \(e_N=b^{-2}/u_0\asymp\sqrt\beta/b^2\). For a vector \(w\) in that low subspace and \(v=(B_1+x)^{1/2}w\),
\[
 \frac{\langle v,(I-K)v\rangle}{\|v\|^2}
 =\frac{\langle w,(B_0+x)w\rangle}{\langle w,(B_1+x)w\rangle}
 \le C e_N .
\]
Thus \(K\) has at least \(d-2r_Q-2\) actual eigenvalues \(k\ge1-C e_N\). For each associated normalized vector \(v\), using \(U_E\le C u_0I_E\) gives \(k\le C u_0\langle v,R_1v\rangle\). In particular its true seed weight satisfies
\(\langle v,R_1^{p+1}v\rangle\ge\langle v,R_1v\rangle^{p+1}\ge c_p u_0^{-p-1}\).
The genuine Feynman prefactor and the \(u\in[1/2,1]\) interval therefore give on each such real field the **raw** lower
\[
 \frac{p s^p}{b^2}p_A
 \int_{1/2}^1 u^{p-1}
   \operatorname{Tr}\bigl(R_1^{p+1}\mathbf1_{\{1-K\le C e_N\}}\bigr)\,du
 \ \ge\ c_p\,p_A (d-2r_Q-2)e_N^{p+1}.
\]
In particular the actual weighted \(p+1\) near-unit moment has a possible pointwise physical thermal enhancement \(V/\beta\), even though a positive screening comparison itself has a uniform physical trace count. No fieldwise assumption of a uniformly improved \(1-K\) power is valid on this native class. Integrating the displayed lower under the true original law simply includes the true, potentially very small, body probability of the open chart.

The same **critical exponent** already occurs with only a fixed number of low modes. For a thermal-order alternating Cartan field with only \(U_1(x)=\exp(i(-1)^{x_4}\theta\sigma_3)\) nontrivial at \(\theta\asymp\beta^{-1/2}\), the true neutral-color overlap is exactly free AP. A neutral mode with spatial momentum \(2\pi/b\) along one axis and temporal momentum \(\pi/N\) is exactly invisible to the literal \(Q\) because its average along that axis inside each cell is zero. Its neutral spin/momentum sector has at least two Kramers lines, leaving a true \(B_0\) mode of size \(O(b^{-2})\) after one-pair removal. The actual vacuum is regular for a generic choice of this angle in the open interval: the analytic Pfaffian in the angle is nonzero at zero, and its isolated zeros cannot fill the interval. The same \(e_N^{p+1}\) lower then holds with a fixed positive count. This is not a claim of actual infrared divergence; the weight and critical size cancel in this isolated contribution.

## Those many-mode charts are negligible under the true original marked pressure

Let \(\mathcal F_N\) be the entire genuine event of at least \(d\ge cV/\beta\) actual singulars of \(D\) below \(\varepsilon_0\) (the previous open chart is contained in it). Original \(A\) has at least \(d-r_Q\) such small singulars. Bound the other true singulars by \(1+\alpha\), retain the positive exact paired product, and use the continuous raw definition at zeros. On every such field
\[
 p_A\le (1+\alpha)^{6V}\varepsilon_0^{(d-r_Q)_+/2},
 \qquad
 D_2(A)\le b^{-2}(1+\alpha)^{6V}\varepsilon_0^{(d-r_Q-4)_+/2}.
\]
Moreover \(p_A\sum_{j\ge2}\Phi_p(s_j(A)^2)\le C V D_2(A)\) for the physical one-deflated diagonal spectral price \(\Phi_p(s^2)\le b^{-2}s^{-2}\); this includes the exact raw null limit. The normalized pure-gauge integral bound of the cited running-pressure construction is \(\int W d\mu_g/Z_D\le e^{C V}\); the genuine positive contact gives \(Z_A\ge Z_D\). Hence both the **original** body probability and the **raw** \(D_2\) and one-deflated spectral pressure on \(\mathcal F_N\), divided by \(Z_A\), are bounded by
\[
 \exp[-c'' V N/\beta^2+C'V]
\]
for all sufficiently large \(N\), absorbing polynomial prefactors. This controls an actual physical-scale region without an assumption about the normalized prevalence of a fixed frozen gauge example. It does not extend to a field family with only a few arbitrarily soft modes.

There is also a direct upper comparison for the **actual weighted return criterion itself** on the uniform potential part of this region. Whenever \(u_0 I_E\le U_E\le C u_0 I_E\), \(R_1\le u_0^{-1}I\). For any \(K\)-eigenvector with \(k\ge1/2\), \(\langle v,R_1v\rangle\ge (2C u_0)^{-1}\). Therefore
\[
 \frac{\langle v,R_1^{p+1}v\rangle}{\langle v,R_1v\rangle^{p+1}}
 \le (2C)^p .
\]
Diagonal Jensen in the true \(K\) eigenbasis then bounds the complete near-unit upper weight
\(\operatorname{Tr}[R_1^{p+1}\mathbf1_{K\ge1/2}(I-K)^{-p-1}]\)
by \(C_p\operatorname{Tr}R_0^{p+1}\) on this same original field. The \(k<1/2\) part costs at most \(2^{p+1}\operatorname{Tr}R_1^{p+1}\). Integrate the actual Feynman prefactor; the normalized return pressure on the portion of \(\mathcal F_N\) with this potential comparability is thus controlled by its own one-deflated trace and is superexponentially negligible too. This is not a statement about fields without the indicated comparability; the comparability is true for the specified genuine thermal Cartan family.

The engineered native configurations give sharp pointwise warnings but do not defeat the normalized actual law. The remaining problem is the true return pressure of original thermal families with far fewer very soft directions, varying curvature, and their actual marked normalizer. No B08.5 closure or change of score.
