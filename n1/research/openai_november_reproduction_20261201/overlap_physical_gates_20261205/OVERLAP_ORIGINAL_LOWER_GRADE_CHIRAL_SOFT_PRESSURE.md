# Native lower-grade source budget: exact opposite-chirality soft pressure through zero sectors

Use the original AP overlap \(D\), positive fixed patch anchor \(W=J^2\succ0\) at each finite cutoff, and the true selected normalized terminal Q row of one chirality (write plus). \(W\) is compatible with the original Majorana structure and commutes with \(\Gamma\); it is not replaced by a one-chirality or auxiliary measure. Let \(p_W=\operatorname{Pf}(\mathcal C[D+W])\) in the original positive charge normalization. The square-root factor in the original source polynomial \(p_W\det_{\mathbb H}(I+t\,Q(D+W)^{-1}Q^\dagger)\) is the actual rooted estimating numerator under study. The trace below is its genuine first-degree term, not a contact-substituted Ward scalar.

## Positive chiral elimination at every actual field

For \(m>0\), write \(G_m=D_m^{-1}\) in original chirality block form
\[
 G_m=\begin{pmatrix}R_+&L_m\\-L_m^\dagger&R_-\end{pmatrix}.
\]
Here \(R_\pm\) are the positive chirality blocks of \(\operatorname{Re}G_m\), because \(\Gamma G_m\Gamma=G_m^\dagger\). The original GW circle gives the identity
\[
 \operatorname{Re}G_m
 =I+\frac{m(1-m)(1-|D|^2)}{m^2+(1-m^2)|D|^2}.
\]
At \(m>0\) solve \((I+G_m W)x=G_m(u,0)\). The lower equation eliminates \(x_-\) using \(I+R_-W_-\), and the upper equation becomes \([I+A_+W_+]x_+=A_+u\), where
\[
 K_{-,m}=(W_-^{-1}+R_-)^{-1},\qquad
 A_+=R_++L_m K_{-,m}L_m^\dagger .
\]
Thus the original \([(D_m+W)^{-1}]_{++}=(A_+^{-1}+W_+)^{-1}\) exactly. The two off-diagonal entries of \(G_m\) have opposite skew sign; their elimination supplies the **plus** \(L K L^\dagger\). On an invertible massless field \(R_\pm=I\); the bare same-chirality contact is the identity, and all propagation-driven enhancement is in the actual opposite-chirality anchor. This does not set \(W_-=0\) in the application.

For exact zero sectors let \(K_\pm=\ker D\cap H_\pm\), \(H_{\pm,*}=H_\pm\ominus K_\pm\), and \(S_{W_\pm}\) the Schur complement of \(W_\pm\)'s null block (empty null block gives \(S_{W_\pm}=W_\pm\)). \(L_m\) vanishes on \(K_-\) and maps into \(H_{+,*}\); it tends to \(L_0\), the plus-minus block of the genuine inverse on \((\ker D)^\perp\) extended by zero. On each chirality the \(R_\pm\) null block is \(m^{-1}\), and the complementary block tends to identity. Thus \(K_{-,m}\) tends to \(K_-^{\mathrm{reg}}=S_{W_-}(I+S_{W_-})^{-1}\) embedded on \(H_{-,*}\) and zero on \(K_-\); indeed the limit is the inverse of the compressed \(W_-^{-1}+I\) there, and block inverse of \(W_-\) gives the stated Schur complement. \(0\preceq K_-^{\mathrm{reg}}\preceq W_-\) by the massive inequality and continuity. Set
\[
 B_+=I_{H_{+,*}}+L_0K_-^{\mathrm{reg}}L_0^\dagger .
\]
Then \(A_+^{-1}\to0\oplus B_+^{-1}\). This is a finite-volume fieldwise limit, not a limiting vacuum-density division. For source row \(Q\), set \(U=Q|_{K_+}\), \(V_+=Q|_{H_{+,*}}-U W_{00,+}^{-1}W_{01,+}\), and \(X_{\rm null}=U W_{00,+}^{-1}U^\dagger\) (empty null gives zero). Block inversion of \(W_++(0\oplus B_+^{-1})\) proves the actual terminal matrix
\[
 T=X_{\rm null}+V_+(B_+^{-1}+S_{W_+})^{-1}V_+^\dagger.
\]
It is defined even when the bare massless vacuum vanishes at positive-bare-measure sectors. If the selected terminal chirality is minus, interchange the labels, with the same norm formulas.

## Genuine weighted lower-grade pressure and retained target

Since \((B_+^{-1}+S_{W_+})^{-1}\preceq B_+\), the genuine first coefficient in quaternionic trace units satisfies
\[
 e_1(T)\le e_1(X_{\rm null})+
 \tfrac12\|V_+\|_{\rm HS}^2+
 \tfrac12\|V_+ L_0 (K_-^{\mathrm{reg}})^{1/2}\|_{\rm HS}^2 .
\]
Importantly, \(V_+\) may be nonlocal but its coefficient envelope does not require a new arbitrary inverse cost:
\[
 \|V_+\|_{\rm HS}^2
 \le 2r_{\mathbb C}+4\|W\|\,e_1(X_{\rm null}).
\]
Indeed \(W_{10,+}W_{00,+}^{-1}W_{01,+}\preceq W_{11,+}\) from positivity, so \(\|W_{00,+}^{-1/2} W_{01,+}\|^2\le\|W\|\). Multiply by the true \(U W_{00,+}^{-1/2}\) Hilbert–Schmidt norm and square the two summands with factor 2. The resulting null term is exactly the true first saturated null pair pressure already present in the root's Feshbach split, not a fabricated anchoring norm.

Split \(L_0=L_h+L_\ell\) by the original spectral cutoff \(|D|\ge\eta\) on the **nonzero complementary** subspace before taking the chirality cross block. The projectors commute \(\Gamma\) and preserve Kramers pairs. Then \(\|L_h\|\le\eta^{-1}\), so the hard part of the last trace is at most \(C\eta^{-2}(\,r_{\mathbb C}+\|W\|e_1(X_{\rm null}))\), using \(K_-^{\rm reg}\preceq W_-\), and the soft part retains the complete \(V_+L_\ell (K_-^{\rm reg})^{1/2}\). The factor-two cost of splitting the squared norm is harmless. For the original normalized gauge integral restricted to any actual shell \(\mathcal E\), let \(P_0=\int_\mathcal E p_W\,d\mu_g/Z_0\) and \(P_{\rm null}=\int_\mathcal E p_W e_1(X_{\rm null})\,d\mu_g/Z_0\). Then with true strength \(t\)
\[
 t\int_\mathcal E p_W e_1(T)\,d\mu_g/Z_0
 \le C\,\frac{t}{\eta^2}(P_0+P_{\rm null})+
 C t\int_\mathcal E p_W\|V_+L_\ell(K_-^{\rm reg})^{1/2}\|_{\rm HS}^2\,d\mu_g/Z_0 .
\]
Here \(0<\eta\le1\), and \(r_{\mathbb C},\|W\|\) are fixed or uniformly bounded. All denominators are the original \(Z_0\), including on physical zero fibers. The coefficient \(t/\eta^2\) tends to zero at the running scale, but the budget does **not** bound \(P_0,P_{\rm null}\), or the genuine cross-chiral deep propagation. In particular it cannot by itself show a signed Ward endpoint, a quartic-only relative error, or a score increment.