# Exact physical-source matching and dyadic identity for the anchored two-mass marker

Use the original admitted AP overlap \(D\) with \(\Gamma^TC=C\Gamma\), \(D^\dagger=\Gamma D\Gamma\), and its canonical massive \(D_m=m+(1-m)D,\ G_m=D_m^{-1}\). All fields, raw positive \(p_W=\mathrm{Pf}(\mathcal C[D+W])\), charge orientation, and marked shell \(\mathcal E\) are the ones in the anchored local reduction. The two masses below are used to evaluate actual probe propagators on the same original field; they do not resample or change the anchored gauge law.

## Fit to the true physical opposite-chiral source, including block contacts

For constant \(0<m<1\), the [original local mass source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fd88b0ee9bd0fd9a021c793f6ba4911b25dcc907/n1/research/overlap_adjoint_20261205/local_mass_spurion_full_sources.md) writes the physical \(\psi=\lambda+\chi\) source polynomial as the positive-exponent Majorana \(\lambda\) Gaussian with slot \((1-m)^{-1/2}\eta\), times its exact auxiliary factor \(\exp[-\eta^TC^{-1}\eta/(2(1-m))]\). At positive mass the normalized quadratic exponent is consequently
\[
 \frac12\eta^T\frac{G_m-I}{1-m} C^{-1}\eta .
\]
In this convention the **ordered** two-field contraction is its negative matrix; the two signs cancel in the mixed Gram below. Define
\[
 O_m=\frac{G_m-G_m^\dagger}{2(1-m)}.
\]
The opposite-chirality block of the physical exponent is \(O_m C^{-1}\): \(\Gamma\)-even components of \(G_m-I\) do not contribute, \(\Gamma C^{-1}\Gamma^T=C^{-1}\), and \(\Gamma G_m\Gamma=G_m^\dagger\). This is an exact chirality selection, not dropping the contact of a full source.

The same statement is valid after applying the actual fine-source row pullbacks \(\xi=\sum_j b_j^{-1/2}Q_j^T\eta_j\), as a pointwise source identity on their common field. The physical block noise and the cross-depth axial subtraction in the [axial blocking contact law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fd88b0ee9bd0fd9a021c793f6ba4911b25dcc907/n1/research/overlap_adjoint_20261205/axial_block_contacts.md) are matrices proportional to \(C_i^{-1}Q_iQ_j^T\), with the original coefficients and transports. They are chirality-even because every \(Q_i\) intertwines the two chiralities and the charge. The opposite-chiral block of these contacts vanishes exactly, **including their actual fine-link derivatives** (the derivative of the intertwining equality remains an intertwiner). This does not silence the literal derivatives of \(Q_i O_m Q_j^T\) or of the other chiral blocks; they must be retained. This argument is for fixed row maps independent of the probe mass, as in the original block history. No equality between a sum over full fine sinks and a sum over coarse terminal sinks is asserted.

Write \(A=D^\dagger D\), \(S=(D^\dagger-D)/2\). The exact circle gives \(S^\dagger S=A(1-A)\), and
\[
 O_m=S[m^2+(1-m^2)A]^{-1}.
\]
Let \(F_m=\Re G_m-I\), fixed \(0<\theta<1\), and \(c_m=\theta(1-m)/(1-\theta m)\). The two-mass contrast in the previous anchored reduction satisfies the exact operator identity
\[
 \mathcal B_m=\frac{F_m-c_mF_{\theta m}}m
             =(1-m)(1-\theta^2)\, O_m^\dagger O_{\theta m}.
\]
Indeed both sides have scalar multiplier
\((1-m)(1-\theta^2)s^2(1-s^2)/[(m^2+(1-m^2)s^2)(\theta^2m^2+(1-\theta^2m^2)s^2)]\).
All functions are of the same \(A\), hence the right hand side is positive despite the different probe masses. It kills the actual zero modes. The desired local shell test is therefore
\[
 Z_0^{-1}\int_{\mathcal E}p_W\,\operatorname{Tr}(W_- \mathcal B_m)\,d\mu_g
 =\frac{(1-m)(1-\theta^2)}{Z_0}\int_{\mathcal E}p_W\,
 \langle O_mW_-^{1/2},O_{\theta m}W_-^{1/2}\rangle_{\rm HS}\,d\mu_g .
\]
The columns on the right are true opposite-chirality physical-source covariances from the actual anchor, summed over the full fine sink spin/color/site, with the unitary charge convention absorbed in the source columns. This is an exact native **two-probe estimating mark** in the raw \(p_W\) shell. It is not a four-point function of a single Grassmann species, not a product of two independently weighted partition derivatives, and not a relative signed Ward scalar. Replacing the fine sink identity by a coarse \(Q^\dagger Q\) gives a different two-root response. For the raw Pf marker itself the congruence construction of OVERLAP_ANCHORED_LOCAL_TWOMASS_SHELL_REDUCTION.md remains valid even on original zero fibres.

## Exact positive dyadic occupancy disintegration

Define
\[
 {\cal A}_m=m^2(1-A)[m^2+(1-m^2)A]^{-1}.
\]
On all original fields it decreases as \(m\downarrow0\) to \(P_{\ker D}\). Direct subtraction gives
\[
 {\cal A}_m-{\cal A}_{\theta m}
   =\frac{m^2}{1-m}\mathcal B_m .
\]
Consequently with \(m_j=\theta^j m_0\),
\[
 {\cal A}_{m_0}-P_{\ker D}
 =\sum_{j=0}^{K-1}\frac{m_j^2}{1-m_j}\mathcal B_{m_j}
    +({\cal A}_{m_K}-P_{\ker D}),
\]
a sum of positive operators with monotone convergence as \(K\to\infty\). All positive weighted traces can be integrated against the same raw \(p_W\) shell, including exact-zero sectors. The last term is the actual deepest nonzero remainder; it cannot be deleted with a finite-scale contrast bound. For \(m_0\le1/2\), on \(0<s\le m_0\), \({\cal A}_{m_0}(s)\ge c\). Thus the true anchored local cumulative weight \(Z_0^{-1}\int_{\mathcal E}p_W\,\mathrm{Tr}[W_-1_{\{0<|D|\le m_0\}}]\) is at most a constant times the full dyadic sum of physical two-probe marks with weights \(m_j^2/(1-m_j)\). A uniform bound on these marks \(\le C P_0 m_j^{-1+\delta}\) gives \(O(P_0 m_0^{1+\delta})\). Conversely that cumulative bound at all adjacent scales implies the two-probe bound: on the low part \(|\mathcal B_m|\le C m^{-2}\); upper dyadic singular shells cost \(C s^{-2}\), whose geometric sum converges relative to \(m^{-1+\delta}\) when \(0<\delta<1\). For a finite physical test, the one-scale clip criterion from the prior note needs only one actual mark and is weaker than control of this entire deep dyadic remainder.

No proof of the anchored anti-concentration norm, two-root transfer, or signed physical Ward lower bound is extracted from these exact identities. No score claim.

## Marked coarse capture instead of whole-spectrum capture

For a normalized actual coarse row map \(Q\), \(\mathcal B_m\asymp O_m^\dagger O_m\) by the same scalar circle estimate. Put \(Y=O_m1_{\{|D|<\eta\}}W_-^{1/2}\). On any original root event where \(\|QY\|_{\rm HS}\ge\kappa\|Y\|_{\rm HS}\), use \(\|O_m1_{\{|D|\ge\eta\}}\|\le C/\eta\) and triangle to obtain
\[
 {\rm Tr}(W_-\mathcal B_m)\le C_\theta\kappa^{-2}
   [\,\|QO_mW_-^{1/2}\|_{\rm HS}^2+\eta^{-2}{\rm Tr}W_-\,].
\]
The coarse term is the actual opposite-chiral physical source row, with its fixed physical dilation restored when reporting it. On failure of this **marked row** capture, the cost is at most \(Cm^{-2}{\rm Tr}W_-\) times the true bad-event pressure in the same raw \(p_W\) shell. No lower bound on capture is known. This only asks capture of the source-excited matrix, not injection of the entire moderate soft spectral cluster into fixed coarse rank (which can be dimensionally impossible). The high tail costs \(\eta^{-2}\); taking \(\eta\) itself at the physical \(b^{-1}\) scale without another estimate is not useful.
