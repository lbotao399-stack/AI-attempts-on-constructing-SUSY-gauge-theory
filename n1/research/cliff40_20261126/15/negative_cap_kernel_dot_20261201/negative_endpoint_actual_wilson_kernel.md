# Exact low-plaquette Wilson kernel at each negative bare mass

December 1, 2026. Dot, independent Direct Ward lane. This note identifies a precise obstruction to copying the uniform positive-mass inverse estimate into B08.3.3. It leaves the original Wilson action, weight, fermion boundary conditions, physical source and score unchanged. It is not an integrated sign counterexample.

**Frozen input.** The original dimensionless Wilson matrix, orientation and shift convention are those of [Current and Ward, equations (1)–(3), (9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md), commit 255e23b6e4dfc9ea0522f70b12f82e95eaeb534a, file Git blob 05529a8a27a14f7d99d927dc5f1daac5a51e85f5. The shift transports the full spinor from \(x+\hat\mu\) back to \(x\) by \(\operatorname{Ad}U_{x,\mu}\), not its inverse. The lower endpoint and fixed running data are those of [PR #239, equations (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_defect_20261201/mass/complete_heavy_mass_polynomial_margin.md). The pointwise result below holds at any gauge coupling.

Use the original \(SU(2)\) fundamental generators \(T_j=-i\sigma_j/2\), and write the adjoint of \(e^{\theta T_j}\) as the right-handed rotation \(R_j(\theta)\) in real color space. For the original forward adjoint parallel shift \(\mathcal T_\mu\) the dimensionless Wilson matrix has the form
\[
 D_W(m)=mI+\sum_{\mu=0}^3\left[
 I-\frac{\mathcal T_\mu+\mathcal T_\mu^{-1}}2
 +\gamma_\mu\frac{\mathcal T_\mu-\mathcal T_\mu^{-1}}2
 \right].
\]
The conclusion is independent of reversing the common kinetic sign. The links are periodic; the temporal gluino has the original antiperiodic seam.

## Explicit field and eigenvector

For any \(0<\epsilon\le1/2592\), choose the unique \(\theta\in(0,\pi/2)\) with \(1-\cos\theta=\epsilon\), and let \(\alpha=\pi/N\). At every site use the same four links
\[
 U_0=e^{\alpha T_3},\qquad U_1=e^{\theta T_1},\qquad
 U_2=e^{\theta T_2},\qquad U_3=I .
\]
These are permitted periodic links, with no twist imposed on the gauge bundle. Let \(v=e_1+i e_2\), and let \(u\ne0\) be a spinor in \(\ker(\gamma_1+i\gamma_2)\). That null space has dimension two: \(J=i\gamma_1\gamma_2\) is a Hermitian involution, anticommutes with \(\gamma_1\), and \((\gamma_1+i\gamma_2)^\dagger(\gamma_1+i\gamma_2)=2(I+J)\). Set
\[
 \psi(x)=e^{i\pi x_0/N}\,u\otimes v ,
\]
with zero spatial momentum. This is exactly antiperiodic across the original seam. With the stated generators \([T_j,T_k]=\varepsilon_{jk\ell}T_\ell\), so the adjoint generator for axis 3 is \(v\mapsto e_3\times v\), and \(e_3\times(e_1+i e_2)=-i(e_1+i e_2)\). Since \(R_3(\alpha)v=e^{-i\alpha}v\), the full forward and backward temporal shifts both act as identity on \(\psi\). The third spatial shifts are trivial as well. The other two spatial shifts give the color identities
\[
\begin{aligned}
 \left[I-\tfrac12(R_1+R_1^{-1})\right]v&=(1-\cos\theta)i e_2,\\
 \left[I-\tfrac12(R_2+R_2^{-1})\right]v&=(1-\cos\theta)e_1,\\
 \tfrac12(R_1-R_1^{-1})v&=i\sin\theta\, e_3,\qquad
 \tfrac12(R_2-R_2^{-1})v=-\sin\theta\, e_3 .
\end{aligned}
\]
The summed kinetic term is \(i\sin\theta(\gamma_1+i\gamma_2)u\otimes e_3=0\). Therefore
\[
 \boxed{D_W(m)\psi=(m+1-\cos\theta)\psi.}
\]
In particular \(D_W(-\epsilon)\) has a kernel. The opposite antiperiodic momentum, color \(e_1-i e_2\), and \(\ker(\gamma_1-i\gamma_2)\) give another independent two-dimensional null space. Thus the complex nullity is at least four; no claim that it is exactly four is necessary.

## Exact plaquette sizes and absence of a uniform inverse even on invertible fields

For orthogonal rotation axes, the fundamental trace of the commutator of \(e^{aT_j}\) and \(e^{bT_k}\) is \(2[1-2\sin^2(a/2)\sin^2(b/2)]\). Indeed the fundamental exponential is \(\cos(a/2)I-i\sin(a/2)\sigma_j\), but it conjugates the color axis by the *full* angle \(a\). The scalar part of the rotated second factor times the inverse second factor is \(\cos^2(b/2)+\sin^2(b/2)(R_j(a)e_k)\cdot e_k=\cos^2(b/2)+\sin^2(b/2)\cos a\), which is the asserted expression. Thus all plaquettes of the field are small:
\[
 1-\tfrac12\operatorname{tr}U_{12}=\epsilon^2/2,\qquad
 1-\tfrac12\operatorname{tr}U_{01}
 =1-\tfrac12\operatorname{tr}U_{02}
 =\epsilon\sin^2(\pi/(2N)),
\]
and the other planes have zero defect. If \(\epsilon_N=b/\beta_N\) on the eventual cap, these bounds are \(O(\beta_N^{-2})\) and \(O(1/(\beta_N N^2))\) respectively. Hence even such an all-plaquette smallness restriction does not imply an inverse gap for the *original bare matrix*. This does not contradict a lower bound on a separately defined transformed or blocked mass.

Hold \(m=-\epsilon\) and \(U_0\) fixed, varying the common spatial angle \(\theta'\). The same vector is an exact eigenvector with eigenvalue \(-\epsilon+1-\cos\theta'\). At \(\theta'=0\) all links commute and are flat. Fourier and color diagonalization shows invertibility there: a zero would require all effective momentum sines to vanish and \(m=-2k\) for an integer \(k\ge0\), impossible for this strictly negative cap mass. The finite determinant is analytic in \(\theta'\), hence nonzero at arbitrarily close \(\theta'\ne\theta\). Along such invertible fields,
\[
\|D_W(-\epsilon;\theta')^{-1}\|
 \ \ge\ |-\epsilon+1-\cos\theta'|^{-1}\ \longrightarrow\infty .
\]
The compact gauge weight has no hard exclusion of neighborhoods of these field choices. This is a fixed-field obstruction, not a bound on a Pfaffian-weighted inverse integral. In particular the polynomial Pfaffian cofactors and original source insertions remain well-defined across the singular set. The nullity bound even implies the vacuum Pfaffian and every two-deleted Pfaffian minor vanish at these exact fields: \(\operatorname{rank}(CD_W)\le12N^4-4\), and deleting rows and columns cannot raise rank. This does not remove the full four- or higher-gluino insertions, nor imply an integrated result. The complete actual negative endpoint, and the same-mass sign or residual, still require signed integrated estimates. The companion exact symbolic check uses the original shift and Clifford matrices on the constant Fourier sector; no four-dimensional gauge integral is evaluated.

### Relation to known curved-field gaps

The sufficient gap in [PR #161, curved fields, equations (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/team_20261124/c14/negative_mass_spectrum/curved_fields.md) uses **operator** curvature \(\max_p\|I-\operatorname{Ad}(U_p)\|\le\epsilon/120\), not a fundamental trace-defect bound of order \(\epsilon\). If a fundamental \(SU(2)\) plaquette has defect \(d=1-\frac12\operatorname{tr}U\), its adjoint norm is \(2\sqrt{2d-d^2}\). For our 12-plane, \(d=\epsilon^2/2\) gives exactly \(2\epsilon\sqrt{1-\epsilon^2/4}>\epsilon/120\). Our field is therefore outside that stronger small-operator-curvature domain. Its original gauge Boltzmann exponent is \(-\beta_NN^4[\epsilon^2/2+2\epsilon\sin^2(\pi/(2N))]\): the construction does not estimate how much neighborhood weight it receives or whether its integrated contribution is significant.
