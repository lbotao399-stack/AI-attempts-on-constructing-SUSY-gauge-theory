# Coefficientwise positivity of actual overlap on-site mass probes

Scoped new finite-measure supplier toward C14 and B08.5. All fields, the original collar, AP seam, and raw source histories are preserved. This gives a useful positive family of local mass/contact insertions and normalized inequalities. It does not by itself bound the total physical infrared correction or identify an interacting continuum limit.

Use the fixed orientation, \(\mathrm{chir}\), \(C\), and quaternionic antiunitary \(\mathrm{spinJ}\mathsf K\) of the actual adjoint overlap. At \(0<m<1\) augment the original \(\lambda\) with the unit \(-C\) auxiliary Grassmann insertion \(\chi\), as in the established onsite axial source identity. Put \(\psi=\lambda+\chi\), so the contact-subtracted covariance multiplying the fixed \(C^{-1}\) is
\[
 X_m=D_m^{-1}-I=(1-m)(1-D)D_m^{-1}.
\]
Let \(P_\alpha\) be any mutually orthogonal rank-two coordinate pairs consisting of one Kramers pair at a given site, color, and chirality. This describes a gauge-covariant generating polynomial when the variables of the three color pairs are identified; unequal color variables are only polarization before the genuine invariant insertion. A pair invariant under \(C\) and the antiunitary is enough for the same claim as a fieldwise algebraic fact. Denote \(B=\sum_\alpha b_\alpha P_\alpha\). Add the actual ordered local scalar probe \(\tfrac12\psi^T C B\psi\) inside this single doubled representation, and divide only by the constant auxiliary normalization. Let \(G_U(m,\boldsymbol b)\) be its unnormalized finite polynomial; at \(\boldsymbol b=0\) it is the original unsourced Pfaffian. In particular all source contacts can still be recovered by the inverse contact multiplier. The extra variable is not an extra physical fermion.

**Theorem.** For every originally admitted field, every coefficient of the multiaffine polynomial \(\boldsymbol b\mapsto G_U(m,\boldsymbol b)\) is real nonnegative at \(0\le m<1\), including saturated configuration zero sectors at \(m=0\). For \(m>0\), if \(S\) is a finite set of the pairs and \(X_{m,S}=P_S X_m P_S|_{\mathrm{ran}P_S}\), the raw \(b_S\) coefficient divided by \(\mathrm{Pf}(CD_m)\) equals the nonnegative real square root of \(\det X_{m,S}\). The orientation is fixed globally by the identity covariance, not by configuration magnitudes. For \(0<m<1\) this coefficient ratio is bounded by \(((1-m)/m)^{|S|}\).

**Proof.** Each \(b_\alpha\) tests a decomposable two-form, so the polynomial is multiaffine. At invertible mass the Gaussian determinant lemma says the normalized generating polynomial squares to \(\det(I+B X_m)\): use the block Gaussian matrix of the full doubled integral and the linear map \(\psi\), or complete its square. In the selected variables with all nonselected variables zero, the top coefficient of this squared determinant is exactly \(\det X_{m,S}\), by block elimination and picking the highest power of each rank-two projector. The coefficient is a Pfaffian of the normalized Gaussian covariance restricted to the selected pair space, with the orientation in which \(X=I\) gives polynomial \(\prod_\alpha(1+b_\alpha)\).

The spectrum \(d\) of the normal GW operator satisfies \(\operatorname{Re}d=|d|^2\). For its scalar resolvent,
\[
 \operatorname{Re}\frac{1-d}{m+(1-m)d}
   =\frac{m|1-d|^2}{|m+(1-m)d|^2}\ge0 .
\]
Thus \(X_m\) is accretive and so is every compression \(X_{m,S}\). Its underlying transpose identity \(X_m^T C=C X_m\) and the quaternionic reality condition survive compression because the pair projection commutes with \(C\), \(\mathrm{spinJ}\), and complex conjugation. These conditions imply the real coefficients of the oriented selected Pfaffian. Replace \(X_{m,S}\) along the homotopy \((1-u)I+u X_{m,S}\); at \(u<1\) strict accretivity implies invertibility, so that oriented real coefficient cannot change from its positive value 1. At \(u=1\) take continuity. The norm bound follows from \(\|1-D\|\le1\), \(\|D_m^{-1}\|\le m^{-1}\), and the determinant bound on the \(2|S|\) dimensional space. The full original raw multiplied polynomial \(G_U\), not its expression as a quotient, depends polynomially on \(m\), so continuity applies at \(m=0\) including exactly vanishing original Pfaffians. Positive original gauge weights then preserve all these coefficient signs.

**Consequences for actual finite-volume source comparisons.** With independent normalized Haar/collar integration, every invariant local scalar activity also has nonnegative coefficients, since it is obtained by identifying variables. For nonnegative activities \(b_\alpha\) any mixed derivative on distinct chosen pairs is nonnegative at all other nonnegative activities, and its one-sided coefficient can be bounded by the true positive scalar ratio of a partition with just those mass insertions:
\[
 0\le \frac{[b_S]G_N(m,\boldsymbol b)}{Z_N(m)}
 \le \frac{G_N(m,b\,{\bf1}_S)}{b^{|S|} Z_N(m)}\qquad (b>0).
\]
This continues at \(m=0\) whenever the original full \(Z_N(0)>0\), including physical AP B08. It is stronger than a modulus comparison with a substitute mass matrix: the weight is the actual contact-subtracted mass generating functional and all its monomial coefficients are positive. It does not say that arbitrary mixed current coefficients have either sign. The actual partition ratio at physical resolution still needs a nonextensive or source-relative upper estimate as \(N\to\infty\). No change to a score.


## Opposite-chirality saturation and the physical susceptibility

At \(m=0\) on an invertible field \(X_0=D^{-1}-I\) is anti-Hermitian and anticommutes with chirality. For one positive-chirality Kramers pair \(\alpha\) and one negative-chirality pair \(\beta\), its compression is
\[
 \begin{pmatrix}0&A_{\alpha\beta}\\-A_{\alpha\beta}^\dagger&0\end{pmatrix}.
\]
The \(2\times2\) intertwiner \(A_{\alpha\beta}\) is quaternionic, hence \(|\det A_{\alpha\beta}|=\frac12\|A_{\alpha\beta}\|_{\mathrm F}^2\). The true raw \(b_\alpha b_\beta\) coefficient is consequently the original massless Pfaffian times this squared matrix block, not an absolute expectation substituted for the Pfaffian. On singular fields the source coefficient is the actual continuous polynomial and retains zero-mode saturation, which may be nonzero even when the Pfaffian is zero. Same-chirality coefficients are zero on the invertible field; on singular fields they can saturate the mod-four index. All imputed coefficients here are genuine original source polynomial coefficients after restoring the known contact.

For a uniform activity \(B=bI\), the exact generating polynomial is \(\mathrm{Pf}(C D_{m+(1-m)b})\). The Gaussian determinant lemma identifies the squares off the singular sector, where both polynomials agree at \(b=0\); the fixed sign follows as polynomial identity and extends by continuity at \(m=0\). Thus the sums over unordered pairs of the nonnegative raw quadratic coefficients at \(m=0\) equal \(\frac12 Z_N''(0)\) under the same original Wilson/collar integration. Let \(\mathcal P_\pm(A)\) denote the chirality-projected localized Kramers pairs in a set \(A\) of sites, with the color-pair variables summed to make the output invariant. Translation invariance (on the AP torus, the local parity-even probes are translationally covariant) implies for any second set \(B\)
\[
 0\le \sum_{\alpha\in\mathcal P_+(A),\ \beta\in\mathcal P_-(B)}
        \frac{[b_\alpha b_\beta]G_N(0,\boldsymbol b)}{Z_N(0)}
    \le \frac{|A|}{|\Lambda|}\frac{Z_N''(0)}{2Z_N(0)}.
\]
Indeed, sum the second endpoint over the entire torus; the positive-first-endpoint contribution is independent of the site and at most the complete quadratic coefficient, since every unordered opposite-chirality pair appears exactly once in this sum. This reduces an actual source-local infrared sufficient comparison to a raw positive physical susceptibility, without discarding saturated quartets. It does not assert that this susceptibility scales weakly enough, that arbitrary clover reader phases are positive, or that positivity controls the full source hierarchy after RG.
