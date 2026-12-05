# The first unresolved source response on the massless Ward family

Issue #305, C14. Li Botao (operator), OpenAI Codex (calculation). The [first variation](terminal_normalization_equivalence.md) fixed the linear source coefficient on all fields. Here the quadratic correction separates into two nonnegative readings of the original measure. Higher corrections admit a finite positive expansion.

Use the full terminal projection $P=Q_b^TQ_b$ of rank $r=12\cdot32^4$ on the sequence $N=32b$. Introduce the polynomial variable $x=t/(1+t)$ for the finite-rank insertion strength $t\ge0$. The physical value $t=1/(bc_b)$ gives $x=2/(b+1)$. At a fixed original field the polynomial in question is
$$
 (1-x)^{r/2}\operatorname{Pf}\!\left(C[D+xP/(1-x)]\right).             \tag{1}
$$
The Pfaffian has degree at most $r/2$ in $t$ by skew rank. Thus (1) extends through $x=1$ as a polynomial. It changes no bare coupling or physical mass.

Use $d=\dim\ker D$, $\Pi_0$ its orthogonal projection and $H=Q_b\ker D$ as in [the zero-mode residue](terminal_spectral_window.md). If $\dim H<d$, (1) vanishes identically. If $\dim H=d$, let $K$ on $H^\perp$ be the orthogonal compression of $Q_b[D^+-(1-\Pi_0)]Q_b^T$. The massless Ginsparg–Wilson circle gives $\operatorname{Re}D^+=1-\Pi_0$ by spectral calculus. The resulting skew-Hermitian part anticommutes with chirality by $D^*=\mathrm{chir}\,D\,\mathrm{chir}$. Both $H$ and $H^\perp$ are invariant under terminal chirality and the antiunitary $v\mapsto\mathrm{spinJ}\,\overline v$. The latter commutes with $K$. Its composition with chirality anticommutes with $K$, preserves each $i\lambda$ eigenspace for real $\lambda$ by antilinearity, and squares to $-1$. The complex multiplicity $\operatorname{mult}(i\lambda)$ is therefore even. Chirality pairs $i\lambda$ with $-i\lambda$.

For $0<x<1$ apply the determinant-lemma residue proof with terminal matrix $1+tQ_b(D+\epsilon 1)^{-1}Q_b^T$. Its kernel residue contributes $t^{d/2}\det_H(Q_b\Pi_0Q_b^T)^{1/2}$. On $H^\perp$ the finite compression is $(1+t)1+tK$, since $Q_bQ_b^T=1$ and $Q_b\Pi_0Q_b^T$ annihilates $H^\perp$. Extracting the scalar, pairing the imaginary eigenvalues and restoring the fine nonzero-mode Pfaffian factor gives (1) exactly as
$$
 x^{d/2}
 \left(\prod_{\substack{\sigma>0\\\mathrm{singular\ values\ of}\ D}}
     \sigma^{1/2}\right)
 \det\nolimits_H(Q_b\Pi_0Q_b^T)^{1/2}
 \prod_{\substack{\lambda>0\\i\lambda\ \mathrm{distinct\ eigenvalues\ of}\ K}}
     (1+x^2\lambda^2)^{\operatorname{mult}(i\lambda)/2}.              \tag{2}
$$
The first product counts multiplicities. Empty products and determinants are one. Continuity in $x$ includes the endpoints. In the untwisted theory $4\mid d$ by the index and chiral degeneracy, so (2) is a polynomial in $x^2$ with nonnegative coefficients at every field.

Multiply (1) by the original gauge weight, integrate, and divide by the original vacuum $Z_0$. At $x=2/(b+1)$ this integrated polynomial equals the original top-word ratio $R_N(\beta)$ divided by $[(1+b^{-1})/2]^{r/2}$. The constant term is one. Coefficients can be integrated individually even at Dirac zero crossings, since (1) expresses each as a finite polynomial in bounded original matrices at fixed cutoff. For fixed $r$ a uniform bound for the physical ratio is therefore equivalent to a uniform bound for **each** integrated coefficient of $x^{2j}$ multiplied by $(2/(b+1))^{2j}$, $1\le j\le r/4$. Positivity gives necessity; summing finitely many terms gives sufficiency.

In particular the coefficient of $x^2$ of the integrated polynomial is exactly
$$
 \frac14\left\langle
   \|Q_b(D^{-1}-1)Q_b^T\|_{\rm HS}^2
          \right\rangle_{\rm vac}
 +\frac1{Z_0}\int_{\substack{\dim\ker D=4\\\dim Q_b\ker D=4}}
 dU\,\prod_p W_\beta(U_p)
 \left(\prod_{\substack{\sigma>0\\\mathrm{singular\ values\ of}\ D}}
 \sigma^{1/2}\right)\det\nolimits_H(Q_b\Pi_0Q_b^T)^{1/2}.             \tag{3}
$$
The first expectation uses the positive vacuum gauge law and is evaluated on invertible fields, a set of full vacuum probability. The Hilbert–Schmidt norm squared is $\operatorname{Tr}(K^*K)$. Each positive $\lambda$ contributes twice its multiplicity to this trace with weight $\lambda^2$, giving the factor $1/4$ in (3). The second term is the leading coefficient from $d=4$; larger kernels start at $x^4$ or higher. At $d=4$ the chiral index may be $-4,0,4$ and all detected fields are retained.

Uniform boundedness of the first term of (3) multiplied by $(2/(b+1))^2$ suffices for every normalized two-row reading at this resolution. Indeed at $d=0$ the ordered two-gluino covariance for the positive Berezin exponent is $-[(1+b^{-1})/2] C_{\rm terminal}^{-1}-b^{-1}Q_b(D^{-1}-1)Q_b^T C_{\rm terminal}^{-1}$. The first possible saturation on a singular field has degree at least four. For unit rows and a spectator bounded by one, the absolute two-row reading is bounded by $(1+b^{-1})/2+b^{-1}\langle\|Q_b(D^{-1}-1)Q_b^T\|_{\rm HS}^2\rangle_{\rm vac}^{1/2}$ by Cauchy–Schwarz. The unknown second moment and the detected four-mode integral in (3) are separate necessary tests for C14. Neither has been bounded along the massless Ward family.
