# The one-loop threshold for all complex roots of the Wilson mass polynomial

At a fixed gauge field let $P(m)$ be the full thermal adjoint Wilson–Majorana Pfaffian regarded as a polynomial in the complex scalar bare mass $m$. On $V=N^4$, $\beta=4\log N/K$, $K>0$, let the real sea mass tend to zero and let $F_j$ be the original undivided degree-$2j$ source comass, $j=o(V)$. Write $b_{\rm pole}=-\beta m_{\rm pole}^{(1)}$ for the exact integral in [the Dirac-constrained Maxwell estimate, (1)](critical_mass_dirac_maxwell_edge.md). For every fixed $0<b<b_{\rm pole}$,
$$
 \mathbb E_{F_j}\#\{m:P(m)=0,\ \operatorname{Re}m\ge-b/\beta\}
                   =o(V/\beta^2).
$$
The count includes all nonreal and real zeros with their algebraic multiplicities on the entire half-plane. For each $a>0$ the unnormalized $F_j$ weight of at least $aV/\beta^2$ such roots divided by the original signed sea vacuum is at most $e^{-c_a V}$ for all large $N$. Consequently the sum of their depths $(b/\beta+\operatorname{Re}m)_+$ has expectation $o(V/\beta^3)$ and a strict volume tail above every fixed positive multiple of $V/\beta^3$. Counting all sign reversals on $[-b/\beta,0]$ obeys the same count bound.

**Shifted local constraint.** Write $D_0$ for the fine Wilson matrix at mass zero and $W=(D_0+D_0^*)/2$. Choose $b<b_1<b_2<b_{\rm pole}$ and a sufficiently large fixed $\lambda$ so that the scalar coefficient in [the stationary Dirac calculation, (8)](critical_mass_dirac_maxwell_edge.md) exceeds $b_2$. For real fixed $\alpha$ use the nonnegative form
$$
 W+\lambda(D_0-i\alpha/\sqrt\beta)^*(D_0-i\alpha/\sqrt\beta).
$$
For a cube of $l^4$ vertices drop the crossing $W$ bonds and keep only squared Dirac rows at the interior vertices. At fixed $l$, expand a constant spin-color vector $v$ by a first-order vertex correction $\xi/\sqrt\beta$. Its first-order edge field is $s=d\xi+Kv$, with $Kv$ the linearized adjoint bond times $v$. The leading scaled box quadratic form minimized over $\xi$ is
$$
 l^{-4}\left(\|s\|^2/2+\lambda\|L_{\rm int}s-i\alpha v\|^2\right).
$$
Indeed the new scalar shift on the constant is $-i\alpha v/\sqrt\beta$, and on its first-order correction it contributes only at second order. The fixed flat gap on the complement and the uniform finite-chart remainder give the identical Schur justification. In a fixed tree frame its leading matrix is a polynomial of degree at most two in the finitely many rooted Maxwell curls, for each $\alpha$.

Only a lower bound is needed as $l\to\infty$. Use the unshifted dual flux $J_l$ and row test $z_l$ of [the box estimate, (5)](critical_mass_dirac_maxwell_edge.md), with $y_l=J_l-L_{\rm int}^*z_l$. Completing both squares with these same tests adds just $2l^{-4}\operatorname{Re}(-i\alpha v,z_l)$ to the previous lower. The site flux $z_l$ is the interior restriction of the centered stationary linear Gaussian field $\lambda Ls_*$. Its covariance is absolutely continuous, so its spatial-temporal cube average tends to zero in mean square by Fourier decay. The truncation and boundary errors for $J_l$ are the ones in that proof. Both the stationary trial and its flux depend complex-linearly on $v$. Polarizing the dual quadratic lower on a finite spin-color basis therefore bounds its errors uniformly on the unit sphere. In particular the probability that the smallest shifted limiting box eigenvalue is at most $b_2$ tends to zero with $l$. This argument works simultaneously at any finite set of fixed shifts.

For a tiling mark those cubes whose smallest shifted box eigenvalue is at most $b_2/\beta$, adding uncovered sites. The full shifted form dominates $(b_2/\beta)\mathbf1_{\rm unmarked}$. At any specified small positive density the event that the translation average of these marked fractions exceeds that density costs $e^{-cV}$ under the pure gauge law, after choosing $l$ large and then $N$ large. Indeed the fixed box expansion, the bounded Lipschitz majorant of its lowest limiting eigenvalue, and the separate action bound for nonpositive-real plaquettes are exactly the tests in the Dirac calculation. One may use an intermediate coefficient strictly between $b_2$ and the stationary scalar. The [source and signed transfer of this strict rate](arbitrary_sea_rough_low_modes.md) holds for every $j=o(V)$.

**Invariant spans of nonnormal roots.** Write $z=-m$ for an eigenvalue of $D_0$. The [numerical disk and determinant multiplicity](wilson_mass_polynomial_edge.md) give $|z|^2\le8\operatorname{Re}z$ and twice the Pfaffian multiplicity. It suffices to cover $0\le\operatorname{Re}z\le b/\beta$, $|\sqrt\beta\operatorname{Im}z|\le\sqrt{8b}$. Split the latter fixed interval into finitely many disjoint bins of radius at most $\varepsilon$, with their real centers denoted by $\alpha$. Reorder the orthonormal Schur basis separately for each bin so its eigenvalues lie first. Write $\Pi$ for the orthogonal projection onto this invariant subspace, $n$ for its rank and $S$ for the restriction of $D_0-i\alpha/\sqrt\beta$ to it. Its Hermitian part is the positive compression of $W$. In particular $\operatorname{Tr}(\Pi W)\le bn/\beta$. The upper triangular off-diagonal entries of $S$ need no pointwise bound.

Fix $r>0$ and put $t=r/\sqrt\beta$. On this invariant space
$$
 I+S^*S/t^2\le (I+S/t)^*(I+S/t),\qquad
 \log\det(I+S^*S/t^2)
 \le n\left[\frac{2b}{r\sqrt\beta}
              +\frac{b^2}{r^2\beta}+\frac{\varepsilon^2}{r^2}\right].
$$
The second estimate uses $\log(1+x)\le x$ on the squared moduli of the shifted Schur diagonal factors. Each singular value exceeding $t$ contributes at least $\log 2$ on the left. Write $E$ for the projection onto the remaining right singular vectors of the restriction, extended by zero off $\Pi$. Then $E\le \Pi$, $\operatorname{rank}E\ge(1-u)n$, where $u$ is the square bracket divided by $\log2$. Invariance ensures $\|(D_0-i\alpha/\sqrt\beta)E\|\le t$ for the original full operator as well. Positivity gives $\operatorname{Tr}(EW)\le bn/\beta$. Consequently the shifted form traced against $E$ is at most $(b+\lambda r^2)n/\beta$.

Take $r$ small enough that $b+\lambda r^2<b_1$, then $\varepsilon/r$ small enough that $1-u-b_1/b_2$ stays above a fixed $c>0$ at large $N$. The lower box form gives $\operatorname{Tr}(\mathbf1_{\rm marked}E)\ge c n$ at each tiling. With $Q=\mathbf1_{[0,A/\beta]}(W)$, splitting each retained orthonormal vector at $Q$ yields
$$
 cn\le 2\operatorname{Tr}(\mathbf1_{\rm marked}Q)
             +2\operatorname{Tr}(E(I-Q))
     \le 2 C e^A\beta^{-2}|\mathrm{marked}|+2bn/A .
$$
Choose $A$ fixed large enough to absorb the last term. Average over translations of the tiling. Since the number of bins is fixed independently of $N$, a total count at least $aV/\beta^2$ requires the marked-density event of at least one of finitely many shifts. Its signed-normalized exponential upper gives the claimed tail. The [uniform heat count](wilson_mass_polynomial_edge.md) bounds the number by $C(1+V/\beta^2)$ on every field, and $Z_{F_j}\ge9^{-j}Z_{\rm sea}$ eventually. Integrating the normalized tail proves the expectation. Each depth is at most $b/\beta$ by accretivity. A single real crossing and its signed contribution remain compatible with the bounds.

At the exact coefficient, and even for $b_N\to b_{\rm pole}$, the depth sum still has expectation $o(V/\beta^3)$ and a strict volume tail at each fixed positive multiple of $V/\beta^3$. Fix $b'=b_{\rm pole}-\delta>0$. The inner roots contribute at most $(b_N/\beta)$ times their count at $b'$. Every remaining depth costs at most $(b_N-b')_+/\beta$, and the deterministic heat count at $b_{\rm pole}+1$ bounds their number by $C V/\beta^2$. Choose $\delta$ small for the prescribed tail, or send it to zero after taking the expectation limit. This endpoint argument bounds the total depth and allows a layer of roots near the boundary.
