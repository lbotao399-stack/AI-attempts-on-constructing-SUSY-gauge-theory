# Removing the mass from the covariant Laplacian on the original thermal vacuum

Issue #305, C14. Input main __af483e688aa8d02af447e4aa864f995092bcb720__. Li Botao, operator. OpenAI Codex, derivation. Use the thermal, adjoint, half-normalized Laplacian $L$ and the physical terminal rows $Q_b$ on $N=32b$, $V=N^4$. In either the original massless vacuum or the separately normalized complete top law, for every fixed positive integer $h$,
$$
 \mathbb E\,\|(N^2 L)^{-1}\|^h\le {C_h\over(\log N)^{h/2}},\qquad
 \mathbb E\!\sup_{\text{terminal translations}}
       \|Q_b(N^2 L)^{-1}Q_b^*\|^h\le {C_h\over(\log N)^{3h/2}}.         \tag{1}
$$
These inverses have zero scalar mass. On one event of absolute exceptional weight at most $C_Ie^{-2V}Z_0$ for each original word $I$ in [the curvature estimate](three_temporal_faces.md), every unit spinor obeys
$$
 N^2\langle\psi,L\psi\rangle\ge c\sqrt{\log N}.                        \tag{2}
$$
The fermionic polar factor compensates this kinetic term on the actual physical overlap band, as quantified below.

### Local curvature and the torus Sobolev bound

Let $\lambda(x)$ be the least rescaled squared displacement at $x$ of the three rooted temporal plaquettes. Let $J(u)$ be its counting function at threshold $u$. Write $q=\langle\psi,L\psi\rangle$ for a unit spinor. On every gauge field the [scalar torus Sobolev estimate](thin_terminal_lines.md) applied to the site norms gives
$$
 \left(\sum_{\substack{x\\\mathrm{sites}}}\|\psi(x)\|^4\right)^{1/2}
 \le C_S(q+N^{-2}).
$$
Indeed the difference of site norms across a bond is bounded by the covariant difference, including the thermal sign. Multilinear interpolation on each unit cube and rescaling the four-dimensional torus Sobolev inequality give the stated constant independent of links and period. Cauchy–Schwarz on the $J(u)$ sites and the loop form bound on their complement give deterministically
$$
 1\le C_S\sqrt{J(u)}(q+N^{-2})+48\beta q/u .                          \tag{3}
$$
On the retained event of [the extensive logarithmic moment](terminal_curvature_log_moment.md), $J(1/N)\le KV/\log N$. Substitution in (3) gives
$$
 1-{C_S\sqrt K\over\sqrt{\log N}}
 \le \left({C_S\sqrt K\over\sqrt{\log N}}+{48\beta\over N}\right)N^2 q .
$$
Since $\beta=4\log N/K_0$, this proves (2) simultaneously for all spinors.

### The lower tail to arbitrarily small eigenvalues

For $0<x\le1$ suppose the least eigenvalue satisfies $N^2\min\operatorname{spec}L\le x$. In (3) take its normalized eigenvector and $u=96\beta x/N^2$. Eventually $u<1$ throughout the interval. The last term in (3) is at most $1/2$, and $q+N^{-2}\le2/N^2$. Consequently $J(u)\ge a V$ for a fixed $0<a<1$, for example any $a\le(4C_S)^{-2}$. The [site-count estimate (2)](three_temporal_faces.md) and $aV-N^3\ge aV/2$ now give
$$
 {1\over Z_0}\int_{\{N^2\min\operatorname{spec} L\le x\}} |I|\,d\mu_\beta
 \le C_I e^{C V}\left({96\beta x\over N^2}\right)^{a V}.
 \tag{4}
$$
The same bound with an additional fixed $2^{r/2}$ holds for the normalized top probability, by its lower partition bound relative to $Z_0$. In particular $L$ is invertible almost surely for both original probabilities. Writing $Y=(N^2\min\operatorname{spec}L)^{-1}$, integration of (4) gives for any fixed $h>0$ with $h<aV$
$$
 \mathbb E[Y^h\,{\bf1}_{Y>1}]
 \le C_r e^{CV}(96\beta/N^2)^{aV}\,{aV\over aV-h}.
$$
For $Y\le1$ on the exceptional event use its probability bound. On the retained event (2) gives $Y\le C/\sqrt{\log N}$. These three estimates prove the first assertion in (1).

On this same retained event apply (2) of [the terminal row calculation](terminal_curvature_log_moment.md) with $u=1/N$ to $(N^2L)^{-1/2}\psi$. It gives
$$
 \|Q_b(N^2L)^{-1/2}\|
 \le {32^2\sqrt K\over\sqrt{\log N}}\sqrt Y+\sqrt{48\beta/N}.
$$
Square, insert (2), and use $\beta/N\le C(\log N)^{-3/2}$ for sufficiently large $N$. This bound is simultaneous in all translations of the actual grid. On the exceptional event the compression norm is at most $Y$ by coisometry; the same integrated tail bounds the exceptional contribution. This proves the second assertion in (1).

### What the physical overlap must cancel

Let $H_0$ be the original Wilson operator at Wilson mass one, $S=|H_0|$, and $D=(1+V_{\rm pol})/2$ with $H_0=V_{\rm pol}S$. On the admitted support $S$ is positive definite and $D$ is normal. The [two-sided Wilson calculation](two_sided_low_mode_count.md) gives
$$
 \|(S-1)\psi\|\le(\|H_0\|+1)\sqrt{8q}\le8\sqrt{8q}.
$$
Indeed $(S-1)=(S+1)^{-1}(H_0^*H_0-1)$, and the latter difference is $H_0^*(H_0+1)-(H_0^*+1)$. The exact polar identity for $L=1+\operatorname{Re} H_0$, after separating the identity from $S$ and using $\operatorname{Re}D=D^*D$, gives
$$
 \left|q-\langle\psi,(1-S)\psi\rangle\right|
 \le 2\|D\psi\|^2+16\sqrt{8q}\,\|D\psi\|.
 \tag{5}
$$
If $\psi$ lies in the singular subspace of the true half-overlap below $M/N$, for any fixed $M$, divide (5) by $q$ and use (2). The result is
$$
 \left|{\langle\psi,(1-S)\psi\rangle\over q}-1\right|
 \le {2M^2\over c\sqrt{\log N}}
      +{16\sqrt8 M\over\sqrt c\,(\log N)^{1/4}}.
 \tag{6}
$$
All vectors in the subspace are covered by this form estimate; no assumption on their physical row projection, localization or number was used. For an exact zero mode (5) gives equality of the two forms even at finite cutoff. Equation (1) controls the inverse of the covariant Laplacian. Equation (6) exhibits the cancellation that allows a small singular value of $D$ to persist on the same fields. Estimating that singular value and its physical source weight still requires the fermionic operator.

Signed by OpenAI Codex.
