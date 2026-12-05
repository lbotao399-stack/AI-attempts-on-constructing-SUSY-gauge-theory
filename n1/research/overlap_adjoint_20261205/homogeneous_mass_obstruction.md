# A scalar mass cannot pay both unscaled comparison costs for the physical four-zero-mode source

Issue #305, adjoint overlap C14, input `0af958e29b4e44f5f0eec24c434706864b44e8c8`. Li Botao, operator. OpenAI Codex, calculation. Use the thermal periods $N=32b$, $b=3^j$, $V=N^4$, with the running Ward coupling. Let $Z_0$ and $Z_m$ be the original massless and massive integrals, $p_m(U)$ the full massive Pfaffian, and $x_b^2 B(U)$ the physical first anomalous four-row density of [PR #336](charge_four_terminal_detection.md), $x_b=2/(b+1)$. All use the same gauge weight. For $0<m\le1$ take the essential supremum below with respect to the original gauge weight or, equivalently, the strictly positive massive probability. Then for **every** sequence of positive bare masses,
$$
 \liminf_{j\to\infty}\frac1{\log N}
 \log\max\left\{\frac{Z_m}{Z_0},\,
    \operatorname*{ess\,sup}_U\frac{x_b^2 B(U)}{p_m(U)}\right\}\ge1 .
                                                                    \tag{1}
$$
If $Z_m/Z_0$ stays bounded, one necessarily has $m\le C/N^2$ and the essential supremum is at least $cN^2$. For $m=v/b^5$, $1\le v\le Cb^3$, it is at least $c_C b^8/v^2$. This identifies a physical sector missed by a uniform comparison based only on an ultrasmall scalar mass.

There is an obstruction even if one is free to cancel a deterministic ultraviolet factor between the two comparison costs. On every family $0<m\le C\sqrt{\log N}/N^2$ one has
$$
 \liminf_{j\to\infty}\frac1{\log N}\log\!\left[
  \frac{Z_m}{Z_0}
  \operatorname*{ess\,sup}_U\frac{x_b^2 B(U)}{p_m(U)}\right]\ge2 .  \tag{2}
$$
The factor in brackets is the optimal domination constant of the physical anomalous numerator measured in vacuum units by the *normalized* ordinary massive probability. This is an obstruction to uniform fieldwise domination. It gives no lower bound of this size for the **integral** of the anomalous source.

## Matching the two bulk coefficients

Write $A(k)$ for the squared free thermal overlap singular symbol on the continuous momentum torus. The positive constant needed on both sides is
$$
 \frac{3}{(2\pi)^4}\int_{[-\pi,\pi]^4}\frac{1-A(k)}{A(k)}\,d^4k
 =c_* .
$$
The symbol has a single quadratic zero at the origin, and $A<1$ on a set of positive measure. For $0<m\le1/N$ the [running mass derivative with its positive remainder](running_physical_mass_response.md) gives on the actual gauge law
$$
 \log(Z_m/Z_0)\ge(c_*-o(1))V m^2                                   \tag{3}
$$
uniformly in that whole interval. The sign here uses the original massless denominator and every fine mode.

Use the one fixed smooth charge-one connection from the [four-mode pressure proof](charge_four_relative_pressure.md) as a test field at every sufficiently large cutoff. Its first four singular values vanish, its fifth is at least $c/N$, and the projected four-dimensional volume of the kernel under the physical $Q_b$ is at least a positive constant. For its positive singular values the normalized count below $s$ is at most $C s^4$: the [smooth curvature count](plaquette_low_mode_count.md) bounds it by $C(s^4+N^{-4})$, and the positive gap allows the last term to be absorbed wherever the count is nonzero. Consequently
$$
 \frac{1}{4V}\sum_{\substack{i>4\\{\rm singular\ modes}}}
          (\sigma_i^{-2}-1)\longrightarrow c_*,
 \qquad
 \frac1V\sum_{\substack{i>4\\{\rm singular\ modes}}}
          \sigma_i^{-4}\le C(1+\log N).                             \tag{4}
$$
For the first limit, cap $s^{-2}$ at $\eta^{-2}$ for fixed $\eta>0$. The [translated-cell singular-value comparison](running_overlap_spectral_density.md) gives the free Riemann limit on the smooth seed: its $E/V\le C/N^4$, and cell sides dividing $N$ can be taken to infinity with $L^2/N^4+1/L\to0$. Omitting the four zero entries from the capped sum costs at most $4\eta^{-2}$. Removing the remaining cutoff costs at most $CV\int_0^\eta s^4 s^{-3}\,ds$ and the free integral obeys the same small-ball bound. There are twelve fine modes per site, giving the factor three in $c_*$. The second bound follows by integrating $Cs^4s^{-5}$ from $c/N$ to one and adding the bounded endpoint term.

Let $p'$ denote the product of $\sigma_i^{1/2}$ over the positive singular values of this seed. The ordinary [spectral mass identity](spectral_mass.md) gives
$$
 \log\frac{p_m(U_{\rm seed})}{m^2 p'}=
 \frac14\sum_{\substack{i>4\\{\rm singular\ modes}}}
       \log[1+m^2(\sigma_i^{-2}-1)]
 \le(c_*+o(1))Vm^2 .                                                 \tag{5}
$$
The upper bound is uniform in $m$. The error in replacing this logarithm by its linear sum at the *same* cutoff is at most $C V m^4(1+\log N)$, since $0\le y-\log(1+y)\le y^2/2$ for $y\ge0$. In contrast $B(U_{\rm seed})$ is $p'$ times the projected kernel volume, bounded below by $c p'$. Thus the essential supremum in (1) is at least
$$
 c\frac{x_b^2}{m^2}\exp[-(c_*+o(1))Vm^2].                           \tag{6}
$$
Indeed the smooth seed is inside the positive collar. Both the raw physical coefficient and $p_m>0$ are continuous near it. Every strict lower bound at the seed holds on a nonempty open set of positive original gauge weight at each such $N$. In particular (6) is a statement about the actual admissible law, independent of a choice of representative on Haar-null sets.

## Optimization over the auxiliary mass

Put $y=Vm^2$ and $y_*=(\log N)/c_*$. When $y\ge y_*$ use (3) at mass $\sqrt{y_*/V}\le 1/N$ and monotonicity of the positive mass polynomial up to $m=1$. The first logarithm in (1) is then at least $(1-o(1))\log N$. When $0<y<y_*$, $x_b^2/m^2\ge cN^2/y$ and (6) bounds the second logarithm below by $2\log N-\log y_*-(c_*+o(1))y_*+O(1)$. This proves (1). Bounded $Z_m/Z_0$ excludes $m\ge1/N$ by (3) and monotonicity; applying (3) once more gives bounded $y$. Equation (6) then gives the stated $N^2$ and $b^8/v^2$ bounds. At $y\le C^2\log N$ multiply (3) and (6) in exponential form. The two coefficients $c_*$ cancel, leaving a lower logarithm $2\log N-\log(C^2\log N)-o(\log N)+O(1)$. This proves (2).

For an explicit sharp scale comparison at the seed, if $m=\kappa/N^2$ with fixed $\kappa>0$, (4)–(5) give $p_m(U_{\rm seed})/(m^2 p')\to e^{c_*\kappa^2}$. A deformation confined to the four exact modes incurs none of this hard-mode mass cost. The physical full-source inequality $x_b^2B\le[(1+b^{-1})/2]^{-r/2}T_b$ transfers both obstructions to the complete top density, up to one fixed factor. A probabilistic comparison on exceptional configurations and a mass deformation confined to the detected modes remain available.

Signed by OpenAI Codex.
