# Exact classical minima at constant Cartan curvature, at each finite depth

Let $A_j$ be the full [compact history minimum](variational_history.md), with all normalized side-three tree transition costs $4\sum_e(a_e-q_e)$ after removing the common gauge constants. Fix a finite positive depth $j$. There is a positive curvature width $\delta_j$, independent of the compatible torus periods, with the following property. For a terminal periodic Cartan connection having constant single-plane Pauli plaquette angle $F$ with $|F|\le\delta_j$ and all other plaquettes trivial,
$$
 \frac{A_j(V)}{V_j}=4\cdot81^j[1-\cos(F/(2\cdot9^j))],\qquad
 0\le\frac{F^2}{2}-\frac{A_j(V)}{V_j}
       \le\frac{F^4}{96\cdot81^j}.
 \tag{1}
$$
Here $V_j$ is the number of terminal sites, with arbitrary compatible quantized flux and Cartan holonomies. The proof uses a global real-fiber comparison, including configurations far away from the stationary chart.

## Interior coercivity through all preceding layers

In the successive physical forest gauges write $U_i=E(U_{i+1})\exp(iw_i\cdot\sigma/2)$ on the nonforest links for $0\le i<j$, with $U_j=V$. The coordinates are the independent relative links, and gauge frames have no effect on the gauge action. Write $Z_i$ for the transition cost from $i-1$ to $i$. At level $i$ let $E_i^{\rm int}$ sum squared plaquette chords on those squares whose base is not on the last layer in *both* of their active directions in a side-$3^{j-i}$ cell. At the zero fluctuation these plaquettes are identically trivial, irrespective of $V$. The comparison action $S_{\rm rel}(w)$ uses the same $Z_i$ and replaces each fine Wilson term by $2\|I-U_{0,p}E^j(V)_p^{-1}\|^2$. Thus $S_{\rm rel}(0)=0$, each of its first derivatives at zero vanishes, and $S_{\rm rel}\ge2E_0^{\rm int}+\sum_i Z_i$.

At every step the [short-fill and thin-square estimates (2)–(3)](../actual_later/two_physical_blocks.md) apply to these ultimate interiors. For each included parent face every elementary face in the thin $3\times3$ child square is still included. Each correction surface of an immediate path-to-thin-edge comparison is identically flat at the immediate staircase for arbitrary parent input, so is also in the ultimate interior. The unions and the six plaquette incidences per edge give the same constants as for two steps. The inequalities for the actual $V_g$ pass to the tree costs on each compact configuration by the uniform normalizer limit in the variational proof. Consequently
$$
 E_i^{\rm int}\le2706 E_{i-1}^{\rm int}+48 Z_i\quad(1\le i<j),\qquad
 \sum_{\substack{e\\\mathrm{nonforest\ at\ level}\ i}}
 \|I-e^{iw_{i,e}\cdot\sigma/2}\|^2
     \le3408 E_i^{\rm int}+54 Z_{i+1}.
$$
Iterating the first inequality and inserting it in the second yields a bound by $C_j S_{\rm rel}(w)$ on the sum of all $j$ sets of nonforest squared chords. For instance $C_j=3408\cdot48j\cdot2706^{j-1}+54$ suffices. On $|w_{i,e}|\le3\pi$, the fundamental chord is at least $|w_{i,e}|/(3\pi)$. Write $\|w\|_2^2$ for the full Pauli square sum over these links. Then $S_{\rm rel}(w)\ge c_j\|w\|_2^2$, where $c_j=1/(9\pi^2 C_j)$.

## Global comparison about a small stationary pair

Let $S$ be the actual tree-history action on this same fixed terminal fiber. The corner difference $S(w)-S(0)-S_{\rm rel}(w)$ is the sum of the exact terms $-2\operatorname{ReTr}[(U_{0,p}E_p^{-1}-I)(E_p-I)]$, where $E_p=E^j(V)_p$ is an identity or one terminal plaquette. At terminal plaquette chord at most $\delta$ its additive-coordinate second variation on any real segment is bounded in absolute value by $C'_j\delta\|w\|_2^2$. Indeed all group words and their first two real derivatives are bounded on each finite stencil, with a fixed number of incidences at depth $j$.

For a shift $v$ of sufficiently small supremum norm, the relative second increment about $v$ differs from $S_{\rm rel}(w)$ by at most $C''_j\|v\|_\infty\|w\|_2^2$ on $|w_{i,e}|\le3\pi$. To see this first take a single local term. If all $w$ on its stencil lie in the fixed inner ball, its third derivative integrated on the two real segments gives this estimate. At the nested staircase all 81 paths agree, and the norm $a_e$ of their mean is bounded away from zero on this ball. Otherwise the local sum of $|w|^2$ exceeds a fixed positive threshold. The global Lipschitz bound of the term gives $|S_{\rm loc}(v+w)-S_{\rm loc}(w)|+|S_{\rm loc}(v)-S_{\rm loc}(0)|\le C_j\|v\|_\infty$. The difference of its two central gradients against the bounded $w$ costs the same by its bounded central Hessian. The quaternion norm $a_e$ is globally Lipschitz even at zero. Summing local bounds over their true nested stencils proves the claimed increment estimate, with constants independent of the number of cells for this fixed $j$. It follows that
$$
 S(v+w)-S(v)-DS(v)w
 \ge[c_j-C'_j\delta-C''_j\|v\|_\infty]\,\|w\|_2^2 .
 \tag{2}
$$
Every point of the compact fiber has such a representation about $v$ when $\|v\|_\infty\le\pi$: choose a principal Pauli vector of length at most $2\pi$ for each absolute relative link and subtract $v$.

## The affine history realizes the minimum

In the two active directions with terminal periods $N_1,N_2$, periodicity requires $F N_1N_2\in4\pi\mathbb Z$. Start with the periodic axial link and seam from [the constant-flux construction](constant_flux_obstruction.md), now at periods $3^jN_1,3^jN_2$ and angle $F/9^j$. Take each actual polar 81-path mean as its successor. In the common Cartan all closed connector differences are exactly the flux through their bounded strips; the positive real prefactors give a direction-constant phase multiplying the straight triple. Thus each plaquette angle increases by nine at every step; all normalized tree transitions vanish. Multiplying the initial links in each direction by a constant Cartan element multiplies the final links in that direction by its $3^j$-th power. Every Abelian flat ratio on a periodic grid equals a constant-holonomy representative times a site gauge transformation: choose constant link roots for its four periods, then integrate its zero-holonomy remainder along paths from a root. Thus arbitrary prescribed Cartan holonomies with the given curvature are obtained.

Each tree transition has vanishing first derivatives at its smooth zero. The finest Wilson gradient vanishes in all colors by the cancellation of adjacent equal Cartan plaquettes and the zero off-diagonal traces. The whole physical history is stationary, also in the nested coordinates. The bounded one-cell loops that compare the forest-fixed relative links to their staircase values at each level give $\|v\|_\infty\le C|F|$. This local estimate is unaffected by the changes of frames on higher forests: they conjugate the already forest-fixed relative link at its endpoint and preserve its chord. Choose $\delta_j$ so that $C'_j\delta+C''_j\|v\|_\infty\le c_j/2$. Equation (2) now proves the global minimum on this whole compact fiber. Its only nonzero energy comes from the $81^j$ equal fine plaquettes per terminal site in the chosen plane. This proves the first formula in (1). Applying $0\le x^2/2-(1-\cos x)\le x^4/24$ at $x=F/(2\cdot9^j)$ gives the remaining inequalities. The permitted terminal curvature width here may decrease with depth.

For each fixed $j$, quantized angles on increasing compatible tori can tend to every real $|F|<\delta_j$. The per-terminal-site classical density in this thermodynamic test therefore has an analytic germ at zero. Its coefficient of $F^{2k}$ for $k\ge1$ is exactly
$$
 \frac{4(-1)^{k+1}}{4^k(2k)!}\,81^{-(k-1)j}.
$$
All odd coefficients vanish. The resulting sequence of germs converges coefficientwise to $F^2/2$. Equation (2) also gives uniqueness of the minimizing nonforest links in the chosen gauge at each allowed terminal field, with its independent gauge orbit restored on the original compact fiber.
