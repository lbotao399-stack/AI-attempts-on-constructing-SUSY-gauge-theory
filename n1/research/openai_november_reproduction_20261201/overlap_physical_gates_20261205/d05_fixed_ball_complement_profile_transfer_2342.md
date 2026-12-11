# Transfer a radial D05 lower bound to one fixed admissible profile pair

Draft reduction, not a proof of a radial lower bound. The profile rule used here is the one in the pinned main file `n1/research/joint60_20261209/overlap/separated_wick_excess.md` at `e0db2ff6877dbcad0645d7fe72ad54e410580f7c`, §1: choose any two fixed nonnegative smooth profiles on the unit thermal torus with disjoint closed supports, both positive on open sets, then sample them along \(N=32\cdot3^j\). The rule does not require two preassigned balls.

On the selected minimal quaternionic kernel stratum let \(E_x=K\Pi_xK\) on the two-dimensional quaternionic kernel. Set
\[
 \omega_U(x,y)=\operatorname{tr}_{\mathbb H}(E_x)
                \operatorname{tr}_{\mathbb H}(E_y)
                -\operatorname{Re}\operatorname{tr}_{\mathbb H}(E_xE_y)\ge0.
\]
The inequality follows for positive \(E_x,E_y\) by the trace bound \(\operatorname{Re}\operatorname{tr}_{\mathbb H}(E_xE_y)\le\operatorname{tr}_{\mathbb H}(E_x)\operatorname{tr}_{\mathbb H}(E_y)\). Since \(\sum_xE_x=I_{\ker}\), \(\sum_{x,y}\omega_U(x,y)=2\). Extend the measure by zero off the minimal stratum, and let \(W_N(x,y)\) be the integral of \(\omega_U(x,y)\) against the original gauge measure times the reduced oriented positive Pfaffian, with any prescribed overall positive normalization independent of the marked positions. On this stratum four-source saturation kills lower-degree contacts. Translation invariance gives \(W_N(x+a,y+a)=W_N(x,y)\): the AP sign in the translated spin frame conjugates the covariances, and site projectors and scalar profiles commute with that sign. Define the ordered displacement measure \(\nu_N(d)=\sum_x W_N(x,x+d)\).

For any desired fixed \(\varepsilon\in(0,1/4)\), take a nonzero smooth \(0\le f\le1\) supported within distance \(\varepsilon/8\) of the origin; let \(0\le g\le1\) be smooth, identically zero within distance \(\varepsilon/4\) and identically one beyond distance \(\varepsilon/2\). Then the closed supports are disjoint. For every displacement with normalized torus distance at least \(\varepsilon\), all \(x\) with \(f(x/N)>0\) have \(g((x+d)/N)=1\), by the triangle inequality. Thus, exactly at finite cutoff,
\[
\begin{split}
 \sum_{x,y} f(x/N)g(y/N)W_N(x,y)
 &=\sum_d \nu_N(d)\,\frac1V\sum_x f(x/N)g((x+d)/N)\\
 &\ge \left(\frac1V\sum_x f(x/N)\right)
       \sum_{\operatorname{dist}(d/N,0)\ge\varepsilon}\nu_N(d).
\end{split}
\]
The prefactor tends to \(\int f>0\). This is a single eligible pair on the full sequence, not a pigeonhole choice varying with cutoff. Choose \(\varepsilon\) from quantitative estimates uniform over the proposed sequence, not from a different fitted pair at each cutoff.

For instance, conditional on the weighted minimal charge stratum, \(d_x=\operatorname{tr}_{\mathbb H}(E_x)\) obeys the near-pair estimate \(\sum_{\operatorname{dist}(x,y)<\varepsilon N}\omega_U(x,y)\le |B_{\varepsilon N}|\sum_x d_x^2\). An annealed \(V\,\mathbb E\sum_x d_x^2\le C\) would bound the near mass by \(O(C\varepsilon^4)\) at sufficiently large \(N\), allowing a fixed small \(\varepsilon\). Both this annealed estimate and the needed weighted charged normalization are still open. Nothing here transfers a radial lower bound to an independently prescribed displacement or pair of balls, or establishes a continuum source renormalization.
