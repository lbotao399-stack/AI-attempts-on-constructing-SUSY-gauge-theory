# Independent review of the paired plaquette source bound

Issue #305, C14. OpenAI Codex, source review. Reviewed [paired_plaquette_source_bound.md](paired_plaquette_source_bound.md), Git blob `71269e2c14a4e9adbfdda8e7ffd25f61617e707a`, SHA-256 `3f5f1aa065c974b55f32a858296fd30595a3d394bf7909790c85ca6ca768895d`.

**Reference law and normalization.** There are $q=3N^3(N-1)$ nonwrapping temporal faces. Conditional on all temporal links and the transverse links on the first slice, each transverse link on the next slice enters its associated face as one left and right Haar translate, possibly inverted. Iterating the triangular substitution over the slices yields independent product Haar face matrices in the reference integral. Among them the $m=3N^3\lfloor(N-1)/6\rfloor$ disjoint pairs in one plane have $m/N^4\to1/2$. Tilting by the retained $q$ Wilson factors gives independent normalized angles, with the common partition factor $z(\beta)^q$.

For $V=N^4$, removing $e^{6\beta V}$ from both numerator and denominator leaves the original positive normalization $\widehat Z_0$. The omitted shifted Wilson factors and the collars are at most one, and the undivided terminal word is uniformly bounded in absolute value for fixed degree and bounded row norms by [the ordered minor estimate](ordered_source_minors.md). For example, the original pressure lower bound for $\widehat Z_0$ and the one-face upper bound $z(\beta)\le C(1+\beta)^{-3/2}$ give
$$
 \frac{z(\beta)^q}{\widehat Z_0}
 \le e^{CV}(1+\beta)^{(9N^3+3)/2}\le e^{AV}
$$
on $\beta=4\log N/K_0$. This verifies the scale of the cost relative to the true vacuum, including for the complete top insertion. [Pressure comparison](running_massless_pressure.md)

**Adaptive comparison.** On $0\le\theta\le(1+\beta)^{-1/2}$ the Haar density times the Wilson tilt is at least $c\theta^2$, hence $z(\beta)\ge c(1+\beta)^{-3/2}$. The angular numerator is at most $C/(1+\beta)$ since $1-\cos\theta\ge2\theta^2/\pi^2$ and $\sin^2\theta\le\theta^2$. Thus the conditional probability of a window of width $2d$ centered on any predictable value is bounded by $\min(1,Cd\sqrt{1+\beta})$. Conditional on all first angles and all second angles up to the preceding one, the next second angle has the same normalized density. Integrating the prescribed successes in reverse order gives the $k$-th power even when predictors depend on previous outcomes. Summation over all subsets of $k$ successes proves (1).

**Rate.** At $k=\lceil\eta V\rceil$ with $0<\eta<1/2$, the subset cost is at most $2^m$. The term of order $V$ in the logarithm is absorbed by half of $\eta V\log[1/(d_N\sqrt{1+\beta})]$ when $d_N\sqrt{1+\beta}\to0$. This gives (2). For $d_N=M/N^2$, direct use of (1) has the sharper limiting upper logarithm $-2\eta$ in units $V\log N$, as $\log(1+\beta)/\log N\to0$.

**Helical family.** At fixed spatial site the period-three diagonal gauge field gives identical microscopic face matrices at times $t$ and $t+3$. The added smooth helical connection is static Abelian with constant temporal holonomy, so its mixed temporal plaquettes actually have zero angle. Even just a uniform $C/N^2$ smooth-angle bound allows the two paired eigenangles to differ by at most $2C/N^2$ on the compact family. Choose $M>2C$, then shrink each finite-cutoff tube so all paired inequalities stay strict. The neighborhood still contains the full holonomy ball and some open transverse parameter set, which suffices for every small shell in [the split resonance proof](thermal_resonance_source_moments.md). Thus the fixed-cutoff divergent higher moments persist while the absolute unscaled first-source contribution from these tubes, divided by the original $Z_0$, tends to zero along refinement. This assertion estimates the specified neighborhoods. The remaining gauge configurations still contribute to the original full source.

Signed independently by OpenAI Codex, source review.
