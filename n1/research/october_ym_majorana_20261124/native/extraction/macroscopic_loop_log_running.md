# Uniform class-angle small-ball estimates for actual native macroscopic rectangles

Use the original periodic massless native gauge/adjoint measure, either based or four-corner, at $g^2=K/\log N$ for fixed $K>0$ and fixed physical torus side $\ell$. Choose any axis-aligned rectangular loop of fine side lengths $1\le B_1,B_2\le N/2$. It can be a true retained elementary plaquette with $B_1=B_2=3^j=N/H$ at fixed physical size $\ell/H$, $H\ge2$. Let $\theta\in[0,\pi]$ be its fundamental class angle, so its normalized trace is $W=\cos\theta$. There are $c_K,C_K>0$ independent of the two side lengths, orientation, position and sufficiently large $N$ such that, for every deterministic center angle $\alpha\in[0,\pi]$ and sufficiently small $r>0$,
$$
 \Pr(|\theta-\alpha|\le rg)\le \frac{C_K}{\log(1/r)},\qquad
 \mathbb E(1-|W|)\ge c_K g^2,\qquad
 \inf_{\alpha\in[0,\pi]}\mathbb E|\theta-\alpha|^2\ge c_K g^2 .
 \tag{1}
$$
At either center the one-pivot bound below gains the third power of $r$. More generally on every fixed compact interval every vague subsequential limit of $(\theta-\alpha_N)/g$ is absolutely continuous with respect to one-dimensional Lebesgue measure, for any deterministic centering sequence $\alpha_N$. No tightness of that rescaled variable is required in this assertion. All probabilities in (1) use the original normalized unconditioned physical gauge law on the actual logarithmic coupling path.

## An extensive independent family of Haar coordinates

Use the [native triangular plaquette coordinates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/sector_normalization.md) with the second side of the rectangle along the vertical axis. All vertical links outside the closing layer are tree identities. For a horizontal link of the first side direction at a fixed horizontal position, write $H_t$ for its group value at height $t$. The independent actual plaquette coordinates include $E_t=H_tH_{t+1}^{-1}$ for $0\le t<N-1$ in every such column. The base layer, vertical closing data and the original four cycle holonomies are retained exactly. Choose all odd layers $1\le t\le N-B_2-1$, and all horizontal positions with first coordinate $0\le h<N-B_1$, leaving the other two coordinates arbitrary. Use the pivot $H_t(h)$ at each chosen position. There are $k\ge cN^4$ pivots for one fixed absolute $c>0$ and all sufficiently large $N$. At each pivot replace the independent pair $E_{t-1},E_t$ by $X=E_{t-1}$ and $T=E_{t-1}E_t$. The pairs are disjoint. This is an exact Haar change; varying $X$ changes only $H_t=X^{-1}H_{t-1}$ and none of the downstream or upstream reconstructed link values, once all other new variables are held fixed. In particular $H_{t-1}$ itself is fixed under all pivot changes because that layer was excluded.

Let $s(U)=2-\operatorname{tr}_{\bf2} U$. By $s(T)\le2[s(E_{t-1})+s(E_t)]$ and the full plaquette coercivity the actual action dominates a common positive multiple of the sum of $s$ over the $3(N^4-1)$ independent compact coordinates after all pair changes, excepting the four unpenalized cycles. On them put the product comparison law $Q$, with Haar cycles and the single-coordinate density $e^{-c_0s(U)/g^2}/\int e^{-c_0s/g^2}dU$ on every other coordinate. Choose $c_0$ below that energy margin. The [native physical plaquette normalization proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/db83379/n1/plaquette_distribution.md) applies with these simultaneous disjoint pairs. Its exponential upper bound on the true Majorana weight, integrals of order $g^3$ per coordinate, and actual lower vacuum bound $(c g)^{9V+3}(g/N)^{60}$ at $V=N^4$ give
$$
 \left\|d\Pr/dQ\right\|_\infty\le e^{C_K V}.
 \tag{2}
$$
For the four-corner action use its upper and lower plaquette comparisons: both actions are bounded above and below by fixed positive multiples of the same plaquette sum on the original fundamental-admissible domain, and their vacuum weights are the same functional of the gauge field. This yields the identical power lower bound with changed constants. All original hard faces and physical Majorana weights are in $\Pr$.

## The triangular map for macroscopic square holonomies

At each pivot use the oriented rectangle whose lower horizontal word runs from its position to the right for $B_1$ edges and whose upper word returns at layer $t+B_2$. Neither the horizontal nor the vertical words wrap on the displayed coordinates. Its trace is that of its ordered lower horizontal word times the inverse upper word. It contains its pivot exactly once. Every other pivot it contains is **later in the lexicographic order of $(t,h)$**: the other $B_1-1$ lower edges have larger $h$ and the upper edges have larger $t$. The two other coordinates stay fixed. Within each fiber of those two coordinates, integrate pivot variables in increasing $(t,h)$ order. This allows all $k$ tests to be estimated simultaneously even though neighboring large rectangles share edges. For a prescribed subset of tests, integration in this order removes its earliest pivot using its conditional one-link bound. That pivot is absent from every later tested rectangle. Untested pivots may be held fixed throughout this estimate.

Under $Q$ each $X$ independently has density at most $C g^{-3}e^{-c s(X)/g^2}$. For any fixed other arguments the tested rectangle has holonomy of the form $U X^{\pm1} V$ with fixed group matrices. Its law is a radially decreasing compact Gaussian translated to some unit quaternion. The density of its angle at $\theta$ is at most $C/g$ uniformly over that center. To see this write its center angle as $\alpha$ and use spherical Haar coordinates. With $c>0$ changed, the density is bounded by
$$
 C g^{-3}\sin^2\theta\,e^{-c(\theta-\alpha)^2/g^2}
       \min\{1,g^2/(\sin\theta\sin\alpha)\}.
$$
This is just the integral over the relative two-sphere angle using $1-\cos\theta\cos\alpha-\sin\theta\sin\alpha\cos\varphi=1-\cos(\theta-\alpha)+\sin\theta\sin\alpha(1-\cos\varphi)$. If $\sin\alpha\ge\sin\theta/2$, the minimum gives the result. Otherwise $|\theta-\alpha|\ge\sin\theta/2$ and the Gaussian absorbs $\sin^2\theta/g^2$. The separate uniform estimate $C g^{-3}\sin^2\theta$ follows by simply dropping the decays.

Consequently for any measurable set $A\subset[0,\pi]$ the $Q$ probability that a prescribed set of $j$ translated rectangles has angle in $A$ is bounded by $p^j$, where
$$
 p=\min\{1,\ C |A|/g,\ Cg^{-3}\int_A\sin^2\theta\,d\theta\}.
$$
The triangular rule proves the product estimate without asserting independence of the loop observables. If $L_A$ counts all successes, (2) gives
$$
 \mathbb E_{\Pr}e^{u L_A}
   \le e^{C_K V}[1+p(e^u-1)]^k,\qquad u>0.
$$
Translation invariance of the physical measure gives $\mathbb E_{\Pr} L_A/k=\Pr(\theta\in A)$ for the single specified rectangle; this uses its class angle, independent of the chosen root frames. Jensen and $u=\log(1/p)$ now give $\Pr(\theta\in A)\le(C_K/c+\log2)/\log(1/p)$ when $0<p<1$. Shrinking $r$ gives (1), using $1-|\cos\theta|\ge 2\,\operatorname{dist}(\theta,\{0,\pi\})^2/\pi^2$, and the same estimate for the union of the two endpoint intervals. The bound for arbitrary $A$ also proves the asserted absolute continuity on bounded rescaled sets by open neighborhoods of sets of zero Lebesgue measure. With a literal exponential Markov inequality the same estimate gives exponentially small probability in $N^4$ for any fixed fraction of the chosen translates all to fit a sufficiently narrow $rg$ interval.

This is a joint-cutoff assertion on the physical logarithmic trajectory. It precludes concentration around a prescribed conjugacy angle on a scale smaller than $g$. A weak limit concentrated at an angle with a width larger than or comparable to $g$, a diffuse non-Haar limit, and a Haar limit still require a macroscopic decorrelation or normalization argument.
