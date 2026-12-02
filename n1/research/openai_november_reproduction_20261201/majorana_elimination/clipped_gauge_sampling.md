# Independent hard-clipped fields and local hard-clipped link updates

Wilson–Majorana B08/C14, [Issue 107][issue]. Human operator Li Botao. OpenAI Codex calculation. For the original Hermitian thermal Wilson operator $H=\gamma_5D_m$ on $V=N^4$ sites let $H_g$ be the product of $\max(g,\sigma)$ over its Majorana singular pairs, $0<g<M=9$. Its gauge probability uses the original Wilson weight $e^{-\beta E}$ times $H_g$. This positive law occurs in the [unbiased signed-source estimator][stopping]. The [fixed-endpoint comparison][tilt] quantifies the cost of rejecting from a full field drawn from the regular reference. The following constructions use cut interfaces and individual links instead.

## An independent field at surface cost

Use the [pure Wilson bisection][pure], assigning each fundamental forward link to its tail site. At each box compress $D_m$ to that box, deleting hops whose two ends do not lie in the box. Keep the true periodic wraps and thermal seam signs on every retained hop. Use the quarter trace of $\log\max(g^2,D^\dagger D)$ for the local log weight, computed for the **compressed** matrix $D$. The node's gauge energy includes precisely the plaquettes whose four link tails it owns. At a singleton its fermion weight is constant and the four outgoing links are Haar. At the root the two weights are exactly $H_g$ and $e^{-\beta E}$.

Bisect a longest side of length $b$ into the two balanced integer intervals. Compared with the direct sum of its two child matrices, the parent adds hops only at the cut and a possible wrap cut. At most $4b^3$ site fibers of dimension twelve are endpoints of these hops. Hence the rank difference is at most $48b^3$. Every compression has operator norm at most $M$. Integrating the difference of singular-value counting functions against $dx/(2x)$ on $[g,M]$ shows that the absolute difference of their log fermion weights is at most $24b^3\log(M/g)$. This argument uses neither invertibility nor a physical gap on any child. The missing parent plaquettes have a tail on or next to the cut or wrap cut, and their total energy is bounded by $Cb^3$.

Draw the children independently. Multiply the parent-to-product fermion ratio by $e^{-\beta E_{\rm cross}}$ for those missing plaquettes and divide by $(M/g)^{24b^3}$. Accept with the resulting probability. It lies in $[\exp(-C b^3(\beta+\log(M/g))),1]$, with an absolute constant $C$. Density multiplication proves the node law exactly. In any descent through the tree the longest side drops to at most its ceiling half after at most four bisections of that length scale. Thus the sum of $b^3$ on a path is at most $CN^3$. The expected number of node evaluations or Haar link draws for one independent field is at most
$$
 C V\exp[C(\beta+\log(M/g))N^3].                                        \tag{1}
$$
Indeed resampling both children after a rejection multiplies the sum of their two expected costs plus one by at most the inverse success lower bound. Expand this recursion over the tree and bound the product on each path. With two independent trees this supplies both histories of the complete original signed Ward estimator. A single eigenvalue evaluation on a box may still require polynomially many arithmetic operations in its volume. These counts use exact compact-group draws and real comparisons.

At the fixed negative endpoint, (1) also supplies independent fields of the [regular reference][tilt]. Compress its tilted matrix $G=H+iP$. At each box compute the curvature mask at sites with a complete stencil from the links it owns, and set it to zero elsewhere. Keep the same clip $g$ in intermediate boxes. Changes in mask entries at a bisection are confined to a fixed-width neighborhood of its cut and any wrapped cut. Their rank is at most $Cb^3$ and every compressed matrix has norm at most ten. Replacing $M$ by ten proves (1) for this choice. At the root the mask is complete and the proven gap makes its clipped magnitude exactly $|\det G|^{1/2}$. In particular independent sampling of either reference has an upper cost exponential in $N^3\log N$ for fixed $g$ on $\beta=4\log N$. The full-field rejection cost in [equation (3)][tilt] is larger in its exponent for this endpoint.

## Conditional accuracy independently of the volume

Put $X=D_m^\dagger D_m$ and $F(x)=\log\max(x,g^2)$ on $[0,M^2]$. Changing one link perturbs $D_m$ by rank at most 24 and $X$ by rank at most 48. For any absolutely continuous real $f$,
$$
 |\operatorname{Tr} f(X')-\operatorname{Tr}f(X)|\le
 48\int_0^{M^2}|f'(x)|\,dx .
$$
This follows from integration of the difference of the two eigenvalue counting functions, which have the same total dimension. We approximate the derivative of the hard-clipped log in that integral.

Write $x=M^2(1+\cos\theta)/2$ and let $u(\theta)=\mathbf1_{x>g^2}/x$ on the circle, with zero at $x=0$. Convolve $u$ with the even probability kernel proportional to $[\sin(sv/2)/\sin(v/2)]^4$ on $[-\pi,\pi]$ for integer $s\ge2$. The result is an even trigonometric polynomial of degree at most $2s-2$, hence a polynomial $q_s(x)$. Choose $P_s$ with $P'_s=q_s$ and $P_s(0)=0$. The kernel's unnormalized integral is $2\pi(2s^3+s)/3$, by squaring the finite Fourier expansion of $[\sin(sv/2)/\sin(v/2)]^2$. Splitting its bound $\min(s^4,\pi^4/|v|^4)$ at $\pi/s$ gives $\mathbb E |v|\le3\pi/(2s)$ and $\mathbb E v^2\le2\pi^2/s^2$.

The variation measure of $u$ on the circle has mass at most $4/g^2$ and its integral against $|\sin\theta|$ is at most $12/(Mg)$. For the latter, the two jumps contribute at most $4/(Mg)$ because $|\sin\theta|\le2\sqrt{x}/M$. The smooth parts contribute at most $(4/M)\int_{g^2}^{M^2}x^{-3/2}dx\le8/(Mg)$. Upon a translation by $v$, integrate the variation over the swept arcs. The weighted $L^1$ difference is bounded by $|v|$ times the weighted variation plus $v^2/2$ times the unweighted variation since $|\sin\theta|$ is 1-Lipschitz. Using $dx$ on the half circle gives
$$
 \operatorname{Var}_{[0,M^2]}(F-P_s)
 \le \frac{9\pi M}{2gs}+\frac{\pi^2 M^2}{g^2 s^2}.                      \tag{2}
$$
In particular $\tfrac14\operatorname{Tr}[P_s(X')-P_s(X)]$ computes the one-link log $H_g$ ratio to within twelve times (2), uniformly in both fields. Every surviving closed walk traverses the changed link and has length at most $4s-2$. Thus only input links within that distance of the update are needed, including seam signs when reached. Exterior configurations agreeing there have the same approximate log ratio for every pair of proposed link values. Their normalized one-link laws then differ in total variation by at most $e^{4\epsilon_s}-1$, with $\epsilon_s$ twelve times the right side of (2). The Wilson staples are local and agree for these exteriors.

## Exact one-link update with adaptive input reads

Anchor the link at a fixed group element. For a proposed link write $\Delta$ for the exact log $H_g$ ratio to this anchor and $\Delta_s$ for its polynomial approximation above. Singularity interlacing directly on $D_m$ gives $|\Delta|\le 12\log(M/g)$. Start at an integer $s_0$ between fixed positive multiples of $M/g$ large enough that $\epsilon_{s_0}\le1$. Cache this patch. Sample the local proposal proportional to the pure Wilson conditional times $\exp(\Delta_{s_0})$, by rejection from the pure conditional with envelope $e(M/g)^{12}$. This inner loop only reads cached input. Given that draw, accept it with probability $\exp(\Delta-\Delta_{s_0}-\epsilon_{s_0})$, between $e^{-2}$ and one. Its accepted density is the exact hard-clipped conditional.

Compare an independent uniform number to that last probability. At scales doubling from $s_0$, enclose $\Delta$ by $\Delta_s\pm\epsilon_s$ and refine until the comparison is strict. The probability of requiring a further scale is at most $C\epsilon_s$ uniformly in the proposed link, as follows by bounding the length of the interval of ambiguous uniform numbers. Once the entire torus is reached, use the exact singular spectrum. Ties have zero probability. Counting only input link values, the expected reads before one exact update are bounded by
$$
 C\min\{N^4,(M/g)N^3\}.                                                   \tag{3}
$$
For $s_0<N$ the initial cost is at most $Cs_0^4$. At a dyadic scale $s$ the extra cost is at most $Cs^4$ times the probability $C M/(gs)$ of reaching it. Sum these costs through $s$ of order $N$, including the whole-torus fallback. Repeating the outer proposal costs a factor at most $e^2$ in expectation. When $s_0\ge N$, cache the whole input once. Formula (3) counts input links. It gives $C_{d_0}N^3$ at the fixed negative endpoint and $C_b\beta N^3$ at the angular clip. The time to evaluate matrix polynomials, the cost of exact spectral comparisons, and mixing of a sequence of link updates are separate quantities. The independent-fields result is (1).

[Exact stencil and kernel checks](check_clipped_gauge_sampling.py). Distinct internal OpenAI Codex reviewer `transfer_review` checked (2), the adaptive comparisons and their cost, and supplied the boundary-rank recursion for independent hard-clipped fields. The signed Ward sign still requires an integrated margin in the same positive units.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[pure]: ../continuum/EXACT_WARD_ENDPOINT_SAMPLER.md
[stopping]: physical_ward_stopping.md
[tilt]: tilted_clipped_endpoint.md
