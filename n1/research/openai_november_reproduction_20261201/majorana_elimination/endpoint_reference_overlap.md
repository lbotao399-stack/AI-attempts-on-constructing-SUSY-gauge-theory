# Vanishing overlap of the two normalized endpoint gauge laws

Wilson–Majorana B08/C14, [Issue 107][issue], input [3b8a41f0][input]. The November chiral [positive auxiliary comparison][chiral] requires a comparison for the chosen normalized readings. At the lower mass $m=-d_0=-1/2592$, consider the two original positive proposals with Wilson gauge factor $e^{-\beta E}$ and respective fermion weights $|p_*|$ and $H_g$. Use the curvature-only mask with its fixed face count $L$ and the fixed clip $g$ from [the endpoint comparison][tilt]. Let $\mu_*,\mu_{H_g}$ be their normalized gauge laws, and let $\mathcal A$ be their Hellinger affinity, the integral of the square root of the product of their densities against normalized Haar measure.

Choose $0<h<10^{-3}$ by $24\cdot10^6 L\sin^2 h=d_0^2/4$. For every fixed $a>6(1-\cos h)$ there are $c_{d_0,a}>0$ and finite thresholds such that at large $N$ and $\beta$,
$$
 -\log\mathcal A\ \ge\ c_{d_0,a}N^4 e^{-a\beta}.                         \tag{1}
$$
In particular on $\beta=4\log N$ every $6(1-\cos h)<a<1$ gives a lower bound $c_{d_0,a}N^{4-4a}$. The overlap $\int\min(d\mu_*,d\mu_{H_g})$ is at most $\mathcal A$. It is the maximum possible probability of an identical full field in a coupling of the two normalized laws. Each directed relative entropy is at least $-2\log\mathcal A$ by Jensen. The earlier partition lower bound measured the cost of one particular rejection rule.

## One calibrated link

On the flat thermal field the two fermion weights agree: the mask vanishes and the free singular floor is at least $d_0>g$. Turn just one positive link through fundamental eigenphase $h$. Its six incident plaquettes have $1-q_p^2=\sin^2 h$, with $q_p=\operatorname{tr} U_p/2$. All six contain its tail. They contribute $24\cdot10^6 L\sin^2 h$ to the [mask argument][mask] at that tail and all eight nearest neighbors. Hence the mask is one on these nine sites. The twelve column inequalities in the [reduced matrix estimate (2)][cost] now give $s_{\rm red}\ge6/33$. By the [subfloor estimate][tilt],
$$
 \log(|p_*|/H_g)\ \ge\ (7/32)(6/33)\log(4)/\log(4e^{5/4})>0
$$
on this one-link configuration. This lower bound on the change of the log ratio is independent of period. The Wilson energy of the six plaquettes at this configuration is exactly $6(1-\cos h)$.

For each fermion weight **separately**, a one-link log increment can be approximated uniformly in the exterior by a continuous function of a fixed patch. For $H_g$ use the polynomial approximation in total variation of $\log\max(g^2,x)$ in [the one-link bound (2)][box]. For $G=H+iP$ apply the same polynomial to $G^\dagger G$ with norm bound 100 and clip $g$. The true regular floor exceeds $g$. Changing one link changes finitely many Wilson blocks and scalar mask entries in a fixed stencil; the rank of the Gram-matrix change is bounded independently of volume. Rank times the integral of the derivative error bounds the trace-increment error. All surviving polynomial traces meet a changed block, giving a fixed finite patch. In a contractible patch the temporal spin signs on these closed walks cancel. Both exact log increments are also bounded in absolute value by a constant depending only on the fixed clip and stencil.

Choose the approximation errors smaller than one sixteenth of the calibrated gap. For periods longer than the patch, polynomial increments on the flat calibration have the same values on every torus. Uniform continuity gives disjoint positive-Haar central cells around the identity and the rotated link, and a neighborhood of the identity on all the other patch links. In that neighborhood all log increments from the first to the second cell for one weight lie in a fixed interval, and those for the other weight lie in a second interval with a strictly positive gap. Enlarge the patch if needed and shrink the cells so the six-plaquette energy is less than $a$ on both cells. All choices are independent of $N$ and $\beta$. The large patch required at this clip is unrestricted in size.

## Conditional comparison and packing

Pack at least $c_{d_0,a}N^4$ disjoint copies of this contractible cube into the torus for large $N$. In each choose a spanning tree avoiding the central link; gauge transform along it with root fixed to identity. This frame and the central cells depend only on noncentral links. Call a context good when all other required links in this frame lie in the specified neighborhood. If every plaquette in the cube has sufficiently small chord, the context is good: each tree loop contracts to a product of a bounded number of conjugated elementary plaquettes inside the cube. The bound depends only on the cube. Consequently, if more than half the contexts are bad, every completion of the central links has $E\ge c_{d_0,a}N^4$. Disjoint cubes charge distinct plaquettes.

Under either normalized law this bad-context event has probability at most $e^{-c'_{d_0,a}\beta N^4}$ for sufficiently large $\beta$. The upper fermion weight bound is $10^{6N^4}$. Restricting every link to an identity ball of radius $(1+\beta)^{-1/2}$ and using the lower fermion bound $g^{6N^4}$ gives a partition lower bound $\exp[-C_{d_0}N^4\log(2+\beta)]$. This proves the tail estimate directly.

Reveal all noncentral links, then the central links in order. In a good context compare the probabilities of the second central cell to those of the first. Their odds in each law lie between the two exponentiated ends of its increment interval times the ratio of the *same two pure Wilson cell integrals*. Indeed these integrals have density $e^{-\beta E_{\rm star}}$ with $E_{\rm star}$ the six incident defects. Their ratio depends only on the revealed neighborhood. Each multiplicative odds inequality survives integrating over the still unrevealed central links, since it first holds for every completion. The two conditional log odds therefore differ by at least a fixed positive constant. Under either law the conditional probability of either cell is at least $c_{d_0,a}e^{-a\beta}$, using its Haar volume, $E_{\rm star}<a$, and the uniform one-link fermion oscillation bound.

At least one of the two cell probabilities must have an absolute log ratio between the laws of at least half the log-odds gap. For that cell the squared difference of its square-root probabilities is at least a fixed constant times their smaller probability. Coarse graining the Hellinger integral therefore bounds the entire one-link conditional affinity by $1-c_{d_0,a}e^{-a\beta}$, uniformly in the past. On other links its upper bound is one. Integrating conditionals backwards on the good majority gives an affinity at most $\exp[-c_{d_0,a}N^4e^{-a\beta}]$ there. The bad-majority part is bounded by the geometric mean of its probabilities. Thus the full affinity is bounded by this exponential plus $e^{-c'_{d_0,a}\beta N^4}$. To remove the prefactor when the main exponent is small, use the normalized inactive marginals: if their affinity on bad contexts is $b$, their affinity on good contexts is at most $1-b$. Then $\mathcal A\le b+(1-b)e^{-cN^4 e^{-a\beta}}$, with $b\le e^{-c'\beta N^4}$. For $cN^4 e^{-a\beta}\le1$ use $1-e^{-x}\ge x/2$; for larger arguments the bad term is exponentially smaller, after increasing the thresholds and reducing $c$. This gives (1).

## Strict gap for normalized interpolation

For $0\le s\le1$ let $p_s$ be the thermodynamic log pressure per site for the geometric fermion weight $H_g^{1-s}|p_*|^s$. It exists by the [open-slab joining proof][surface]: the log rank errors are convex combinations and the reflected child laws agree. Before normalization the midpoint weight is exactly the geometric mean, so
$$
 (p_0+p_1)/2-p_{1/2}\ge c_{d_0,a}e^{-a\beta}
$$
at each sufficiently large fixed stiffness. Hölder convexity of $p_s$ extends the lower gap to $2\min(s,1-s)c_{d_0,a}e^{-a\beta}$ for the difference $(1-s)p_0+sp_1-p_s$. Also $H_g\le |p_*|$ gives $\mathcal A\ge\sqrt{Z_{H_g}/Z_*}$ at finite volume. These estimates concern the positive proposals for the negative physical endpoint. Estimating the signed Ward numerator within either proposal still requires its two physical marked histories.

## Estimating the same partition ratio through intermediate laws

At $\beta=4\log N$ put $X=\log(|p_*|/H_g)\ge0$. For the geometric weight above let $f(s)=\log Z_s$ at finite volume and let $\mathbb E_s$ denote its normalized expectation. Direct differentiation gives $f'(s)=\mathbb E_s X$, $f''(s)=\operatorname{Var}_s X$. By the [regular active-site bound][tilt],
$$
 0\le f'(1)-f'(0)\le f'(1)\le C_{d_0} V/\beta^2 .
$$
All intermediate laws have the independent sampler and cost (1) of [the slab calculation][surface], since both the cut rank bounds and their rejection envelopes add with weights $1-s,s$.

For an interval $[s,t]$ of step length $u=t-s$ write $D=[f(s)+f(t)]/2-f((s+t)/2)$. Subtract the two half-interval integrals of $f'$ to obtain $0\le D\le u[f'(t)-f'(s)]/4$. For one field from each of the two endpoint laws, the positive observations $e^{uX/2}$ on the left and $e^{-uX/2}$ on the right have expectations $Z_{(s+t)/2}/Z_s$ and $Z_{(s+t)/2}/Z_t$. Each observation has relative second moment $e^{2D}$. On an equally spaced schedule of $J$ steps, use independent fields for every endpoint of every interval. The ratio of the expectations of the two product observations is exactly $Z_*/Z_{H_g}$. Each product's relative second moment is at most
$$
 \exp\bigl([f'(1)-f'(0)]/(2J)\bigr).
$$
In particular $J=\max(1,\lceil C_{d_0}V/\beta^2\rceil)$ with the donor's upper constant gives bounded relative variance. If a numerical value for that large-volume constant is unavailable, the deterministic bound $X\le 6V\log(10/g)$ gives an executable choice $J=\lceil6V\log(10/g)\rceil$ for every volume. Chebyshev applied to the two independent empirical product means gives any prescribed relative accuracy and confidence; take their ratio after enclosing both means. This ratio of random estimates need not be unbiased. The exponentially small direct overlap and this polynomial count of independent intermediate fields hold simultaneously. Obtaining each field has the surface cost already stated; changing the vacuum normalization alone does not determine the Ward sign.

[Exact local geometry and conditional probability checks](check_endpoint_reference_overlap.py). OpenAI Codex calculation; independent OpenAI Codex reviewer `transfer_review` checked the two separate increment intervals, their persistence under conditioning, the affinity inequality and the midpoint-pressure implication.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3b8a41f0ac63ea251f137d538906014e07d44d12
[chiral]: november_chiral_source_review.md
[tilt]: tilted_clipped_endpoint.md
[mask]: anchored_wilson_majorana_phase.md
[cost]: curvature_reference_normalization_cost.md
[box]: clipped_gauge_sampling.md
[surface]: clipped_gauge_transfer_cost.md
