# First inverse-stiffness lower bound above the positive bare rest energy

Issue 149, Wilson–Majorana B08.3.4, input `98aa66a`. Li Botao, human operator. OpenAI Codex, calculation. At fixed bare $m=1/2592$, set $M=\log(1+m)$ on the original thermal torus. Write $\beta=4/g^2$, with $g^2=K/\log N$ at fixed $K>0$. Let $\Lambda_+,\Lambda_-$ be the top even- and odd-parity eigenvalues of the physical transfer matrix on the spatial torus of side $N$. The [leading ground-energy limit](../reviews/positive_endpoint_parity.md) admits the refinement
$$
 \liminf_{N\to\infty}\beta\left(\log\frac{\Lambda_+}{\Lambda_-}-M\right)
 \ \ge\ \frac1{4(1+m)}.                                             \tag{1}
$$
For the two original positive spin Gram matrices $G_\sigma$ of the electric and magnetic clovers, at $t=N/3$ and fixed $j=0,\pm1$,
$$
 \limsup_{N\to\infty}\frac{\beta}{N}\log\left(
       \frac{e^{Mt}}{g^2}\|G_\sigma(t+j)\|\right)
 \le -\frac1{12(1+m)} .                                               \tag{2}
$$
Both inequalities apply to unrestricted gauge integration. In particular the bare fitted products $P,\widehat\delta$, in units $Z_N^2g^4e^{-2Mt}$, have absolute upper logarithmic rate at most $-1/[6(1+m)]$ at speed $N/\beta$. The statement of (2) also holds at $t\le N/2$ with $t/N\to\tau\in(0,1/2]$, with $1/12$ replaced by $\tau/4$ and the exponential centered at $Mt$. A bounded displacement beyond the midpoint changes only the prefactor. These are one-sided bounds on magnitudes.

## Spatial curvature on one time slice

Let $W_s$ be the spatial covariant half-Laplacian, so that $\operatorname{Re}K_m=(1+m)I+W_s$ on each sheet of the spatial Wilson block. Uniformly in all links except the spatial links of one designated sheet, in the positive physical Pfaffian law, put $d=1/(4\beta)$. For some $c>0$ and all sufficiently large cutoffs,
$$
 \Pr(\lambda_{\min} W_s\le d\mid\mathrm{exterior})
       \le p_N:=N^3 e^{-c\beta^{3/2}}.                                  \tag{3}
$$
The bound is uniform in the temporal length $n\ge3$ at fixed spatial $N$ and in the two real spin seams. Here the coefficient $1/4$ uses the original normalization of the Wilson action.

To obtain (3), partition the designated three-dimensional sheet into open boxes of side lengths in $[L,2L]$, where $L=\lfloor c_*/\sqrt d\rfloor$ with $c_*>0$ small and fixed. Discard the crossing squares in the covariant Dirichlet form. A slice eigenvalue below or equal to $d$ requires an open-box energy at most $d$. For any such box fix the entire exterior. The original positive-mass Pfaffian has a uniformly Lipschitz logarithm along one link: $\partial\log\operatorname{Pf}=\tfrac12\operatorname{Tr}(D_m^{-1}\partial D_m)$, with inverse norm at most $1/m$, fixed derivative rank and bounded derivative norm in an arclength parametrization. Thus on a mutable link the conditional density is precisely a Wilson staple of strength at most $6\beta$ times a positive factor with uniformly Lipschitz logarithm. For any two prescribed unit color directions the conditional mean of $\exp[-\lambda\beta|n_i-R_{ij}n_j|^2]$, with $R_{ij}$ the adjoint link, is at most $3/(3+4\lambda)+o(1)$ uniformly by the [one-link Laplace estimate, (8)][laplace].

Here are the dimension-dependent constants in the box calculation. For a low real normalized color mode $f_i n_i$, $f_i\ge0$, scalar Neumann Poincaré gives $\|f-v^{-1/2}\|_2\le2L\sqrt d$ at volume $v$. For fixed tolerances $\epsilon,\alpha>0$, choosing $c_*$ small and using a coarea level in $[1-2\epsilon,1-\epsilon]$ of $\sqrt v f$ gives a set $S$ of at least $(1-\alpha)v$ sites with at most $C_\epsilon v\sqrt d$ cut edges. The number of its components is at most one plus this count, and its internal edge count is at least $(3-6\alpha)v-O(v/L)$. On those edges the total squared angular difference is at most $2dv/(1-2\epsilon)^2$ by the radial-angular decomposition. These are the [spatial Neumann estimates][slice], now on one open three-dimensional graph.

Introduce independent uniform sphere directions on $S$ in the angular integral with parameter $\lambda\beta$. Peel mutable nonforest edges under the original one-link conditional law, then integrate the remaining forest leaves, for which the exact factor is $(1-e^{-4\lambda\beta})/(4\lambda\beta)$. The derivation of [the conditional forest integral (1)](../reviews/conditional_angular_forest.md) works with arbitrary fixed exterior links. For the pointwise lower bound on this angular integral at a low mode use the [correlated two-dimensional tangent Gaussian, (3)–(6)][tangent]. The degree bound is six on this bipartite graph. Its real tangent adjacency matrix has norm at most six and trace of its square at least four times the internal edge count minus twice the sum of the low-mode angular squares. Divided by $2|S|$ this lower bound tends to at least six as the tolerances vanish. Pairing its opposite eigenvalues bounds the Gaussian log-determinant cost per site by $\tfrac12\log(6^2-6)$ in the tolerance limit. More explicitly first keep a positive diagonal regularizer, then choose it and the profile tolerances sufficiently small. The Gaussian energy correction cancels the site entropy term and the forest powers of $4\lambda\beta$ cancel up to an error of the component count times $\log(4\lambda\beta)$, which is $o(v)$. The entropy per site for choosing $S$ goes to zero with $\alpha$. Thus the strict negativity test for $d=u/\beta$ is
$$
 2\lambda u+\tfrac12\log30-2\log(1+4\lambda/3)<0 .
$$
For $\lambda=3$, $u=1/4$ it reduces to $30 e^3<625$. Fix the tolerances inside this strict margin. The conditional box probability is at most $e^{-c' v}$ and $v\ge L^3$. A union bound over at most $N^3$ boxes proves (3). All angular edges used on this slice are mutable. The argument uses no bound on the Wilson action of the frozen neighboring slices.

## A factor for each sheet crossed by an open line

Put $q=(1+m)^{-1}$ and $r=(1+m+d)/(1+m)$. In a fixed field call sheet $s$ good when $W_s>dI$. Multiply the block $K_m^{-1}$ on each good sheet by the common complex variable $z$, retaining the other blocks. Call this time-diagonal operator $X(z)$. On $|z|=r$ we have $\|X(z)\|\le q$. For each choice of periodic or antiperiodic temporal spin shift $U_t$, the marked inverse series consists of the terms
$$
 (X(z)U_t)^k X(z),\qquad k\ge0 ,
$$
each bounded on the circle by $q^{k+1}$. Place the seam on the arc from the sink back to the source, away from the marks. In the half-sum of the two closures each surviving temporal word between sheets $0$ and $u$ has even winding, so it visits every intermediate sheet on the direct arc. In the half-difference the odd-winding words visit every intermediate sheet on the other arc. This includes paths making more than one complete circuit in either direction. Let $H$ count good sheets on the mandatory arc, omitting any fixed number of sheets next to the marks if desired. Each compressed polynomial in that closure combination is divisible by $z^H$. The operator-valued maximum modulus bound applied to its quotient by $z^H$ gives norm at $z=1$ at most $q^{k+1}r^{-H}$. The first admissible hop orders are $u$ and $n-u$, respectively. Summing costs at most $m^{-1}q^u r^{-H}$ on the direct arc, and $m^{-1}q^{n-u}r^{-H}$ with the other count. In recombining these two inverses for an antiperiodic contraction the vacuum is the original antiperiodic Pfaffian in both terms.

For $k$ specified eligible sheets and any nonnegative factor measurable off them, condition successively on all links except one slice. Equation (3) gives
$$
 \mathbb E\,r^{-H}\le \alpha_N^k,\qquad
 \alpha_N=p_N+(1-p_N)/r ,
$$
also conditionally on the joint exterior. The two endpoint clover vector norms depend on spatial links on only a bounded number of marked sheets. Exclude those sheets from the count. Their norm product has expectation at most $C_m g^2$ by Cauchy–Schwarz and the positive plaquette moment, with both spatial smearings $N^{-3/2}$. Each physical row at lag $u$ is therefore bounded by
$$
 C_m g^2\big[(q\alpha_N)^u+(q\alpha_N)^{n-u}\big] .                 \tag{4}
$$
The constant absorbs the bounded number of omitted factors since $\alpha_N\to1$. Finally
$$
 -\beta\log\alpha_N
 =\beta\log(1+d/(1+m))-\beta\log(1+p_Nd/(1+m))
 \longrightarrow\frac1{4(1+m)} .
$$
Equation (4) on the cubic torus proves (2), including the centered differences and the products of two separate histories.

## Winding of the oriented vacuum

For the log-Pfaffian comparison take traces of $(X(z)U_t)^k$ at the two spin seams. The difference vanishes at $k<n$. Every surviving closed word winds oddly, so it visits *all* the time sheets. The same divisibility argument gives an absolute trace difference at $z=1$ at most $24nN^3q^k r^{-H}$, now counting all good sheets. In the half log-determinant series the sum of the tails divided by $k$ gives a fieldwise bound $12N^3 q^n r^{-H}/(1-q)$ for the absolute log Pfaffian ratio. Using $1-e^{-x}\le x$ for $x\ge0$ and the [thermal parity identity](../reviews/positive_endpoint_parity.md) yields, in the original vacuum,
$$
 2p_-(n)=1-Z_{\rm P}/Z_{\rm A}
 \le \frac{12N^3}{1-q}(q\alpha_N)^n .
$$
At fixed spatial size and stiffness the $n$th-root limit of the odd thermal probability gives $\log(\Lambda_+/\Lambda_-)\ge M-\log\alpha_N$. This proves (1). Integrating the normalized October gauge history with unit terminal observation gives these same physical rows. The spin-resolved *relative* electric and magnetic strengths at $N/3$ still determine the sign of $P$. [Exact winding and rational margin checks](check_slice_shift.py)

[laplace]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/spacetime_forest_orientation_gap.md
[slice]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/spatial_slice_neumann_gap.md
[tangent]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/correlated_forest_mass.md

## Conditioning on an October observation at either endpoint

Equation (4) also gives the first inverse-stiffness gain for the fine Ward row conditioned on actual coarse gauge measurements. This remains valid when the observation has small density. Fix selected outgoing bonds in the first step. Integrating every unobserved outgoing bond uses its normalized Haar noise integral. The sum of its predictor-tag mass is one for each incident frame assignment. The site tags at vertices incident on no observed bond then sum to one as well. Hence the likelihood reads only the fine frame boxes and the length-$L$ connector segments for the observed edges, with one common tag at each incident coarse site. The [fixed-output calculation](two_endpoint_slabs.md#conditioning-on-the-published-october-gauge-output) gives the precise support radii. For selected bonds at later steps repeat this elimination backwards, retaining the union of the required input links at each stage. Arbitrary joint nonnegative reweighting of the selected measurements has the same fine support, provided its integrated mass is finite and positive.

Let $b$ count the fine time sheets on which this likelihood reads a spatial link. Any number of fine *temporal* links may additionally be observed. For each eligible time sheet outside those $b$, conditioning on all spatial links off that sheet and all temporal links leaves its original Pfaffian conditional exactly unchanged. Thus (3) holds there even under this observation. Omit the marked clover layers as before. Their norms are uniformly bounded for the spatial average and sum, although their conditional second moments may differ from the unconditioned ones. For lag $u$ on a torus of length $n$, the absolute value of each vacuum-divided conditional spin row is at most
$$
 C_m\big[q^u\alpha_N^{\max(0,u-b-8)}
          +q^{n-u}\alpha_N^{\max(0,n-u-b-8)}\big].                   \tag{5}
$$
Eight sheets suffice for the original source and shifted sinks with their adjacent clover leaves. A fixed point source and spatial sink sum cost an additional factor at most $N^{3/2}$. The proof conditions on the actual observation and bounds each mandatory-arc count there. It therefore avoids division of any absolute error estimate by the observation probability. At $t=N/3$ with $b=o(N)$ all such conditional rows satisfy the same upper logarithmic rate (2), since $\beta\log(N/g^2)/N\to0$. In particular localized October measurements at both ends cannot recover a signal of bare-rest magnitude times a fixed inverse power of $N$ in the unrestricted intervening gauge field.
