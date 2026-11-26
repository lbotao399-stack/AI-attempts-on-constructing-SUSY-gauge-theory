# The fine plaquette price in the forced forest law

Use one open Neumann rectangle with side lengths between $B$ and $2B$, volume $v$, and $B=\lfloor c_*\sqrt{\beta/u}\rfloor$ for the fixed strict forest trial $u>0$. A fine fundamental plaquette with unit-quaternion holonomy $U_p$ has Wilson price $1-\operatorname{Re}U_p$. Let $n_p$ be the number of elementary plaquettes wholly inside the rectangle. For $B\ge2$,
$$
 6v(1-1/B)^2\le n_p\le6v.
$$
For each fixed $\epsilon>0$ the conditional probability that their mean price is at least $\epsilon$ is bounded by $\exp(-c_\epsilon\beta v)$ for sufficiently large cutoffs, uniformly in the frozen data of the [forced box proof][forced].

### Conditional density

Fix the independent sampling variables of the funded October history and all fine links except the bonds internal to this rectangle. The final gauge field is integrated and its fermion clamped at the chosen prefix. Force the bonus $d=u/\beta$ throughout the target rectangle on the entire fiber. Each other rectangle's adaptive flag depends only on its own internal links, all frozen here. Delete the terminal cells whose coefficients can depend on the target and every terminal cell whose fermion support meets the rectangle. The remaining positive penalty is fixed throughout the fiber, supported outside the rectangle, and the retained contact determinants are constant. This is the [same deletion and coupling of the sampled history][deletion] used for the forced forest marginal. In the bare theory there is no terminal factor.

The deleted, forced precision $D_{\rm f}$ has
$$
 \operatorname{Re}D_{\rm f}\ge\theta W+h'I,
 \qquad h'=((1-\theta)u-b_0)/\beta>0,
$$
for any fixed $0\le b_0<u$ and $0<\theta<1$ with $(1-\theta)u>b_0$, at masses $m\ge-b_0/\beta$. This deterministic form follows from the flags before estimating their probabilities. Positivity of the oriented Pfaffian follows by accretive continuation to heavy mass. The [one-site heat estimate][heat] and accretive conjugation bound the inverse blocks between either endpoint of any internal bond by $C_\theta$, at every value of all internal links. Indeed $h'N^2\ge1$ eventually on logarithmic running. The derivative of the log positive Pfaffian in a unit angular link direction is $\tfrac12\operatorname{tr}(D_{\rm f}^{-1}XD_{\rm f})$. Only the two endpoint blocks occur, with fixed rank and bounded hopping derivative. It follows for the positive forced, deleted Pfaffian $P_{\rm f}$ that
$$
 \frac{\sup P_{\rm f}}{\inf P_{\rm f}}\le e^{4\pi C_\theta v}.
$$
Join two internal-link settings one bond at a time by unit-quaternion geodesics of length at most $\pi$. There are at most $4v$ variable bonds. The unchanged flags, remaining penalties and terminal determinants are essential for this derivative.

### Cap comparison

Let $I$ be the set of variable internal bonds. Separate the entirely frozen plaquettes. A plaquette containing both a variable and an exterior link touches the boundary layer, so there are at most $C v/B$ such plaquettes, also at an embedded periodic seam. Every price is at most two. Restrict all bonds of $I$ to a chord cap of radius $r>0$ about the identity, with Haar probability $p_r>0$. On this cap an internal plaquette holonomy has chord at most $4r$, hence price at most $8r^2$. For the event $E$ that the mean internal price is at least $\epsilon$, comparison at the same exterior gives
$$
 \Pr_{\rm f}(E)\le p_r^{-|I|} e^{4\pi C_\theta v}
 \exp\{-\beta[(\epsilon-8r^2)n_p-2C v/B]\}.
$$
Choose $8r^2\le\epsilon/4$, then take $B$ large so $2Cv/B\le\epsilon n_p/4$. The factor outside the last exponential costs at most a constant times $v$ in the logarithm and is absorbed at large $\beta$. Gauge-field prices use periodic fundamental links, while the thermal seam only affects the fermion hops. No boundary field needs to be flat and no other rectangle changes its bonus.

Restoring the deleted terminal penalty increases the forced positive Pfaffian. Its ratio is bounded above by $(1+(\ell/L)t)^{r_B}$, with $\ell$ the last factor, $L$ the total ratio, $t=\min(1/h',C_\theta L^2)$ and $r_B$ the affected charge-pair count. The ratio of the upper and lower contact determinant bounds is at most $(1+3/(2\ell))^{r_B}$ at multi-step prefixes and one at the first. The [funded cost estimate][forced] makes their combined conditional log loss $o(B^4)$ uniformly in the prefix and exterior. When the target flag is good, forcing its bonus increases the actual positive auxiliary Pfaffian by a factor in $[1,(1+C_\theta d)^{6v}]$; when bad the weights coincide. Thus a price event at any flag status transfers to the adaptive auxiliary law with an additional factor at most $(1+C_\theta d)^{6v}$. Both comparisons preserve the $\exp(-c_\epsilon\beta v)$ estimate, with a possible smaller $c_\epsilon$. These common-randomness conditionings apply to the funded law with integrated terminal gauge; a prescribed terminal gauge value changes its conditional density.

### The angular entropy on the cheap event

In the [correlated forest trial][trial], on a low-mode rectangle let $S$ be its high-amplitude core. For the unit color directions $n_i$ there, the sum of squared chord errors $e_{ij}^2=|n_i-R_{ij}n_j|^2$ over its induced bonds is bounded by $2uv/[\beta(1-2\varepsilon)^2]$, where $\varepsilon$ is the amplitude loss. The open-box spin seam may first be removed by a site sign. Here $R_{ij}$ is the physical adjoint $SO(3)$ transport. On each orientation choose a shortest real rotation carrying $R_{ij}n_j$ to $n_i$ and compose it with $R_{ij}$ to obtain $\widetilde R_{ij}$. Define its reverse by transpose. An antipodal pair admits any shortest half-turn. The Frobenius norm of the change is exactly $\sqrt2\, e_{ij}$. In oriented tangent frames $P_i$ the modified rotations give orthogonal tangent transports $O_{ij}=P_i^T\widetilde R_{ij}P_j$. At the common tangent-plane line the compression of the original rotation agrees with $O_{ij}$, and on its orthogonal direction it differs by the signed factor $n_i\cdot R_{ij}n_j$. Consequently the trace-norm change of one tangent block is $1-n_i\cdot R_{ij}n_j=e_{ij}^2/2$, including the antipodal case.

For a unit face all four of whose edges lie in the core, write $O_p$ for its ordered tangent holonomy. The modified three-dimensional loop preserves its based unit direction. Telescoping its four transport changes yields
$$
 \|I-O_p\|_{\mathrm F}
 \le \|I-\operatorname{Ad}U_p\|_{\mathrm F}
       +\sqrt 2\sum_{ij\;\mathrm{boundary\ bonds\ of}\ p}e_{ij},
 \qquad
 \|I-\operatorname{Ad}U_p\|_{\mathrm F}^2
 =8[1-(\operatorname{Re}U_p)^2]\le16(1-\operatorname{Re}U_p).
$$
Using at most six faces per bond therefore gives
$$
 \sum_{p\;\mathrm{core\ faces}}\|I-O_p\|_{\mathrm F}^2
 \le32\sum_{p\;\mathrm{internal\ faces}}(1-\operatorname{Re}U_p)
       +96\sum_{ij\;\mathrm{core\ bonds}} e_{ij}^2 .
$$
If the omitted core fraction is at most $\alpha$, completion to a periodic rectangle of comparable sides adds only $C(\alpha+B^{-1})v$ faces, each with squared deficit at most eight. On $E^c$ the normalized total squared deficit is at most $C(\epsilon+\alpha+B^{-1}+\beta^{-1})$ for the fixed amplitude loss.

At $a=8+\tau$ with fixed $\tau>0$, expand the normalized log determinant of the orthogonal tangent adjacency about the flat periodic adjacency by the absolutely convergent trace series. A contractible closed word of length $n$ is a product of at most $n^2/4$ conjugated face holonomies or their inverses. Telescoping, squaring and summing over translations bounds its total squared deviation by at most $(n^2/4)^2$ times the total squared plaquette deficit. The resulting series is bounded by a constant depending on $\tau$ times the normalized total deficit, since $8/a<1$. Noncontractible words start at the least padded period, and their normalized contribution vanishes at fixed $\tau$. The open-to-periodic log determinant error from missing sites and orthogonalization is at most $C_\tau(\alpha+B^{-1}+\beta^{-1})$. These estimates give the volume-normalized forest entropy ceiling
$$
 \frac{1}{(2\pi)^4}\int_{[-\pi,\pi]^4}
 \log\!\left(8-2\sum_{\mu\;\mathrm{coordinate\ axes}}\cos k_\mu\right)\,d^4k .
$$
The limit $\tau\downarrow0$ in the plane integral exists because its only logarithmic singularity is integrable in four dimensions. For a strict margin choose $\tau$, then the fixed price and core tolerances, and finally the large cutoff. In the probability argument split the low-mode event according to $E$ before applying the angular trial. The expensive part has the preceding $e^{-c_\epsilon\beta v}$ bound. For the cheap low-mode part use the entropy lower bound pointwise, and bound the upper expectation of the positive angular test under the original unconstrained forced law. Conditioning the Haar-forest and staple calculation on $E^c$ would change that law. The extra price estimate is stronger than the $e^{-cv}$ needed for the angular bound.

[forced]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md#L5-L27
[deletion]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_october_clamped_sources.md
[heat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_cell_source_bound.md#L5-L17
[trial]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/correlated_forest_mass.md
