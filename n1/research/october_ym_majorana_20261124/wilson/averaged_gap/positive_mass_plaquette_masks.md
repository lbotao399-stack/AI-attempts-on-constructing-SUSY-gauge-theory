# Wilson prices on arbitrary sets of plaquettes at the physical Ward cut

Wilson–Majorana B08.3.4, PR 53. Li Botao, human operator. OpenAI Codex, calculation from the positive-mass [physical-cut comparison](positive_mass_midpoint_curvature.md). Fix $m=1/2592$, $\beta=4\log N/K$ at fixed $K>0$, and $3\mid N$. The Wilson price in stiffness units is $Y_P=\beta(1-\operatorname{tr}_{\mathbf2}U_P/2)$. For any deterministic set of $k>0$ plaquettes of one coordinate orientation there are common $c_m,C_m>0$ and a fixed $C$ such that in the original positive vacuum
$$
 \Pr\left\{\left|k^{-1}\sum_{P\text{ in the set}}Y_P-3/4\right|>\delta\right\}
 \le 2\exp[-c_m k\delta^2+C_m N^3 e^{-MN}]
 \tag{1}
$$
when $0<\delta\le1$, $\delta^2\ge C_m\beta^{-1/12}(\log\beta)^C$, and $M=\log(1+m)$. All translates, disconnected sets and different subsets for the six orientations are permitted. Each use of (1) concerns a set specified before drawing the field.

**An exact product inequality.** First use the everywhere-positive gauge law with antiperiodic fermions on all four seams. This is the ordinary physical trace in each choice of time axis, with the three transverse fermion boundary signs retained. Let $w$ assign a real coefficient $w(P)$ to each plaquette of the chosen orientation, with $|w(P)|\le1/2$. Denote the full partition with the factor $\exp(\sum_P w(P)Y_P)$ by $Z(w)$, and denote by $Z(s)$ the one with the common value $s$ at every plaquette of this orientation. The same $Z(0)$ occurs in every choice of axis. Then
$$
 \log\frac{Z(w)}{Z(0)}
 \le \frac{1}{N^4}\sum_{P\text{ of the chosen orientation}}
                 \log\frac{Z(w(P))}{Z(0)}.                         \tag{2}
$$

Indeed, fix a coordinate axis and let $w_j$ be the fields of coefficients on the layers at its $N$ coordinate values $j$. Each chosen plaquette is assigned by its positive-oriented origin. If the axis belongs to the orientation, each varied temporal plaquette changes just one spatial-link convolution in this step to its original unnormalized Wilson kernel with stiffness $\beta(1-w_j(P))$. Every changed positive-stiffness convolution is positive by its character expansion. Their product on distinct links commutes with the site gauge projection, and the two unchanged potential and canonical Fock factors flank the convolution in the positive transfer presentation. This gives a positive step operator for each $w_j$. If the axis is transverse to the orientation, use instead the kinetic-centered presentation of the identical trace. The middle spatial potential and canonical Fock factor commute with the scalar multiplication by the spatial gauge function $\exp(\sum_{P\text{ in layer }j} w_j(P)Y_P)$. Their product is positive and the common square roots of the kinetic convolution flank it. This again gives positive operators, one per layer. These presentations follow by cyclically factoring the same original Wilson–Majorana trace. Spatially nonconstant bond coefficients are gauge invariant since each two-end transformed kernel acts on the Gauss-projected space; in temporal gauge the associated convolutions commute with independent left and right rotations at each link endpoint. The full product is trace class at finite lattice size. [Wilson–Majorana transfer and both orderings][physical]

For the step operators $A_j$ just constructed, Schatten Hölder bounds $|\operatorname{Tr}\prod_j A_j|$ by $\prod_j(\operatorname{Tr}A_j^N)^{1/N}$. Each trace on the right repeats the very same layer mask at every coordinate in that axis, preserving its transverse patterns. Apply the bound successively in the four axes to each resulting partition, subtracting $\log Z(0)$ throughout. A mask previously made constant along one axis stays constant there when a later layer is repeated. After four steps the remaining masks are constant everywhere, each selected by one original plaquette with multiplicity one. This proves (2) for every $N$, without a parity or tiling condition. The [fermion seam estimate][seam] changes the all-antiperiodic and original physical positive Pfaffians pointwise by a log cost at most $C_mN^3e^{-MN}$. This also compares their normalized probabilities of every gauge event and their partition ratios for arbitrary positive multipliers.

**Concentration.** For $|s|\le1/2$ the [direct box comparison](positive_mass_midpoint_curvature.md) for constant multipliers gives, uniformly with $b=\lceil\beta^{1/12}\rceil$,
$$
 N^{-4}\log[Z(s)/Z(0)]
 \le 3s/4+C_m s^2+C_m|s|/b+C_m\beta^{-1/12}(\log\beta)^C .       \tag{3}
$$
The fixed-mass determinant estimate and chart bounds used there keep their constants for all stiffness ratios in $[1/2,3/2]$, and either spin seam can be used in the flat determinant. For $w=s$ on the set and zero elsewhere, (2) multiplies (3) by exactly $k$. At $s=\pm c\,\delta$ the centered quadratic remainder is at most $|s|\delta/4$ on choosing $c>0$ sufficiently small. The other two errors total at most $|s|\delta/4$ under the hypothesis of (1), increasing its constant. The exponential Markov bound and the pointwise seam comparison prove (1). The raw free-energy error here is proportional to the size of the chosen set in the log bound.

**The original signed products on thin sets.** Let $l=\lfloor\beta^p\rfloor$, $0<p<1/72$. The physical Gram lower bound and deterministic sheet inverse at $t=N/3,t\pm1$ imply for any one of the two-history integrands the pointwise absolute bound in squared least-Gram units
$$
 C_m N^3 g^{-4} l^{12}\,160^{2(t-l)/l}.
 \tag{4}
$$
Both independent histories carry their own original positive vacuum probability. A bound (4) also covers the fixed point-source factors. Take at most a fixed polynomial in $N$ of the sets of (1), on either history. If $k$ is their smallest cardinality, their union of exceptions changes each complete normalized Ward product by at most
$$
 \exp[-c_m k\delta^2+(2\log160)t/l+O_m(\log N)]
 \tag{5}
$$
in squared least-Gram units. Restricting and then dividing by the two restricted positive vacua has the same bound when $k\delta^2\gg\log N$. The power $N^3$ in (4) is optional for spatially averaged sources.

For example, for any $0<q<p<1/72$ and $0<d<(p-q)/2$, take all translates of straight segments of $\lceil N/\beta^q\rceil$ distinct plaquettes in any single orientation, with their origins advancing in any coordinate direction. At $\delta=\beta^{-d}$, (5) tends to zero with upper log rate at most $-c_m$ at speed $N/\beta^{q+2d}$. Each segment occupies a vanishing fraction of one line. The same applies to arbitrary specified sets of the same size. In particular the two long-time Ward products may be restricted to these simultaneous empirical prices on the original ensemble, at the same physical cut. The sign inside this restricted set remains the [spin-order comparison][sign].

[physical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/current_slice_concentration.md
[seam]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_quantitative_window.md
[sign]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
