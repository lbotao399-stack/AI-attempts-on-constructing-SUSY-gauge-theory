# A quarter-power error for the original signed thermal pressure

Li Botao, human operator. OpenAI Codex `scope_review`, calculation for Wilson–Majorana B08/C14 on [Issue 107][issue]. Input `ce00eb422ca955da050d47f3b9d8e9f60ae0bb8a`. The [November integrated source norm][norm] requires control in physical normalization. Let $Z_m$ be the original signed Wilson–Majorana partition, $Z_{\rm g}$ the pure Wilson partition, and $p_m(I)$ the flat oriented Pfaffian in the original periodic spatial and antiperiodic temporal spin structure. On the physical trajectory $N=3t\ge36$, $V=N^4$, $\beta=4\log N$, uniformly on $|m|\le1/2592$, for all sufficiently large $N$,
$$
 \left|\frac1V\log\frac{Z_m}{p_m(I)Z_{\rm g}}\right|
       \le C(\beta^{-1/4}+N^{-1}).                                      \tag{1}
$$
The [positive transfer proof][transfer] and its [link spectral inequality][kinetic] gave exponent $1/5$ for this comparison. We keep their flat open-box Fock density, Gauss singlet trial sector, and original transfer. We change the spatial paths used for the color frames.

## Paths in a spatial box

Divide each spatial circle into intervals of integer length between $l$ and $2l$, using the same division on every time slice. In each rectangular box measure integer coordinates from its lower corner. For a site $v$ set $R=\|v\|_\infty$. Its path starts at the corner. For $k=0,\ldots,R-1$ join $\lfloor k v/R\rfloor$ to $\lfloor(k+1)v/R\rfloor$ by its positive steps in coordinate order, with componentwise floors. The corner uses the empty path. Each path has at most $3R$ edges, each traversed once. Write $D_e$ for four times the number of site paths using bond $e$. For one box,
$$
 \sum_{e\,\mathrm{bonds}}D_e\le C l^4,\qquad
 \sum_{e\,\mathrm{bonds}}D_e^2\le C l^6,\qquad \max_e D_e\le C l^3.    \tag{2}
$$
The first inequality counts path lengths. If the tail $x$ of $e$ on a path has $h=\|x\|_\infty$, then during its $k$th group of steps $\|x-kv/R\|_\infty\le1$ and $|h-k|\le1$. Thus $\|x-hv/R\|_\infty\le2$. At fixed $R$ and $h\ge1$, fixing an axis on which $v$ equals $R$ leaves at most $(1+4R/h)^2$ choices for the other two integer coordinates. Sum over the three possible axes and $h\le R<2l$. This gives $D_e\le C l^3/(1+h)^2$, also at $h=0$ by counting all sites. The shell with tail radius $h$ has at most $3[(h+1)^3-h^3]$ positive bonds. Summing the squared bound gives (2) since the series of $(1+h)^{-2}$ converges. Over the full slice the respective sums are bounded by $C N^3l$ and $C N^3l^3$.

Let $v,w$ be the endpoints of one positive internal edge. Their two paths and the edge bound a lattice surface comprising at most $Cl$ elementary plaquette occurrences with multiplicity. To construct it put $M=\max(1,\|v\|_\infty,\|w\|_\infty)$. At the $j$th checkpoint, $0\le j\le M$, use the vertex of each path at the end of $\lfloor jR/M\rfloor$ step groups, taking the respective radius $R$. This vertex differs in each coordinate from $jv/M$ by at most two, and likewise for $w$. The two checkpoints can therefore be joined inside the box by a coordinate-ordered path of length at most 15. The first connector is empty, the last is the original edge. Between two successive connectors the closed path has length at most $15+3+15+3=36$. Sorting its steps by axis, keeping their relative order within each axis, interchanges at most $36^2$ adjacent perpendicular steps. Each interchange uses one elementary plaquette, and the resulting one-axis excursions cancel by backtracking. Sorting stays in the box because on each axis the intermediate coordinate sequence is preserved. This constructs the surface without any commutativity assumption on gauge transports. Indeed each interchange changes the loop transport by a conjugate of a plaquette transport or its inverse. Consecutive connectors cancel when the cell boundaries are multiplied with the appropriate based conjugations. For the framed internal link $U'_e$ this yields
$$
 \|I-\operatorname{Ad}U'_e\|\le\sum_{p\,\mathrm{surface\ occurrences}}
                   \|I-\operatorname{Ad}U_p\|.
$$
The translated pure Wilson law has mean defect at most $C/\beta$ per plaquette, by the [pure pressure comparison][pure]. The squared adjoint chord is at most eight times the fundamental defect. Hence every internal framed link has mean adjoint chord at most $Cl/\sqrt\beta$. All surfaces lie inside their boxes, including boxes expressed in a periodic coordinate chart.

## Kinetic product and Gauss projection

Let $U$ now denote the unitary multiplication on the full spatial gauge–Fock Hilbert space that rotates the colors at each site by its routed path. A site carries six Fock modes and has maximal $SU(2)$ spin two, as in the [original frame comparison][transfer]. For a fixed bond its link variable occurs at most once in each of the site rotations using it, as a group matrix or its inverse. Holding all other links fixed, each such site's matrix elements in this variable have spin at most two. Clebsch–Gordan composition shifts its representation dimension $d=2j+1$ by at most $D_e$. This bound on each variable holds simultaneously even when the routes overlap in different orders.

Let $P_e(r)$ be the projector onto dimensions $d\le r$ of the $e$th link, zero for $r<1$. For every tuple of integer caps $r_e\ge1$, the preceding band bound gives the range inclusion
$$
 U\,\operatorname{ran}\prod_{e\,\mathrm{bonds}} P_e(r_e-D_e)
 \ \subseteq\ \operatorname{ran}\prod_{e\,\mathrm{bonds}}P_e(r_e).
$$
Indeed each output has its indicated bound in every variable, and projections on different link variables commute. Thus the conjugated rectangular projection dominates the smaller rectangular projection. Write $K_\beta$ for the single-link convolution and $\lambda_d(\beta)=2e^{-\beta}I_d(\beta)/\beta$ for its decreasing positive eigenvalues as in [the spectral proof][kinetic]. Sum the projection inequality with weights $\prod_e(\lambda_{r_e}-\lambda_{r_e+1})$, using positive finite partial sums and their strong limits. Telescoping in each bond gives
$$
 U^*\!\left(\bigotimes_{e\,\mathrm{bonds}}K_\beta\right)U\ \succeq\
 \bigotimes_{e\,\mathrm{bonds}}\operatorname{diag}_{d}\lambda_{d+D_e}(\beta).
$$
For $D_e>0$ put $\eta_e=\min(1/2,D_e/\sqrt\beta)$. The [one-link Bessel estimate][kinetic] bounds the shifted factor below by $K_{(1-\eta_e)\beta}\exp[-C(\eta_e+D_e^2/(\eta_e\beta))]$ provided $D_e\le c\eta_e\beta$. Take $l=\lfloor\beta^{1/4}\rfloor$. For unsaturated $\eta_e$ the ratio $D_e/(\eta_e\beta)$ is $1/\sqrt\beta$, while for saturated $\eta_e$ it is at most $C l^3/\beta$. Both tend to zero uniformly. Use the unchanged factor when $D_e=0$. The logarithmic kinetic cost on each spatial slice divided by $N^3$ is bounded by
$$
 C N^{-3}\sum_{e\,\mathrm{bonds}}(D_e/\sqrt\beta+D_e^2/\beta)
       \le C(l/\sqrt\beta+l^3/\beta).                                  \tag{3}
$$

Any gauge transformation acts on a path transport only through the rotations at its endpoints. The new Fock action is therefore one transformation at each box root. The full multiplier $U$ is the same function of the spatial links on every time slice and preserves fermion parity. Its unitary conjugation of the entire thermal transfer, including the transformed Gauss projector and the last time step, preserves the original thermal trace. The root rotations act trivially on the product of flat-box maximizing singlets constructed in [the transfer proof][transfer]. On this trial sector the remaining projected trace is the pure gauge one with temporal coefficients $(1-\eta_e)\beta$, integrated time holonomies and the original spatial action. Its scalar coordinate integrand increases under this decrease of the coefficients. We can consequently bound it below with all temporal coefficients set back to $\beta$ before estimating the internal chord penalty.

The two-sided spatial Fock form comparison in that proof charges $C$ per deleted boundary bond and $C\|I-\operatorname{Ad}U'_e\|$ per internal bond. Comparing the flat box maximum with the flat periodic maximum charges a further $CN^3/l$ per slice. Jensen's inequality in the pure law after returning to $\beta$ and (3) give
$$
 V^{-1}\log(Z_m/Z_{\rm g})\ge N^{-3}\log\|F(I,m)\|
              -C(l^{-1}+l/\sqrt\beta+l^3/\beta),
$$
where $F(I,m)$ is the flat spatial Fock density. For the upper bound the norm-tilted gauge law of [the same proof][transfer] has translation-invariant mean spatial defect $C/\beta$. The spatial surface bound therefore applies there as well. The upper estimate costs $C(l^{-1}+l/\sqrt\beta+N^{-1})$. The factor from the finite Fock dimension satisfies $\|F(I,m)\|^N\le p_m(I)\le2^{6N^3}\|F(I,m)\|^N$. Substitution proves (1).

At each fixed $0<d_0\le -m\le1/2592$, let $Z_*$ be the partition with the absolute regular Pfaffian and only the smooth curvature mask, as in [the local comparison](regular_reference_ward_moments.md). Its equation (1) and the pure stiffness shift yield $|\log[Z_*/(p_m(I)Z_{\rm g})]|\le C_{d_0}V(\beta^{-1}+e^{-a_{d_0}N})$. Since $Z_m\le Z_{\rm abs}\le Z_*$, (1) gives
$$
 0\le \log\frac{Z_*}{Z_{\rm abs}}\le\log\frac{Z_*}{Z_m}
                    \le C_{d_0}V(\beta^{-1/4}+N^{-1}).                  \tag{4}
$$
At the same fixed mass let $S$ be the active curvature sites in the unanchored regular reference, and $H_r$ the original clipped envelope at $r=d_0/2$. For every $B>0$, both its signed-normalized tail and the tail weighted by $|p_*|$ obey
$$
 Z_m^{-1}\int e^{-\beta E}(H_r+|p_*|)
  \mathbf{1}_{\{|S|>K_{B,d_0}V\beta^{-5/4}\}}\,dU
 \le e^{-BV\beta^{-1/4}} .
$$
Indeed the fixed-$r$ tree comparison in the [first reduction](sparse_wilson_majorana_endpoint.md) and (1) now cost $CV\beta^{-1/4}$ in log relative to softened pure stiffness. The regular weight has the same upper comparison by (4) and the local stiffness estimate. A fixed positive fraction of $K_{B,d_0}V\beta^{-5/4}$ original plaquettes must have fixed positive defect. Their exponential-moment cost is at least $cK_{B,d_0}V\beta^{-1/4}$ in log, while the entropy per selected face is $O(\log\beta)$. Taking $K_{B,d_0}$ larger pays the full clipped mass of a second independent Ward history as well. This improves the fixed-endpoint signed-normalized size bound in the first reduction.

Independent OpenAI Codex AI review by the parent researcher checked the path multiplicity, bounded lattice connectors, joint representation projection, transformed Gauss sector and normalization. The [exact replay](check_routed_signed_pressure.py) checks 6,301 paths, 137,542 routed edges, 2,777 noncommuting plaquette interchanges and 16 rectangular projections.

This controls the vacuum normalization. The physical lower-endpoint Ward numerator still contains two separately integrated, ordered source histories.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[norm]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure.md
[kinetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure_review.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
