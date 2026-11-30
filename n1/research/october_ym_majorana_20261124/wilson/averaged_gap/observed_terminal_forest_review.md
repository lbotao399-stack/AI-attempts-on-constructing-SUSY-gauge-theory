# Independent review of the forest estimate at every terminal gauge field

Issue 149, Wilson–Majorana B08. I checked the growing-depth assertion in [the terminal precision calculation](observed_terminal_precision.md) against the exterior-conditional estimate in [the pinned all-depth proof][forest]. Its hypotheses are used throughout. In particular $N$ is the fine side, $\beta/\log N$ tends to a positive finite limit, $-12/(25\beta)\le m\le0$ is the bare mass, the patch order is fixed, and $L=3^k\mid N$ is a viable block product. The result is uniform over the original deterministic temporal and clover-slice link pins. The terminal fermion is clamped to zero.

**One rectangle.** The positive adaptive law adds $d=u/\beta$ on each flagged rectangle. For a rectangle $i$ of volume $v_i$, its event $E_i$ tests the Neumann half-Laplacian on its internal edges. At fixed earlier sampling seeds and fixed exterior fine links the adaptive probability of $E_i$ is at most $e^{-s v_i}$, with $s>0$ independent of $k\ge K$ and $N$. Here $K$ is the fixed deep threshold of the pinned forest proof. This is its estimate *after* returning the deleted fermion penalty, contact determinant and forced mass. The [angular leaf integration][angular] is over sphere directions and holds at fixed prescribed temporal links.

Enlarge this probability space with independent final uniforms, one per vertex frame and one per bond predictor. The latter samples its own conditional mass given the connector made from the two shared vertex frames. This gives exactly the finite tag mixture in the [October block][step]. For a prescribed final field, at these fixed tag uniforms retain its normalized product of Haar densities. Each unobserved final bond integrates to one. The fermion penalty, contact and source maps depend only on the incoming fields. Thus the same strictly positive likelihood $a$ multiplies each raw coefficient. This gives a density at every prescribed field. It uses no conditioning on a positive-probability singleton.

Fix all these uniforms and the exterior of $i$. In the [coupled local realization](october_local_terminal_deletion.md), successive side lengths for the region of changed predictions obey the bound $b\mapsto b/3+C_R$, with $C_R$ fixed by the patch. This includes the star of each changed frame, both endpoint patches and connectors. Starting at $2B+2$, where $B=\lfloor c_*\sqrt{\beta/u}\rfloor$, the final side is at most $(2B+2)/L+3C_R/2$. Torus projection and restriction to the observed bonds can only decrease the count. Thus at most $M_i\le C'_R((B/L)^4+1)$ observed density factors may change. The Haar normalizer is the same for every predictor, and the real fundamental half-trace lies in $[-1,1]$. For last-step stiffness $z$, the supremum of $a$ on this fiber is at most $e^{2zM_i}$ times its infimum. This cancellation takes place before averaging the shared frame uniforms.

Write $p$ for the untilted adaptive fiber probability and $q$ for its tilt by $a$. Integrating $a$ on the event and its complement separately gives
$$
 q\le\frac{e^{2zM_i}p}{1-p+e^{2zM_i}p}\le e^{2zM_i-sv_i}.
$$
Since $v_i\ge B^4\ge c_B\beta^2$ eventually and $z\le C_z\beta$, the loss per site satisfies
$$
 \frac{2zM_i}{v_i}\le 2C_zC'_R\frac{\beta}{L^4}+\frac{2C_zC'_R}{c_B\beta}.
$$
Choose $A$ with $2C_zC'_R/A^4\le s/4$, then take $N$ large enough that the second term is at most $s/4$. For $L\ge A\beta^{1/4}$, one also has $k\ge K$ eventually. Thus $q\le e^{-sv_i/2}$ at every allowed exterior, uniformly in all specified terminal values. More generally the same argument works whenever each rectangle meets sufficiently few observed factors to give $2zM_i\le sv_i/2$, even when the total observation count grows.

**Joint flags and the signed body.** Every other flag is measurable in the exterior of $i$. Conditional expectation under the *same* positive tilted adaptive law therefore bounds the probability of all flags in a selected set by the product of their $e^{-sv_i/2}$. Write $G$ for the event of no flag. Removing the adaptive bonus in the undivided Berezin polynomial costs at most $1+y_i=(1+C_\theta d)^{6v_i}$ per flagged rectangle, including in mixed source minors. The six factors per site correspond to its six charge pairs. The precise exceptional estimate follows by retaining the empty subset separately in the product expansion:
$$
 \begin{aligned}
 \mathbb E\!\left[\mathbf1_{G^c}\prod_i(1+y_i\mathbf1_{E_i})\right]
 &\le \sum_i e^{-sv_i/2}+\prod_i(1+y_i e^{-sv_i/2})-1\\
 &\le C e^{-c\beta^2}.
 \end{aligned}
$$
Here the products and sums run over the fine rectangles. Indeed $6\log(1+C_\theta d)\le s/4$ eventually, and the sum of $e^{-sv_i/4}$ over at most $N^4$ rectangles is bounded by $N^4 e^{-s c_B\beta^2/4}$. Using $\log N=O(\beta)$ gives the stated bound. The expectation includes the observed likelihood in its normalization.

The denominator in this comparison is the positive adaptive partition at the specified terminal field. On $G$ the original and adaptive Pfaffians coincide. The estimate bounds the integral of the *absolute* original exceptional vacuum in these same units. Hence the observed signed partition divided by the positive adaptive partition differs from one by at most $C e^{-c\beta^2}$ and is strictly positive eventually. Keeping the original contact determinant throughout, the same calculation bounds the raw exceptional comass by $C_j e^{-c_j\beta^2}$ times the original product of row costs in (1) of [the all-depth proof][forest], for each fixed number $2j$ of rows. The conclusion survives division by the observed signed partition. Two unrestricted fine rows cost $C\beta$. This reasoning includes gauge-dependent unit test rows and singular original Pfaffians because all bonus removals precede division.

**Terminal derivatives.** On $G$ the clean margin is $h'=((1-\theta)u-12/25)/\beta>0$. The raw Hessian on the complement is bounded by $3F_0+9F_1/L$, where $F_0,F_1$ are the zeroth and two-fine-row raw comasses. Substitution into the [reviewed Schur and parity identities](observed_terminal_precision_review.md) gives, for $L\ge\beta$, a lower Hermitian bound on the charge-normalized logarithmic Hessian at zero of
$$
 \left(\frac{1-L^{-1}}2+\frac1{Lh'}\right)^{-1}-C e^{-c\beta^2}.
$$
Its distance from the positive clean mean of the inverse contact is at most $9/(Lh')+C e^{-c\beta^2}$. At $A\beta^{1/4}\le L<\beta$ the exceptional Hessian error before reducing the exponent is $C(1+\beta/L)e^{-c\beta^2}$. In a terminal derivative of order $2p$, each site with an odd number of rows requires at least one fine source pullback of norm at most $3/\sqrt L$. If $o$ counts these sites, the normalized row bound is $C_p(\beta/L)^{o/2}$ for $L\ge\beta$. All these conclusions hold uniformly in the full prescribed output, at every terminal volume. For nonlinear fine clovers the inherited disintegration holds almost everywhere in their induced marginal. The signed endpoint products after terminal Berezin integration and the location of their Ward root are open.

[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/all_depth_clamped_forest.md#large-block-product
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/conditional_angular_forest.md
[step]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L38-L75

## Original Ward rows after terminal Berezin integration

Integrating the last fermion with its original normalized block, followed in reverse order by all earlier fermion innovations, returns the bare Wilson–Majorana Pfaffian at each gauge history. This identity also holds with the original fine fermion sources present, since they are independent of the outgoing integration variables. Prescribing the terminal gauge field $V$ retains its Haar likelihood $a$ in both coefficients. Write $Z_m(V)$ for the resulting *physical* signed vacuum density, with the same optional fine link pins in numerator and denominator. The pinned bare [angular forest][bare] supplies the conditional flag estimate before observation. The one-rectangle comparison above applies to that law with no fermion contact penalty. It gives $Z_m(V)/Z_{\rm aux}(V)=1+O(e^{-c\beta^2})$, where $Z_{\rm aux}(V)$ is its positive observed adaptive vacuum.

Use $u=4803/10000$ and $d=u/\beta$ from the [signed temporal decay theorem][decay]. For a fixed $0\le b<u$ take $-b/\beta\le m\le 1/2592$, $m\to m_*$. The angular test has a strict margin at this $u$; the determinant one-link bound improves when the bare mass increases. Let $v$ be the number of sites in flagged fine rectangles. For each fixed $K_1>0$, expansion over their joint indicators in the observed positive adaptive probability gives
$$
 \mathbb E_{{\rm aux},V}\exp(K_1 d v)
 \le \exp\!\left[\sum_{i\ {\rm fine\ rectangles}}
         (e^{K_1 d v_i}-1)e^{-s v_i/2}\right]
 \le 1+C e^{-c\beta^2}.
$$
The last inequality follows from $K_1d\le s/4$ eventually. The bound holds uniformly over every specified terminal field and each permitted set of deterministic fine pins.

The gluino source sits at fine time zero. At $t=N/3$ the cyclic distances to the unshifted sink and its centered translates are exactly $t,t-1,t+1$ for $3\mid N$, $N\ge6$. The clover gauge leaves extend to adjacent sheets but leave these fermion supports unchanged. For a fixed $0<\theta<1-b/u$ and $0<\eta<(1-\theta)u-b$, use the source's temporal tilt $\alpha=\log(1+m+[(1-\theta)u-\eta]/\beta)>0$. For unit source and sink rows and sink displacement $t+j$, $j\in\{-1,0,1\}$, its bordered determinant bound (4) is pointwise:
$$
 \frac{|\text{original undivided two-gluino coefficient}|}
      {\text{positive adaptive vacuum at this fine field}}
 \le (\beta/\eta)e^{-\alpha(t+j)+C_{\theta,\eta}dv} .
$$
In the determinant expansion each internal mass coordinate appears once on the row side and once on the column side, canceling its two tilt weights. The two external sheets supply the surviving factor. Division on the minimum-modulus circle and the polynomial maximum principle retain it at zeros of the original Pfaffian. Multiplication by $a$ and the preceding moment estimate give this temporal exponent in $Z_m(V)$ units on the entire original signed measure; adding an absolute error $e^{-c\beta^2}$ to the spatially separated row would lose the asserted rate.

For the spatially averaged source and summed sink the product of their Hilbert–Schmidt norms is at most $96$ for the full current and $48\sqrt2$ for the electric sink. Both spin readouts have unit operator norm and the two translates of a centered difference have absolute coefficients $1/2,1/2$. The original fixed-point source against the whole sink costs at most an extra $N^{3/2}$. These bounds all have the same logarithmic rate since $\beta\log N/N\to0$. A fixed output and fixed fine links need not be spatially translation invariant. Each prescribed point source therefore has its own bound without replacing it by a spatial average. [Original four-spin rows and norms][rows]

Let $R$ be the integral of the absolute *undivided* coefficient of any of the six original Ward rows, divided by its own $Z_m(V)$. If $L/\beta^{1/4}\to\infty$, every fixed pair $\theta,\eta$ eventually meets its threshold $A_{\theta,\eta}\beta^{1/4}$. Since $t=N/3$ and $\beta[\alpha-\log(1+m)]\to [(1-\theta)u-\eta]/(1+m_*)$, taking the large-$N$ limit first and then sending $\theta,\eta$ to zero gives
$$
 \limsup_{N\to\infty}\frac{\beta}{N}\log[(1+m)^t R]
 \le -\frac{4803}{30000(1+m_*)}.
$$
A zero row has logarithm $-\infty$. For a single fixed tolerance pair the prelimit rate uses $(1-\theta)u-\eta$ and holds already at its fixed threshold. At $m=-12/(25\beta)$ one has $\beta\log(1+m)\to-12/25$; hence the row rate for $R$ alone is at most $-(4803-4800)/30000=-1/10000$. At zero mass it is at most $-1601/10000$.

Each term in the original fitting numerator or determinant uses two independent histories at the same $m$, with individual outputs $V_1,V_2$. Its denominator is $Z_m(V_1)Z_m(V_2)$, including each history's own fine pins. Bounding each ordered product by its two absolute row integrals, then summing the two products, doubles the logarithmic exponents. At the negative running endpoint and at zero the respective upper rates are $-1/5000$ and $-1601/5000$. These inequalities also allow a joint mark of modulus at most one inside the product integral.

The pointwise calculation uses periodic link distance, the original antiperiodic fermion seam and the orthogonal temporal spin projectors of the Wilson hop. Conditional identities from a symmetry require it to preserve the specified data and commute with the chosen blocking. Arbitrary $V$ and fine pins need not preserve time shifts, time reflection or spatial translations. In particular the positive transfer spectral measure, Wronskian signs and the identification of a fixed spatial source with its translation average in the unobserved theory cannot be applied to each prescribed output on this argument. Integrating the raw one-history densities over $V$ restores the original law with its chosen fine pins; integrating the resulting raw densities over pinned links against their product Haar prior restores the unrestricted theory. For normalized conditional rows this last integral uses the corresponding signed vacuum marginal. The bounds control absolute size in physical signed-vacuum units. The Ward determinant lower margin, signs and critical mass still require their own estimate.

[bare]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/conditional_angular_forest.md
[decay]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
[rows]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/open_temporal_slab.md

**Four moving axes.** With the fine links integrated, the [reweighted two-star estimate][stars] has $u=77/100$. Its [independent calculation][starreview] bounds minus the conditional four-dimensional exponent between $40503/10^7$ and $40504/10^7$. The angular integration retains the later light and heavy factors under the original positive forced law. Its comparison is uniform in all links exterior to the moving stars and then in the exterior of the complete Neumann box. Returning the adaptive mass costs $e^{O(v_i/\beta)}$, leaving a strictly positive rate $s$ in the conditional bound for each box. Apply the terminal likelihood comparison *after* this angular estimate. The same observed moment and bordered determinant calculation therefore use $u=77/100$ on every compatible cubic period and $L/\beta^{1/4}\to\infty$.

One may prescribe links supported on a fixed number of fine clover sheets, including their fixed-width temporal halos, while integrating the other links. To see this, bound the number of pinned internal edges in any box by $C v_i/B$. Each pinned edge lies in the bounded moving neighborhood of at most a patch-independent constant number of angular targets, since the two stars and their parallel helpers have fixed lattice diameter. In each fixed-axis upper estimate delete the *light target factors* of such targets before peeling. They are at most one. This loses at most $C v_i/B$ of the light conditional bounds, whose logarithmic costs per factor are bounded constants. Every remaining change of Haar variables acts only on mutable internal edges. All heavy factors are retained: their line forests integrate in the sphere directions for every assignment of their transports. The lower tangent estimate still uses the original complete angular test. For the inexpensive-plaquette comparison put every mutable internal link in a fixed sufficiently small cap about the identity. At most $6C v_i/B$ internal plaquettes touch a prescribed edge, each with Wilson price at most two; the boundary costs another $O(v_i/B)$. The other plaquette prices are arbitrarily small with the chosen cap, the cap Haar cost is $e^{-C v_i}$, and the variation of the forced Pfaffian across the mutable links is $e^{O(v_i)}$ by its one-link bound. A total internal price above a fixed tolerance times $v_i$ therefore still costs $e^{-c\beta v_i}$. These losses leave the strict four-axis exponent. This permits fixing the actual clover leaves on their finitely many sheets. Fixing every temporal link would disable a positive density of four-axis stars; the pinned rate proved above uses $4803/10000$ there.

For the four-axis case the row rates at $m=-12/(25\beta),0,12/(25\beta)$ are respectively $-29/300,-77/300,-5/12$, in each case an upper bound. For either fitted product in its two observed signed-vacuum units the respective upper bounds are $-29/150,-77/150,-5/6$. The [rational curvature replay][starcheck] and [bordered determinant replay][rowcheck] check the finite constants and undivided algebra used here.

**A smaller number of observed bonds on the even mesobox refinements.** On the [subpole refinements][subpole] with all fine links integrated, write $b_{\rm pole}$ for their Wilson mass coefficient. At $-b/\beta\le m\le0$ with fixed $0\le b<77/100$ the observed bare forest comparison gives $Z_m(V)\ge(1-\varepsilon) Z_{\rm aux}(V)\ge (1-\varepsilon)(\inf a)Z_{\rm aux}$, where $\varepsilon\to0$ uniformly at sufficiently large fixed $L/\beta^{1/4}$, and $Z_m/Z_{\rm aux}=1+o(1)$ without observations. In this paragraph the subscripts without $V$ mean unrestricted partitions. If $s$ final bonds have been prescribed, $\sup a/\inf a\le e^{2zs}$. The integral of the original absolute row gains at most $\sup a$ before division. Thus whenever $2zs=o(N/\beta)$ on these refinements, the unobserved absolute row rate $-(b_{\rm pole}-b)/3$ also bounds every observed row in its own physical signed units. The estimate doubles for the two-history product under the same condition on both outputs. With the *full* final field, $s=4(N/L)^4$ and $z\le C\beta$, a sufficient depth is $L/(N^{3/4}\sqrt\beta)\to\infty$. At $b=12/25$ the source gives $b_{\rm pole}-b>21257112/10^7$. Thus the sharper one-row upper rate is strictly below $-7085704/10^7$ on this subfamily. This transfer uses only the unobserved absolute row bound and the independently controlled observed signed denominator. It makes no spectral assertion about the conditioned measure.

[stars]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[starreview]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/reweighted_angular_stars_scope.md
[starcheck]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/check_reweighted_stars.py
[rowcheck]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/check_signed_temporal_decay.py
[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md

## A temporal line forest at every prescribed fine temporal field

There is a stronger conditional bound when every temporal link is prescribed. Use *equal* angular weights in the four-dimensional test and always reserve the temporal lines for the final sphere integration. This choice fixes the unpeeled axis before any links or trial directions are examined. All three light orientations are then spatial. The low Neumann mode on a box of volume $v_i$ supplies the same four-direction unweighted squared mismatch as in the [angular proof][bare], so the energy contribution per site can be made arbitrarily close to $2\lambda u$. The time links may have arbitrary nontrivial Polyakov holonomies. Inside each open box their edges are disjoint time chains.

Use the [two-star Haar change of variables][stars] at each spatial target in its original order. Of its three perpendicular axes put the other two spatial axes first, preceding light orientations first, and the temporal axis last. Set the speeds of **both temporal arms at both endpoints to zero** in every star. Both collinear arms and all six parallel helpers are spatial bonds, including the two helpers displaced in time. The generator of a helper displaced in time is conjugated by a prescribed temporal link. This is a constant for its Haar change. The bounded logarithmic derivative of the forced Pfaffian is only used on moving spatial links.

For $\lambda=13/8$ the following speeds yield the displayed complete radial curvature costs from (2) of the [two-star calculation][stars]. Here $j$ counts the already peeled spatial orientations and $a_1,a_2,a_3$ are the perpendicular-arm speeds in that equation.

| $j$ | $100(a_1,a_2,a_3)$ | $C_j$ |
|---:|---|---:|
| 0 | $(5,5,0)$ | $1493/300$ |
| 1 | $(16,6,0)$ | $324773/71250$ |
| 2 | $(21,21,0)$ | $36883/9500$ |

A remaining spatial-arm test pays its angular curvature in that formula. Every temporal test has zero angular curvature on these rotations. The conditional mean of the target is at most $C_j/(C_j+8\lambda)+o(1)$, uniformly in the fixed temporal configuration, the angular directions and the exterior of the box. After the three light orientations have been removed, the remaining tests lie on the temporal lines in the high-site set. Integrating sphere directions at the leaves gives $(1-e^{-4\lambda\beta})/(4\lambda\beta)$ per temporal edge for each fixed transport. The number of line segments is at most $C(v_i/B+v_i/\sqrt\beta)$ by the high-set boundary estimate. The [four-axis entropy comparison][axis] applies with all integer axis weights equal to one, weighted degree eight, and the full four-dimensional tangent adjacency. All prescribed time links on the open box can be matched by a flat reference obtained recursively along the chains. If finitely many spatial clover sheets are also pinned, their $O(v_i/B)$ extra bonds can spoil at most $O(v_i/B)$ plaquettes. Dropping light targets whose moving spatial neighborhoods meet those sheets costs $O(v_i/B)$ bounded factors. These are the same surface losses as in the preceding comparison.

Let $R_{2l}$ count return walks of length $2l$ in the four-dimensional cubic lattice. The exact lower bound on the negative of the limiting forced-box exponent, at $u=647/1000$, is
$$
 \log\!\left[\frac18\prod_{j=0,1,2\ {\rm light\ orientations}}(1+8\lambda/C_j)\right]
 +\sum_{\substack{1\le l\le16\\\mathrm{return\ orders}}}\frac{R_{2l}}{2l\,8^{2l}}
 -2\lambda\frac{647}{1000}>\frac{78}{10^6}.
$$
The [rational verification](check_pinned_time_stars.py) enumerates the signed boundaries of the incident Wilson squares, includes every later angular factor, interleaves the one-dimensional walks, and encloses the displayed quantity between $78/10^6$ and $80/10^6$. Thus a fixed strictly positive box rate survives the forced-to-adaptive cost $e^{O(v_i/\beta)}$. Each bad event is measured at the *prescribed* temporal assignment. Its spatial realization is allowed to depend on that assignment.

The complete terminal-observation proof now uses this rate at $u=647/1000$ instead of $4803/10000$. For $L/\beta^{1/4}\to\infty$ the physical row at $t=N/3$ and its two-history fitting products satisfy the following upper logarithmic rates at speed $N/\beta$, uniformly in all fine temporal links, in the optional fixed clover sheets, and in every full October output:

| $m$ | One observed absolute Ward row | Two observed histories |
|---|---:|---:|
| $-12/(25\beta)$ | $-167/3000$ | $-167/1500$ |
| $0$ | $-647/3000$ | $-647/1500$ |
| $12/(25\beta)$ | $-1127/3000$ | $-1127/1500$ |

Both coefficients are measured in the actual signed-vacuum units derived above. For one row take $-[647/1000+\lim\beta\log(1+m)]/3$ and for two take twice that value. This improves the arbitrary-temporal-link bounds in the previous section. It leaves the common-spatial-event question and the endpoint signs independent.

[axis]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/angular_axis_forest.md
