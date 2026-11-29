# A simple physical Ward zero at fixed bare orbit weights

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3. Input `c2f7e8fbb042fa86a9847c7ebb9c4adfdcbb6798`. Use the original Wilson coupling $\beta=4\log N$, volume $V=N^4$, time separation $t=N/3$ and mass cap $|m|\le1/2592$. Each orbit includes vertex gauge transformations and all spacetime translations. Both independent histories use the same distribution. The measured cold and hot labels describe initial conditions of the link generator.

At $N=36$ every prescribed mass in the closed cap can be realized exactly on a gauge-, translation- and center-invariant positive-Haar event near the measured cold fields. In particular one fixed union of open orbits of neighborhoods has a simple zero of the original conditional Ward ratio at the prescribed mass $m=\pi/32768$. The neighborhoods may be taken about the eight-sweep cold and hot fundamental fields. They may also be taken arbitrarily near the eight- and forty-eight-sweep cold fields with **every** fundamental center lift included. In the latter construction the centers of the neighborhoods can be rational unit-quaternion fields. Each restriction uses its indicator and the original Wilson and Pfaffian factors throughout the mass variation.

### The two leading mass coefficients

On a single field $U$ let $Z_U^{\rm f}$ be its oriented Majorana Pfaffian. Write $z=4+m$ and $B=zI-D_m$ for the hopping matrix. The raw supercurrent and mixing rows are the two projections of their two-gluino cofactors. They equal the inverse readouts times $Z_U^{\rm f}$ where $D_m$ is invertible and extend as polynomials. Since $\operatorname{Tr} B=0$, the first two coefficients of $Z_U^{\rm f}$ are $1,0$ at degrees $6V,6V-1$.

Let $d=t-1$, $T$ denote a forward time hop and $J$ the sum of the six spatial hops. From the original clover source $Q$ to the earlier centered sink, the two shortest projected powers are
$$
T^d Q,\qquad \sum_{\substack{0\le j\le d\\\mathrm{spatial\ hop\ positions}}}T^{d-j}JT^j Q .
$$
A backward winding needs $N-d>d+1$ hops. The other sink first contributes at length $d+2$. Translate the antiperiodic seam with the source, retain the centered factor $1/2$, both spin traces and the original spatial source average. The resulting coefficients at degrees $6V-t,6V-t-1$ are denoted by $S_{U,0},S_{U,1}$ for the supercurrent and $T_{U,0},T_{U,1}$ for the mixing row. [Ordered stencil and signs](../reviews/heavy_orbit_transversality.md) · [Interval implementation](heavy_orbit.cpp) · [Exact noncommuting thermal fixture](check_heavy_orbit.py)

For two such fields, let $u>0$ be their fixed second-to-first bare odds times the ratio of their Wilson factors. For a center orbit each Wilson factor is its mean weight over the lifts, and each raw row first uses the corresponding Wilson-weighted lift mean. The effective odds in the six normalized rows are $r=uZ_2^{\rm f}/Z_1^{\rm f}$. Both Pfaffians are positive throughout the cap by the measured spatial accretivity bounds. For each coefficient add the first field's vector to $u$ times the second's, obtaining $S_j,T_j$. In the original numerator order write $[S,T]=S_2T_1-S_1T_2$. After removing the common constant Wilson factor, the raw numerator $P(z,u)$ has degrees at most $D=12V-2t$ in $z$ and two in $u$. Its leading two coefficient quadratics in $u$ are
$$
Q_0=[S_0,T_0],\qquad Q_1=[S_1,T_0]+[S_0,T_1].
$$

| $N$ and fields | Fundamental lifts | Interval enclosing $10^{40}\operatorname{Res}_u(Q_0,Q_1)$ |
|---|---|---:|
| 36, cold 8 / hot 8 | specified | $(-2284765426,-2284402564)$ |
| 36, cold 8 / cold 48 | all | $(3750487900,3750498937)$ |
| 39, cold 8 / cold 16 | all | $(-7364584162,-7364530407)$ |

Every mass-curve and heavy-coefficient row used here is matched to the untranslated link SHA-256. For each of the four cold fields used with all lifts, the certified mean price of any closed relative defect exceeds $7/10$. The [closed-surface bound](../reviews/center_surface_price.md) gives a defect probability small enough that twice the maximum row size $288\cdot3t$ times that probability is below $2^{-100}$. This bounds the heavy-row correction. On the physical mass cap the corresponding row size is at most $576\cdot1024$, since the measured inverse norm is below $1024$. Flat lifts preserve both clovers and all adjoint propagators. [Coefficient receipts](heavy_orbit_rows.json) · [Surface prices](surface_prices.json) · [Exact interval resultant](replay_heavy_orbit.py)

### Fixing the bare weights under mass differentiation

On each mass interval in the table below the two pure numerators have opposite signs. In effective odds the numerator divided by the square of the first component's vacuum weight is a quadratic with negative constant and positive leading coefficient. Its positive root $r_*(m)$ is unique and simple. The table bounds the **normalized** determinant on the entire indicated odds strip. All 32 cells at $N=36$ have width $1/16$ in $2592m$. [Mass and odds replay](replay_transverse_cap.py)

| $N$ and fields | Mass interval in $2592m$ | Effective odds strip | Bound for $\widehat\delta/Z_N^2$ |
|---|---|---|---|
| 36, cold 8 / hot 8 | $[-1,1]$ | $[2/3,71/100]$ | $<-2000\cdot10^{-18}$ |
| 36, cold 8 / cold 48 | $[-1,1]$ | $[1/4,1/3]$ | $>10^{-14}$ |

At $N=39$ the cold 8 / cold 16 pair brackets a root on $[1,11/10]$ in effective odds whenever $1-2^{-53}\le|2592m|\le1$. The normalized numerator is below $-120\cdot10^{-18}$ at odds one and above $60\cdot10^{-18}$ at odds $11/10$. The normalized determinant exceeds $38000\cdot10^{-18}$ on the strip. All 39 [sixteen-sweep endpoint pairs](cold39_sixteen_endpoints.xz) have the heavy-field digest after undoing their time translations. For each projected row the derivative in $2592m$ has magnitude at most $576\cdot1024^2/2592$ by the resolvent identity. The wider interval of width $2^{-50}$ did not close with that bound. The [eight-sweep curve](complete_cold39.xz) uses every origin on all 32 cells.

The [sixteen-sweep full mass curves](cold39_sixteen.xz) extend the odds crossing to every mass in the closed cap. The eight-sweep compressed SHA-256 is `8400f11e442e141556cde705bd01bd65a7f74d511053b90400ab34e577ceac85`. The sixteen-sweep compressed SHA-256 is `13ea33893b7dd5ce072181bd3de159009194a9f12f9b065712e1fe1f28fcd281`. On each of 32 closed mass cells the pure numerator coefficients have opposite signs. Including the center error on each of the six rows, the normalized numerator at odds $1$ is below $-119\cdot10^{-18}$, and at $11/10$ it exceeds $52\cdot10^{-18}$. The normalized denominator throughout that odds strip exceeds $38825\cdot10^{-18}$. The quadratic has exactly one positive odds root. Together with the nonzero mass-coefficient resultant above, this extends the fixed-bare-odds simple-mass-root statement for this pair to the entire cap outside its finite exceptional set. [All-origin interval replay](replay_transverse_cap.py)

For the first pair the fixed bare hot-to-cold odds needed at a root exceed $(2/3)\exp[(123/100)36^4]$. The [action and Pfaffian comparison](../reviews/physical_orbit_odds.md) already proves the stated exponent for the fixed lifts before deducting the hot-center entropy correction.

The Wilson-weighted bare odds at a zero are $u_*(m)=r_*(m)Z_1^{\rm f}(m)/Z_2^{\rm f}(m)$. They are real analytic on each verified mass interval. A constant odds root would annihilate both $Q_0$ and $Q_1$, contradicting the nonzero resultant. Moreover the opposite pure signs at one mass give a nonzero odds discriminant. If $P$ and $\partial_z P$ shared a root over an algebraic closure of $\mathbb C(z)$, its local analytic odds branch away from the discriminant would have derivative zero, so would give exactly such a constant root. Consequently $\operatorname{Res}_u(P,\partial_zP)$ is a nonzero polynomial of degree at most $4D-2$. At a target outside its finite zero set,
$$
\partial_m P(4+m,u_*(m))=-\partial_uP(4+m,u_*(m))\,u_*'(m)\ne0 ,
$$
where the left derivative holds its second argument fixed. At most $80621470$ masses at $N=36$ and $111045062$ at $N=39$ can be exceptional. For the specified fundamental lifts the normalized binary64 quaternions are algebraic, so all the polynomial coefficients after absorbing the two Wilson factors into the odds are algebraic. Every transcendental target in the verified interval, in particular $\pi/32768$ at $N=36$, is regular.

For the all-lift construction, approximate each cold field by rational unit quaternions using stereographic coordinates on $S^3$. Strict cap, accretivity and resultant bounds persist on a sufficiently small neighborhood by compactness and continuity. For rational links the fundamental half-trace of every plaquette is rational on every lift. Hence its full Wilson factor $N^{-4\sum_p(1-\operatorname{tr}U_p/2)}$ is algebraic. The finitely many center-weighted sums, their normalizations and the exceptional polynomial now have algebraic coefficients. The same transcendental-target conclusion holds for each such rational approximation.

### Every prescribed mass at period 36

For fixed $m$, the resultant in odds of the raw numerator and its mass derivative is real analytic in the two fundamental fields, including after the finite Wilson sum over all center lifts. The [independent two-mode computation](../reviews/heavy_orbit_transversality.md) exhibits two static Cartan fields with modes $\pi/3,\pi/2$ whose normalized limiting resultant satisfies
$$
-20598 < 10^{40}\operatorname{Res}_u(P,\partial_mP)<-6407 .
$$
The [64-cell interval replay](../reviews/replay_fixed_mass_fixture.py) includes the mass derivative of both rows and an outward allowance for all center lifts. Both fields tend to the same flat thermal vacuum, and after removing its common nonzero mass-dependent factor their vacuum ratios converge to one in $C^1$. Compactness gives a single sufficiently small nonzero field amplitude retaining the strict bounds away from zero on the cap. Hence for each prescribed mass the nonvanishing set of field pairs is dense open: the pair manifold is connected and this analytic function is not identically zero.

In fact **two fixed pairs** suffice for every real target in the cap. Keep the measured cold 8 / cold 48 pair. Its exceptional polynomial has finitely many roots. Within any sufficiently small neighborhood of this pair choose a second pair in the intersection of the dense open nonvanishing sets for those finitely many real targets. The strict odds and determinant bounds persist throughout the cap. For every target at least one of these same two pairs now has a simple mass zero when its bare odds are set to the root value. The maximum of the absolute fixed-odds mass derivatives of the two raw numerators along their positive odds branches has a strictly positive minimum on the compact cap. The chosen odds and the physical tube union can depend on the target. This includes $m=0$ and both endpoints; at an endpoint the derivative is taken using the analytic extension past the cap.

### A single mass-independent event under the physical law

Take disjoint small invariant tubes about the compact orbits. In a center-saturated tube average the entire Wilson-weighted observable over the group and divide by the group average of the Wilson weight. The orbit row then has the Wilson probabilities of the lifts. Dividing the tube integrals by their respective Wilson-Haar volumes yields convergence to these raw orbit values in $C^1$ on the mass cap. Indeed the raw cofactors and their derivatives are continuous on a compact set, and the averaged Wilson weight has a strictly positive minimum. The orbit has positive codimension, and the Wilson-Haar volume of its tube is continuous and strictly increasing from zero for sufficiently small radii.

Fix a regular target mass. On a small interval of bare odds about its root the mass derivative retains its strict sign, the determinant stays separated from zero, and the two end numerators at the target mass have opposite signs. Fix the first radius small, then vary the second to realize the whole interval of Wilson-Haar volume ratios. Both radii tend uniformly to zero as the first does. The two signs and the derivative margin persist. Continuity in the second radius yields the exact target zero for the indicator of one open union, held fixed during differentiation. The numerator divided by the determinant therefore has a simple zero there. [Independent review and tubular argument](../reviews/heavy_orbit_transversality.md)

The recovered October gauge push also allows an observation after each history. For the [terminal class words](../reviews/october_class_bits.md) divide the likelihoods by their fair word probabilities. Their relative sup-norm errors go to zero with increasing frequency at fixed period and depth. On a fixed pair of closed tubes, the absolute integrals of each raw polynomial kernel and its first mass derivative have finite maxima on the cap. Multiplication by the two mass-independent likelihoods changes each integral and its derivative by at most these maxima times the sup-norm error of their product. The nonzero determinant and local derivative margin therefore persist, giving a nearby simple mass zero after both observations. The unrestricted endpoint signs and the cutoff-uniform physical tuning statement remain open.

The cluster heavy worker was built with `g++ -std=c++17 -O3 -fopenmp -fno-fast-math -ffp-contract=off heavy_orbit.cpp -o heavy_orbit`. The replay commands from this directory are

```sh
python3 -B check_heavy_orbit.py
python3 -B replay_heavy_orbit.py
python3 -B replay_transverse_cap.py
python3 -B ../reviews/replay_fixed_mass_fixture.py
```

### The two measured period-39 cold orbits

The eight- and forty-eight-sweep cold fields bracket **two** positive effective odds roots at every target in the cap. All 78 primal curves and both sets of 39 dual solves share their respective untranslated field hashes. In the notation of the [independent projective-derivative proof](../reviews/double_odds.md), with $x=2592m$, $A+Br+Cr^2$ the odds numerator, and $d$ its Ward denominator, the two effective roots are in $(15/100,17/100)$ and $(154/100,159/100)$. At each root put $M_\pm=2592r_\pm|\partial_r p|/d$. The respective fixed-bare-odds absolute slopes are $M_\pm|(\log u_\pm)'|$. Therefore the larger slope is at least
$$
 \frac{2ACB'-B(CA'+AC')}{AC\sqrt{B^2-4AC}}\,
 \frac1{1/M_-+1/M_+}>\frac1{23}.
$$
The numerator in braces in the independent proof lies strictly between $19\cdot10^{-45}$ and $24\cdot10^{-45}$ on all 512 exact cells. This replay uses both [the eight-sweep duals](cold39_eight_duals.xz) and [the forty-eight-sweep duals](cold39_fortyeight_duals.xz). The latter archive SHA-256 is `40faf26624b6ef2e6d1e654ba08c8c4263ee75daa65652e827601a773bb875f4`. Both roots have positive physical denominator and each prescribed target still admits nested open restrictions. [Exact two-dual calculation](../reviews/replay_full_dual_slope.py)
