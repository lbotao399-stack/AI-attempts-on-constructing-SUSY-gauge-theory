# Spatial response of the original October frame posterior

Issue 85, October gauge step, applied to the observed Wilson–Majorana vacuum of issue 149. Li Botao and OpenAI Codex. Input `631d2c14e08846b3c3264005c11ed463d05e5c73`. Fix the fine field $U$ and the entire outgoing coarse field $V$. Use the original fundamental $SU(2)$ step with noise stiffness $z=\beta\,\mathrm{penalty}\ge0$. Its positive density $K_z(U,V)$ factors over connected components of sites on which the eligible tags give different actual frames. At every volume and $z<\tfrac12\log(9/7)$, the mixed derivative of $\log K_z$ at two distinct output links decays exponentially in their separation. The constants below allow arbitrary tags, patch orders, fine data and prescribed outputs.

**Factorization at every stiffness.** At coarse site $x$ write $p_x(r)$ for the original frame-tag prior. At a bond $e$, for fixed endpoint tags, sum its predictor-tag probabilities $p_e(b)$ times the translated one-link weights to obtain
$$
 w_e(r_x,r_y;V_e)=\sum_{b\;\mathrm{bond\ tags}}
        p_e(b)\,e^{-z(1-V_e\cdot Q_e(b))},\qquad
 e^{-2z}\le w_e\le1 .
$$
Here $Q_e(b)$ is the actual unit-quaternion prediction using the two displayed frames. The Euclidean scalar product of unit quaternions gives the fundamental price. The connector and the mass $p_e(b)$ use only these endpoint frames once $U$ is fixed. Direct summation in the [original likelihood and density][block] gives
$$
 K_z(U,V)=\mathrm{penaltyZ}^{-|\mathrm{edges}|}
 \sum_{r\;\mathrm{site\ tag\ assignments}}
       \prod_{x\;\mathrm{sites}}p_x(r_x)\prod_{e\;\mathrm{bonds}} w_e(r_x,r_y;V_e).
                                                                            \tag{1}
$$
Call a site active if its frame takes more than one value on the support of $p_x$. Every site on the minimizing branch has one frame by the source definition, even though its prior on tag labels is uniform. Draw an edge between distinct active sites that are endpoints of a common coarse bond. For each component, take the sum over its site priors of the product of all $w_e$ incident to that component. No bond joins different components. All remaining $w_e$ have two fixed frames. Equation (1) is exactly the product of those component sums, the remaining one-bond weights and the indicated Haar normalizer. Self-loops give single-site factors. Two distinct bonds touching no common active component have zero mixed derivative of $\log K_z$ for all $z$. A whole torus on the minimizing branch gives a product of independent one-bond mixtures at fixed $U$. [Actual frame on both branches][patch]

**Dependence of a single conditional distribution.** The conditional site-tag law at an active vertex $x$, given the other tags, has weights $p_x(r_x)$ times its incident $w_e$. For distinct active sites $x,y$ joined by $k_{xy}$ directed bonds counted with multiplicity, changing only $r_y$ changes the ratio of these unnormalized probabilities by a factor in $[e^{-2k_{xy}z},e^{2k_{xy}z}]$ at every candidate $r_x$. If two finite laws differ by an unnormalized likelihood in $[A,B]$, their total variation distance is at most $(\sqrt B-\sqrt A)/(\sqrt B+\sqrt A)$. Indeed, at likelihood mean $s$, convexity bounds the mean of its absolute deviation by $2(B-s)(s-A)/(B-A)$. Divide by $2s$ and maximize over $s\in[A,B]$. This yields the conditional influence bound
$$
 C_{xy}=\tanh(k_{xy}z),\quad C_{xx}=0,\qquad
 \max_x\sum_{y\;\mathrm{active\ neighbors}} C_{xy}
 \le q=8\tanh z .                                                        \tag{2}
$$
The inequality uses $\tanh(kz)\le k\tanh z$ and the eight incident directed bonds counted with multiplicity. A self-loop depends on a single site and contributes no neighbor influence. One can also use the smaller data-dependent coefficient $\tanh(\Delta_{xy}/4)$ where $\Delta_{xy}$ is the maximum absolute log cross-ratio of the product of the shared $w_e$ at two choices of each site's tag. Indeed this is exactly the logarithmic oscillation of the unnormalized likelihood ratio when the neighbor changes. The estimates below hold with these coefficients whenever their largest row sum is less than one.

For changes in $V$, let $d_x$ bound the total variation change of the conditional law at $x$ with all site tags fixed off $x$. On the two posterior distributions use the finite coupled Markov chain that chooses a common site uniformly and draws its two conditional updates with maximum agreement. Since all permitted site priors and all bond weights are positive, each marginal heat-bath chain has the unique indicated posterior. In a stationary joint chain let $p_x^{\ne}$ be the mismatch probability. Updating $x$, changing mismatched neighbors one by one, and using stationarity gives $p_x^{\ne}\le d_x+\sum_y C_{xy}p_y^{\ne}$. Hence
$$
 p_x^{\ne}\le\sum_{y\;\mathrm{active\ sites}}[(I-C)^{-1}]_{xy}d_y,
 \qquad (I-C)^{-1}=\sum_{j\ge0\;\mathrm{walk\ lengths}} C^j .
                                                                            \tag{3}
$$
The last equality holds for $q<1$. The total mass in a row from walks of length at least $D$ is at most $q^D/(1-q)$.

**Distinct observed links.** Differentiate each observed quaternion along a unit-speed great circle. For a bond $e$ write $S_e=\partial_e\log w_e$. It is the posterior average at that bond of $z\,\dot V_e\cdot Q_e(b)$ conditional on the frames, so $|S_e|\le z$. For distinct $e,f$, differentiating (1) twice gives
$$
 \partial_e\partial_f\log K_z(U,V)
   =\operatorname{Cov}(S_e,S_f\mid U,V) .
$$
A displacement $s$ of $V_f$ changes $\log w_f$ by at most $z|s|$. It changes the conditional law at each active endpoint of $f$ by at most $\tanh(z|s|/2)$ and leaves all other single-site conditionals fixed. Write $A_e,A_f$ for the sets of active endpoints of the two bonds and $D$ for their graph distance in the active graph. The oscillation of $S_e$ under a change at any one of its endpoints is at most $2z$. Apply (3), divide by $|s|$, and let $s\to0$. At $q<1$ this gives
$$
 |\partial_e\partial_f\log K_z(U,V)|
 \le z^2\sum_{x\in A_e,\ y\in A_f}[(I-C)^{-1}]_{xy}
 \le \frac{2z^2 q^D}{1-q}.                                               \tag{4}
$$
An empty endpoint set or disconnected components give zero by (1). The factor two in (4) counts the at most two distinct active endpoints of $e$. The uniform constant (2) is strictly less than one precisely at $z<\tfrac12\log(9/7)$. Independently $|\operatorname{Cov}(S_e,S_f\mid U,V)|\le z^2$ follows for every $z$ from Cauchy–Schwarz.

**Observed physical vacuum.** At a prescribed one-step output $V$ write $Z_m(V)$ for the integral of $K_z(U,V)$ against the original signed fine vacuum and $Z_{\rm abs}(V)$ for the integral against its absolute measure. At any positive $Z_m(V)$, let $\langle\cdot\rangle_{m,V}$ denote integration against the corresponding normalized signed measure on fine fields. Write $F_e(U,V)=\partial_e\log K_z(U,V)$. Differentiation on the compact finite lattice gives
$$
 \partial_e\partial_f\log Z_m(V)
  =\langle\partial_e\partial_f\log K_z(U,V)\rangle_{m,V}
    +\langle F_eF_f\rangle_{m,V}
    -\langle F_e\rangle_{m,V}\langle F_f\rangle_{m,V}.                   \tag{5}
$$
For the first term, (4) with the ordinary coarse graph distance between the endpoints gives an upper absolute bound multiplied by $Z_{\rm abs}(V)/Z_m(V)$. The active graph distance can only increase when vertices are removed. At fixed positive mass this ratio is one. At the running masses it is uniformly bounded under the [one-step complete observation condition, (4)](../wilson/averaged_gap/observed_bare_angular.md). The second and third terms of (5) retain the physical fine covariance. Its control and the signed Ward comparison remain open.

**Arbitrary outgoing stiffness in the physical fine vacuum.** Keep the original patch and its strictly positive frame cutoff fixed as $N$ increases through admissible multiples of three, with $\beta=4\log N/K_0$, $K_0>0$ fixed. Denote by $D_0$ the ordinary coarse graph distance between the endpoint sets of two distinct bonds $e,f$. In the unrestricted original absolute bare Pfaffian probability on $U$,
$$
 \mathbb E_{|P_m|}\sup_V |\partial_e\partial_f\log K_z(U,V)|
 \le C z^2
 \begin{cases}
 e^{-c\beta(D_0+1)}, &m=1/2592\ \text{or}\ m=12/(25\beta),\\
 e^{-c\beta\min(D_0+1,\beta)}, &m=-12/(25\beta)
 \end{cases}                                                              \tag{6}
$$
for all sufficiently large $N$. The bound is uniform in $z\ge0$ and in the unit tangents. In particular (6) also bounds the average when $V$ is drawn from the actual October kernel at $U$.

To check that an active site supplies a large-curvature witness, let $d$ be the number of sites per patch axis. In the [minimizing-branch test][route] the root-to-$x$ route in order $o$ is followed by the $x$-to-$y$ route in order $k$. Stable sorting their concatenation into order $o$ and combining the signed runs yields the center-to-$y$ route in that order. At most six earlier-path/later-path run interchanges cost at most $(d-1)^2/2$ unit squares apiece, and the six possible interchanges internal to the second route cost at most $(d-1)^2$ each. All squares stay in the patch because each axis keeps its original list of coordinates. Thus at most $9(d-1)^2$ internal plaquettes enter. For $d>1$ an active site consequently requires a witness of price at least
$$
 \delta=\tfrac12\left(\frac{\mathrm{frame\_cut}}{9(d-1)^2}\right)^2
$$
by the [source chord identity][chord]. On a single-site patch there is no active frame. There is a fixed number of possible witnesses per patch and any fine face witnesses at most a fixed number of coarse sites.

For $k$ specified distinct plaquettes with a common incident axis, use that direction as transfer time on the all-antiperiodic torus. The [signed multiple-plaquette transfer insertion (3)–(4)][face] with weight $\beta/2$ per selected plaquette gives
$$
 \left|\left\langle e^{(\beta/2)\sum_{P\;\mathrm{chosen}}\mathrm{price}(U_P)}
                         \right\rangle_{\rm A}\right|\le 2^{3k/2}
$$
in the actual signed partition units. At either positive mass all Pfaffians are positive, and the all-antiperiodic density is uniformly comparable to the physical thermal one on every fine field. At fixed mass this is the [physical seam comparison][seam]. At $+12/(25\beta)$ the [one-axis winding argument][angular] applies on every field: at each real seam $\operatorname{Re}D_m\succeq(12/(25\beta))I$, and a tilt of size $c/\beta$ costs at most $e^{c/\beta}-1$. This gives $C\beta$ for the tilted inverse and $C N^3\beta e^{-c'N/\beta}$ for the log Pfaffian seam change. The probability that all $k$ prices exceed or equal $\delta$ is consequently at most $C2^{3k/2}e^{-\delta\beta k/2}$, at both positive masses.

At negative running mass the [all-period angular comparison][angular] supplies a common good set with positive physical and all-antiperiodic Pfaffians, uniformly comparable normalized densities there, and absolute probability of its complement at most $Ce^{-c_0\beta^2}$ in either seam. For the chosen plaquettes the multiplier is at most $e^{\beta k}$ since each price is at most two. Passing its signed all-antiperiodic moment to the absolute measure costs at most $Ce^{\beta k-c_0\beta^2}$ in signed vacuum units. Markov's inequality in this absolute measure, comparison on the good set, and addition of the missing physical bad set therefore bound the simultaneous probability by
$$
 C2^{3k/2}e^{-\delta\beta k/2}+C e^{-c_0\beta^2/2},
 \qquad k\le c_0\beta/2 .
$$
For $j$ specified active sites, assign one large face to each. Each face belongs to at most $d^4$ coarse patches since each of the four fine center coordinates has at most $d$ choices for large $N$. The sum over the four axes of the numbers of distinct incident witnesses counts every distinct face twice. One transfer axis is therefore incident to at least $j/(2d^4)$ distinct witnesses, and there are at most $[6(d-1)^2d^2]^j$ assignments. The preceding estimates bound the joint active probability by $Ce^{-c\beta j}$ at the two positive masses, and by the same expression for $j\le\kappa\beta$ at negative running mass with a fixed sufficiently small $\kappa>0$. Connections from an endpoint of $e$ to an endpoint of $f$ contain a simple path of at least $D_0+1$ active sites. There are at most $2\cdot8^{j-1}$ initial paths of $j$ active sites from the endpoints of $e$. Use $j=D_0+1$ at positive mass. At negative running mass truncate at $j=\min(D_0+1,\lfloor\kappa\beta\rfloor)$. Equation (1) makes the mixed derivative zero outside this connectivity event. The fieldwise bound $z^2$ on it proves (6). The order of supremum and averaging in (6) keeps the fine field in its original absolute probability. The [independent review](posterior_frame_locality_review.md) also passes (6) to typical prescribed outputs under the original sampled output law, including the signed normalization at negative running mass.

**A fixed number of preceding physical blocks.** For $h\ge1$ fixed, draw the first $h-1$ ratio-three October gauge transitions under their actual kernels, with fixed allowed patches and $z_i\ge b\beta$ for a fixed $b>0$. In (6) use the last input $U_{h-1}$ for the fine argument of $K_z$, and average also over these earlier draws. The same estimates hold on the admissible tori with the distance on the last output graph and constants depending on $h,b$ and the patches. Indeed a fixed enlargement of the ancestry of a last site can be trivialized in an ordered fine tree. On it, sufficiently small fine plaquette chords and sufficiently small earlier noise increments force every input link needed for the last frame test to be small in that gauge. At each step the [local estimate for every supported predictor](../wilson/averaged_gap/wilson_mean_gap.md) is uniform and each increment adds at most its own chord. Iterating on successively smaller enlargements is the [fixed-depth flat-patch argument](../wilson/averaged_gap/terminal_only_ward.md). Thus every active site has a witness among finitely many fine plaquettes or earlier noise increments, each of positive threshold and bounded membership across the last sites. Among $j$ assigned witnesses a fixed fraction are distinct on one chosen level. For fine plaquettes use the preceding price estimate and the common-axis selection. For increments, conditional on all preceding levels and the tags on their own level, the noises on separate bonds are independent. At price threshold $\delta'>0$ each has probability at most $C(1+z_i)^{3/2}e^{-z_i\delta'}$, since a Haar ball of radius $(1+z_i)^{-1/2}$ bounds the one-bond normalizer below. This is at most $Ce^{-c_b\beta}$ eventually. There are only exponentially many witness assignments in $j$. This recovers the same joint active-site estimate, including the negative-mass truncation, and proves the extension to the actual second and later inputs.

**Size and exact evaluation of the largest frame sums.** For the physical inputs just described, let $v$ be the number of last coarse sites. The probability of a component of at least $k$ active vertices is at most
$$
 C v\,8^{2(k-1)} e^{-c\beta k} .                                         \tag{7}
$$
It holds at the two positive masses for every $k\ge1$, and at negative running mass for $1\le k\le\kappa\beta$. Indeed a connected component of that size contains a connected set of exactly $k$ vertices. With the first vertex specified there are at most $8^{2(k-1)}$ such sets: a traversal of a deterministically chosen spanning tree visits every vertex in $2(k-1)$ directed steps and recovers the set. Apply the joint active-site estimate before summing over these traversals.

Since $v\le N^4=e^{K_0\beta}$, for any fixed $p>0$ an integer $k$ with $ck>K_0(1+p/4)$ makes (7) at most $N^{-p}$ eventually, including at negative running mass. On the complementary event every factor in (1) has fewer than $k$ summed site labels. Let $M_0$ be the number of frame tags per site of the fixed last patch. A component of $j$ sites costs at most $C j M_0^j$ real operations and calls to the original local frame, predictor and weight functions, including the finite bond-tag sums. The full density at any $V$ therefore costs at most $C_k v$ on this event. No evaluation of the fine vacuum integral is part of this count. At the two positive masses the same linear bound holds in expectation without truncation: for a specified site the probability its component has at least $j$ vertices satisfies (7) with the factor $v$ omitted, so its expected $M_0^{\mathrm{component\ size}}$ is bounded by $1+C\sum_{j\ge1} (64M_0 e^{-c\beta})^j$. Summing over sites gives the assertion.

[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L73
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L148-L179
[route]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L105-L111
[chord]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L114-L122
[face]: ../wilson/signed_window/temporal_plaquette_transfer.md
[seam]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_quantitative_window.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
