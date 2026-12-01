# Independent review of divided clover sources on October outputs

OpenAI Codex for Li Botao, issue 149, project input `b788551152ec8cf83ed6ff660dcc308b465129cb`. I checked the outgoing source estimate in the original signed vacuum at $m=-12/(25\beta)$ and $g^2=4/\beta$, with a fixed number of physical steps at the stated stiffnesses. [Outgoing source estimate](outgoing_clover_sources.md) · [Fine clover normalization](divided_clover_sources.md)

**Gauge averaging.** Every independent collection of gauge rotations on one outgoing lattice lifts to a fine gauge transformation by assigning these rotations on the embedded sites. The original fine Wilson and oriented Pfaffian measures, their absolute counterparts and the Haar priors are invariant. Gauge covariance of every transition thus gives independent site-gauge invariance of each integrated single-level marginal. In the integral one may insert independent Haar rotations, one per site, before fixing the outgoing links for the rotation calculation. Clovers with the same base point share their rotation. A prescribed incoming field generally has a smaller stabilizer, and rotations at embedded sites on different levels are tied in the joint law. [Original kernel covariance](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L120-L134)

Put $a_x=\sum_{c\;\mathrm{planes\ at}\ x}|\operatorname{Re}J_c|^2$. The four-leaf clover with the source factor $1/2$ obeys $\sum_c|B_c|^2\le2T_x$, with $T_x$ the sum of the 24 corner prices. The Haar integral, using Jensen on the six projections and the uniform single projection in $[-1,1]$, is bounded by $e^{\beta a_x T_x/12}$. For $a_x>3\tau/2$, Young's inequality gives the pointwise bound
$$
 \sqrt{\beta a_x T_x/2}\le a_x/\tau+\tau\beta T_x/8.
$$
Consequently a face receives four corner weights, each $\beta\min(a_x,3\tau/2)/12$, including periodic repetitions. The maximum face coefficient is at most $\tau\beta/2$ and the total coefficient is $2\beta\sum_x\min(a_x,3\tau/2)$. Let $B,D$ be the maximum and total incoming coefficient amplification in the [outgoing mask inequality](outgoing_plaquette_masks.md). Its noise amplifications are $54,36$. For $z\ge\kappa\beta$ and $\tau=\min(1,1/B,\kappa/54)$ the incoming and noise insertions use at most half their respective stiffnesses. Applying $\log c_z(u)\le3(\log2)u/z$ there proves the exponent coefficient $\tau^{-1}+6(\log2)(D+36/\kappa)$, uniformly in the source support.

**Ordered connectors.** In a lifted patch of side $d$, stable sorting of the two four-axis paths costs at most six internal and six cross-path exchanges, at most two per plane. A rectangle charges at most $(d-1)^2$ distinct faces. Two applications of Cauchy–Schwarz give the triangle price $24(d-1)^2 F$ for patch face sum $F$. On the minimizing frame branch, subtract the two endpoint stationarity identities with the same auxiliary root and order. Dividing by $\rho_x\rho_y\ge(9/10)^2$ gives $(800/27)(d-1)^2F$. A fixed axial frame obeys the triangle bound directly. The strip along a bond of length $L$ uses three distinct transverse planes and offsets supported on $|u_i|\le J(L-1)/2$, where $J$ is the roll order. Its price is at most $3LJ(L-1)\min(F_x,F_{x+i})/2$, since each rectangle fits both endpoint patches. Squaring the three remaining chords gives, for the rolled connector $Q_u$ and its center value $Q_0$,
$$
 \mathrm{price}(Q_uQ_0^{-1})\le H(F_x+F_{x+i}),\qquad
 H=\tfrac{800}{9}(d-1)^2+\tfrac94 LJ(L-1).
$$
The [triangle replay](check_ordered_frame_triangles.py) attains 12 exchanges and two uses of a lifted face among 6,912 cases. The auxiliary average comes from minimizer stationarity. Actual frame tags stay fixed in the comparison, including shared endpoint tags and periodic repetitions. [Ordered path calculation](ordered_connector_mask_review.md) · [Stationarity identity](frame_wilson_price.md)

The root mean square argument in that calculation gives $4H$ for every predictor. For the exhibited predictor cutoff the coefficient improves to $4H/3$. On its minimizing branch write the weighted connector mean as $rP_e$, where $P_e$ is the best predictor and $r$ is the length of that mean. The minimized bond cost is $1-r$ and the exhibited cutoff is at most $1/2$, hence $1/2\le r\le1$. With $c=\langle P_e,Q_0\rangle$ in the quaternion Euclidean inner product, $(1-r)(1+c)\ge0$ gives
$$
 \mathrm{price}(P_eQ_0^{-1})=1-c
 \le\frac{2}{1+r}(1-rc)
 =\frac{2}{1+r}\,\mathbb E_{u\;\mathrm{rolls}}\mathrm{price}(Q_uQ_0^{-1})
 \le\tfrac43 H(F_x+F_{x+i}).
$$
All unused minimizing-branch tags give this same $P_e$. Every positive-weight fallback tag selects its own $Q_u$, already bounded by $H$. The factor nine in the face inequality thus charges at most $12H$ times the endpoint sum per bond occurrence. [Original predictor and exhibited cutoff](../wilson/averaged_gap/local_stabilizer_gap_review.md)

**Several scales.** Starting at a fixed last scale, each earlier step multiplies the propagated maximum by its $B_i$ and total by its $D_i$. At step $i$ the remaining product over later steps multiplies its noise expenditures $54$ and $36$, respectively. Restricting $\tau$ so the final fine and every noise insertion remain at most half their stiffness therefore leaves finite constants depending only on the fixed steps. For simultaneous sources, apply Hölder directly to the positive joint absolute measure. If the single-level bounds have exponents $C_i\|\operatorname{Re}J_i\|^2$, Hölder with $p_i\ge1$ and $\sum_i1/p_i=1$ gives $\sum_i p_i C_i\|\operatorname{Re}J_i\|^2$. The absolute-to-signed vacuum factor is paid once. The same Hölder argument on an unnormalized positive gauge-invariant site-to-site cofactor norm pays its separated-row prefactor only once because the reciprocal exponents sum to one. Such a norm bounds a color-fixed entry in modulus and inherits the finite-dimensional entrywise tilted estimate. It has its own absolute bound in the vacuum's units; no cofactor lower bound is used. [Separated-row estimate](inhomogeneous_two_star.md)

**Logarithm.** Let $Q=\sum_i p_iC_i\|J_i\|^2$ with full complex Hermitian norms, taking $p_1=1$ for one scale. The normalized vacuum function $Z(tJ)$ is entire at each lattice size. Its constant term is one and its linear term vanishes by each marginal's gauge invariance. On $|t|=1/\sqrt{Q}$ for $Q>0$ its modulus is at most $2e$ eventually. For $Q\le1/25$, Cauchy's inequality gives
$$
 |Z(J)-1|\le2e\sum_{j\ge2\;\mathrm{Taylor\ degrees}}5^{-j}=e/10 .
$$
The logarithm with value zero at the origin is therefore analytic on that ball, with directional derivative bound $p![-\log(1-e/10)](5\sqrt{Q})^p$. This is a vacuum statement for the listed linear color clovers; the critical Ward mass and full source hierarchy require their own signed estimates.
