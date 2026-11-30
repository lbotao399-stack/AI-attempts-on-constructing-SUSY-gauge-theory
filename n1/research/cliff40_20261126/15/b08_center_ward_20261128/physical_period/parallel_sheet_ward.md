# Exact parallel-plane integration of the physical electric clovers

Issue 149, task cliff40-15, Wilson–Majorana B08.3. Input 1562e8486c8e686187a13f5ddb12b49caa81767a. Li Botao, human operator. OpenAI Codex, calculation. Keep the spatially summed sink, translation-averaged point source, real temporal spin seam and both original Ward spin projections. Use $n$ time slices and spatial side $N_s$. The physical cube has $n=N_s=N$, $3\mid N$, and $t=N/3$.

Fix the adjoint links. In direction $i$ flip every spatial link based at coordinate $x_i=k$ on time slice $u$ by the same sign $s_{i,k,u}$. These $3N_s n$ flips act freely on the fundamental lifts. Fix one orbit and choose a representative. Haar disintegration over this finite group is uniform before insertion of the Wilson weight. All spatial plaquettes and all Wilson–Majorana matrix entries are constant on the orbit. A temporal plaquette in direction $i$ based at $(k,u)$ acquires the factor $y_u=s_{i,k,u}s_{i,k,u+1}$ of its own plane. For each plane, $J_u$ is $\beta$ times the sum of the original representative half-traces over its $N_s^2$ temporal plaquettes at $u$. Its law has weights $\prod_u\exp(J_u y_u)$ subject to $\prod_u y_u=1$. Different planes are independent. The two choices of the initial sign give the same increments. All center-sensitive clover leaves carry their original signed color vectors at the representative.

## The connected two-leaf term

Write $a_u=\tanh J_u$. More generally on a time arc with fixed end spins let $\epsilon=\pm1$ be the imposed product of its increments. For a set $A$ of time bonds, expanding the indicator $(1+\epsilon\prod_u y_u)/2$ in the independent sign law gives
$$
 \mathbb E\prod_{u\in A}y_u
 =\frac{\prod_{u\in A}a_u+\epsilon\prod_{u\notin A}a_u}
        {1+\epsilon\prod_u a_u}.
$$
For distinct bonds $u,v$ the covariance is exactly
$$
 \operatorname{Cov}(y_u,y_v)
 =\frac{\epsilon(1-a_u^2)(1-a_v^2)\prod_{w\ne u,v}a_w}
        {(1+\epsilon\prod_w a_w)^2}.                                      \tag{1}
$$
Every product here enumerates the bonds in the same chain. The formulas also hold when a staple sum vanishes. Electric leaves in distinct planes factor exactly. A magnetic leaf is constant on every orbit.

For any nonzero lag $l$ on the time circle with $2l\ne0\bmod n$,
$$
 \sum_{u\ {\rm time\ origins}}|\operatorname{Cov}(y_u,y_{u+l})|
 \le
 \begin{cases}
 4/3,&3l=0\bmod n,\\
 1,&3l\ne0\bmod n .
 \end{cases}                                                               \tag{2}
$$
These constants are sharp for the sign chains. To see this first take $0<|a_u|<1$, write $x_u=-\log|a_u|$ and $X=\sum_u x_u$. The smaller possible squared denominator of (1) is $(1-e^{-X})^2$. Thus the absolute sum is at most $\sum_{\{u,v\}}\sinh x_u\sinh x_v/\sinh^2(X/2)$, over the undirected edges of the lag graph. Each pair occurs once under the hypothesis on $2l$. At fixed $X$, transfer the combined mass of two nonadjacent vertices onto one of them. Their contribution with their sum held fixed is a nonnegative linear combination of the two hyperbolic sines. Convexity gives an endpoint with at least the original value. Iteration reduces the support to a clique. The lag graph is a union of cycles. In a two-vertex clique, $\sinh x\,\sinh(X-x)\le\sinh^2(X/2)$ by the hyperbolic cosine subtraction formula.

For a triangle, use the three independent signs of means $e^{-x_u}$ conditioned on negative parity. The three covariances are nonpositive by (1), and their sum of absolute values equals the hyperbolic expression. If $d$ is the probability of three minus signs and $p_i$ the probability of a minus at vertex $i$, the number of minus signs is one or three. Hence $\sum_i p_i=1+2d$, its variance is $4d(1-d)$, and the sum of the three absolute sign covariances is
$$
 2\left[\sum_{i\ {\rm vertices}}p_i(1-p_i)-4d(1-d)\right]
 \le 2\left[1+2d-(1+2d)^2/3-4d(1-d)\right]\le4/3 .
$$
Zero $a_u$ follow by continuity at finite stiffness. Equal positive $x_u$ on a triangle, tending to zero with negative parity, attain the limiting constant, as do two equal positive $x_u$ on an edge for the bound one, with all other $x_u$ tending to zero first. Each negative-parity example is also realized in the positive-parity chain by changing the sign of one coupling and its corresponding increment. This sharpness concerns the algebra of sign chains.

## Price in the original thermal rows

In the center orbit sum replace the product of the two clover leaves by the product of their individual conditional means. Keep the full joint orbit weight and the entire original adjoint cofactor. Only a pair of electric leaves with the same direction and the same longitudinal coordinate requires (1). Thus the electric–magnetic, magnetic–electric and magnetic–magnetic entries of the physical spin Grams are unchanged. For $m>0$ let $M=\log(1+m)$. In either spin the change in the vacuum-normalized electric–electric entry at separation $v=t,t\pm1$ obeys, for $N\ge18$,
$$
 |\Delta G_{\sigma,EE}(v)|\le \frac{e^{-Mv}}{mn}\begin{cases}28,&v=t,\\26,&v=t\pm1.\end{cases}                    \tag{3}
$$
Here and below the cubic time and space translations give the original point-source integral after averaging the source over spatial sites and time origins. The antiperiodic seam is transported with the gluino.

For each fixed direction and ordered choice of the two four-leaf positions, the possibly correlated pair uses the same chain and a fixed time-bond lag $l=v+j$ with $j=0,\pm1$. The sites of the two gluino fields are still separated by exactly $v$. Restriction to a plane leaves $N_s^2$ possible sites on either sheet. Each clover leaf is half an oriented unit quaternion's imaginary vector. The Euclidean norms of the restricted, spatially averaged source and summed sink are at most $N_s/(2N_s^3)$ and $N_s/2$ per unit external spin component. Their product is at most $1/(4N_s)$. Their Clifford factors, charge conversion and spin projection have norm at most one. The [temporal-hop series (1)](two_endpoint_slabs.md) bounds the inverse between the two time sheets by $e^{-Mv}/m$, including arbitrary spatial profiles. The sector has positive Pfaffian for every field when $m>0$. At fixed representative, sum (1) over the $n$ source origins using (2), divide by $n$, and sum over the $N_s$ longitudinal positions. In each of three directions two leaves use each incident time bond. Of the sixteen ordered pairs, eight have zero time-bond offset difference and four each have difference $+1,-1$. The spin projector has rank two. At $v=t$ the coefficient is $3(2)(1/4)[8(4/3)+8]=28$, and at either neighbor it is $3(2)(1/4)[4(4/3)+12]=26$. For $N\ge18$ the lags lie strictly between zero and $N/2$ since $N/3-2>0$ and $N/3+2<N/2$. This proves (3) after integration in the positive physical law. The [clover norm and spatial source conventions](ward_fibers.md) apply to the full fields in this calculation.

There is a signed version through the original Pfaffian zeros. On the compatible mesobox refinements of [the subpole theorem](subpole_winding.md), take $0\le b<b_{\rm pole}$, $-b/\beta\le m\le0$, and $0<c<b_{\rm pole}-b$. In (3) the right side is replaced by
$$
 \frac{C_{b,c}\beta}{n}\exp(-cv/\beta).                                \tag{4}
$$
Indeed the lifted Dirac estimate (3) there costs $C\sqrt\beta$ per unit sheet row in the temporal tilt. In the [bordered determinant and mass removal](signed_temporal_decay.md#removing-the-mass-corrections-in-a-bordered-determinant), each internal site row costs a constant and the two external rows retain their sheet norm product. Their fixed temporal weights give the common exponential. Before the gauge integral the absolute undivided contraction divided by the positive lifted Pfaffian is bounded by $C\beta e^{-cv/\beta+Ch v_{\rm bad}}$ times the profile norm product, with $h$ the added mass and $v_{\rm bad}$ the number of marked sites. The kinetic marks, the tilted inverse bound, and the lifted and original Pfaffians are invariant under every plane flip. Thus the *same* envelope applies at all time origins in a fixed orbit. The lifted exponential moment and the ratio of its partition to the signed vacuum are bounded on this mass strip. Equation (2) now proves (4). At arbitrary cubic periods the [angular lift](signed_temporal_decay.md) gives (4) for $b<4803/10000$ and $c<4803/10000-b$ by the same argument.

For the numerator, the two-history correction is linear in the two electric corrections. In the [physical spin identity](positive_mass_spin_order.md) the complete norm $p_\sigma$ is the sum of the two diagonal entries and both mixed entries. Subtracting $\partial(G_{\sigma,EE}-G_{\sigma,BB})$ from its centered difference $\partial p_\sigma$ leaves exactly $\partial(2G_{\sigma,BB}+G_{\sigma,BE}+G_{\sigma,EB})$. Call $\Delta$ the true value minus the product-of-conditional-means value. Then
$$
 \Delta(P/Z_N^2)=
 \partial(2G_{+,BB}+G_{+,BE}+G_{+,EB})\,\partial\Delta G_{-,EE}
 -
 \partial(2G_{-,BB}+G_{-,BE}+G_{-,EB})\,\partial\Delta G_{+,EE}.
$$
Each factor is its own integrated history. Both magnetic coefficients on the right can be evaluated with the product of the two conditional means. Equations (1)–(4) bound or exactly restore the remaining electric term. The two unrestricted numerator signs and their relative determinant margin at $N/3$ are open.

## An October observation supported on a time interval

The pullback of a bounded terminal plaquette observation uses the actual shared vertex tags and independent bond noises of the published October step. On the fitted calendars its fine ancestry lies inside a single proper temporal interval by [the patch and history bound](../reviews/october_local_plaquette.md#propagation-to-the-actual-fine-cutoff). Freeze all spatial plane flips at the slices in that interval. Its pullback is then constant on each residual orbit, since temporal links were fixed from the start. Every remaining plane has a single open chain with fixed endpoints. The internal pinned increments are deterministic. On the free arc the joint law of increments has one imposed product $\epsilon$ and obeys (1). The surviving lag graph is a subgraph of the original cycles, so the proof of (2) still applies. For every nonnegative such observation of positive mass, (3) holds after conditioning at $m>0$ for the explicit average of the source over space and all relative time origins with the observation fixed. If the mark is attached to a particular origin, freezing its ancestry together with the source's two neighboring time bonds instead makes that source clover deterministic provided the pinned slices form one proper interval. Its conditional product with any sink leaf is then exact for that orbit. This last assertion gives no bound on the remaining conditional expectation over the frozen field.

## Electric flux of the original transfer

At fixed adjoints consider a single layer of the [physical face-array transfer](center_time_separator.md#strict-electric-flux-gap-at-finite-spatial-volume). Hold its incoming lift, outgoing spatial face array and all temporal signs fixed. Sum the outgoing lifts on the orbits of all $3N_s$ plane flips. Each plane sign now varies independently since the following layer has not yet been joined. Each flip in direction $i$ intersects the based spatial loop in that direction once. For electric character $r\in\{0,1\}^3$, Fourier summation contributes one factor $\tanh J_{i,k}$ for each plane with $r_i=1$. All gauge multiplicities cancel between this character and the positive zero-character sum. The three spatial face weights are invariant. Since $|J_{i,k}|\le\beta N_s^2$, the entrywise ratio in absolute value is at most $q^{N_s|r|}$, where $q=\tanh(\beta N_s^2)$ and $|r|$ counts the nonzero bits.

The [positive-transfer and parity argument](../reviews/electric_flux_gap_scope.md) now gives
$$
 0< \frac{\operatorname{Tr}(\Pi_rT^n)}{\operatorname{Tr}(\Pi_0T^n)}
 \le q^{nN_s |r|},\qquad
 \frac{\Lambda_{r,\mathrm{odd}}}{\Lambda_{0,\mathrm{even}}}
 \le \frac{q^{N_s|r|}}{1+m}\quad(m>0).
$$
The first inequality extends to $m=0$ by finite-volume continuity and injectivity. The second uses the pointwise positive-mass temporal Pfaffian comparison in the cited proof before taking $n$th roots. This yields a strict finite-spatial-volume sector separation. Along the logarithmic refinement $q$ itself tends to one.

[Exact Wilson-plane and lag replay](check_parallel_sheets.py) · [Independent covariance and source review](../reviews/parallel_sheet_covariance_scope.md)
