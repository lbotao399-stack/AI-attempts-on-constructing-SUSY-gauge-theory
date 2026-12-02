# An exact Wilson gauge marginal with a sharp quadratic mass shift

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14/C15, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [66adc1c4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/66adc1c4). Apply the November [marked Grassmann marginal][qcd] to the original links *before* taking any Berezin coefficient. The [chiral marked comparison][chiral] requires keeping its induced interactions and oriented sources. The resulting bilinear mass shift has sharp uniform leading coefficient $2/3$ in stiffness units among plaquette-independent link selections. The first induced four-gluino coupling survives at precisely the same order in the original absolute gauge law.

## Exact link selection and integration

The lattice has $V=N^4$ sites, $3\mid N$, $\beta=4\log N$, and periodic space with the physical antiperiodic temporal spin seam. On an even torus encode the four coordinate parities in a four-bit integer, starting with bit zero for the first axis. Match the following pairs of parity vertices. Each entry gives one vertex and the bit flipped to reach its partner, using axes numbered from zero for this table:
$$
 (1,2),\ (3,3),\ (13,1),\ (8,0),\ (0,1),\ (6,0),\ (10,2),\ (4,3).
$$
All 16 vertices occur once. Every one of the 24 square faces of the parity cube contains exactly one matching edge: enumerate the six axis pairs and four assignments to the remaining two bits. At each site select its positive outgoing link in the direction assigned to its parity vertex. The incoming link in that direction is also selected. The selected bonds therefore form straight lines with two incidences at every site; each physical plaquette contains exactly one selected bond. There are $V$ such independent integration variables. On odd tori represent coordinates by $0,\ldots,N-1$, use the same rule, and discard selected edges which touch a vertex with some coordinate zero. A plaquette crossing a zero layer has at most one surviving edge. At a site outside the four coordinate slabs with coordinate in $\{N-1,0,1\}$ both selected incidences survive.

Freeze the remaining links. Each pure Wilson conditional law has density proportional to $e^{s v}$ against probability Haar, with $v=\operatorname{tr}_{\bf2}(J^{-1}U)/2$, $s=\beta L$, and $L$ the quaternion norm of its six-staple sum, $0\le L\le6$. The unit quaternion $J$ points along that sum in the link orientation which maximizes the Wilson factor. At $L=0$ any $J$ gives the same law. The conditional measures factor since no plaquette couples two selected variables. Write $B(R)$ for the original even Grassmann hopping exponent on that bond at adjoint matrix $R$. It includes its temporal seam. For example, in endpoint spin bases the rank-two Wilson projector gives two copies of the color bilinear, with singular values one on the retained spin slots. The backward hop is the skew transpose in the Majorana action with its original factor $1/2$. Thus the combined bond exponent is linear in $R$, with precisely these two spin copies. The Grassmann weight after integration is the unchanged exterior hopping weight times the product of the one-link Wilson normalizers and $\mathbb E_s e^{B(\operatorname{Ad}U)}$ on the selected bonds. For a marked polynomial insert it inside the same independent expectations before taking its ordered coefficient. All clover leaves that touch an integrated bond retain that bond inside their expectation.

By the [one-link character identity][character] the quadratic exponent on the bond is $B(\rho\operatorname{Ad}J)$, where $\rho=I_3(s)/I_1(s)$ for $s>0$ and $\rho=0$ at zero. These are the modified Bessel functions. If $Z(s)=\int e^{sv}dU$ and $y=Z'/Z$, then $1-\rho=4y/s$ and $y'=1-y^2-3y/s$ by the Haar integral. The function $s/(4+s)$ is a lower bound for $y$: it starts below $y=s/4+O(s^3)$ near zero, and the differential equation at a contact exceeds the barrier derivative by $5s/(4+s)^2$. Hence
$$
 1-\rho\ge c,\qquad c=4/(6\beta+4).
 \tag{1}
$$

## Sharp accretivity of the induced quadratic operator

Let $f(x)=\|\psi(x)\|$ for a unit spin-color field $\psi$, and let $D_{\rm eff}$ be the quadratic Wilson operator just obtained. For a selected bond with endpoints $x,y$ the real kinetic energy is bounded below by
$$
 (1-c)\,[f(x)-f(y)]^2/2+c\,[f(x)^2+f(y)^2]/2 .
$$
Indeed its mixed term is bounded below by $-\rho f(x)f(y)$ including the spin seam. On an unselected bond the usual scalar difference bound holds. At even periods this proves $\operatorname{Re} D_{\rm eff}\succeq(m+c)I$ for **all** exterior links. In particular at $N=36$, $m=-1/2592$, one has $m+c>1/26$ since $\beta<16$. This is a property of the exact quadratic coefficient in the marginal.

At odd periods put $G^2=\sum_{x,i\;\mathrm{sites,axes}}[f(x+e_i)-f(x)]^2$. Each coordinate slab of width three has squared norm at most $3/N+3\|\nabla_i f\|_2$. To verify this, the centered slab indicator on the coordinate circle has a periodic discrete primitive of supremum norm at most $3/2$: its oscillation is at most the sum of its positive increments, at most three. Sum by parts against $f^2$ and use $\sum_x|f(x+e_i)^2-f(x)^2|\le2\|\nabla_i f\|_2$. The four slabs thus cost at most $12/N+6G$. Completing the square gives
$$
 \operatorname{Re}D_{\rm eff}\succeq
 \left[m+c(1-12/N)-\frac{18c^2}{1-c}\right]I .                    \tag{2}
$$
Consequently for every $b<2/3$ and all sufficiently large admitted periods there is a uniform positive singular floor of order $1/\beta$ at $m\ge-b/\beta$.

For a converse, each selected link meets six plaquettes and the torus has $6V$ plaquettes. Every plaquette-independent list has size at most $V$. Freeze the exterior at identity. The actual mean rotation on every selected bond is $\rho(6\beta) I$. Test on a spatially constant field with temporal phase $e^{i\pi x_0/N}$. Its real Rayleigh quotient minus $m$ is at most $1-\rho(6\beta)+1-\cos(\pi/N)$, including the seam. Since $s(1-\rho(s))=4y(s)\to4$, no such schedule can give a **uniform real-part** floor with leading stiffness coefficient exceeding $2/3$. Equations (1)–(2) attain it. The angular estimate with coefficient $77/100$ uses a different probabilistic argument.

For an all-period finite range including small odd cutoffs one can select every temporal link at $x_1+x_2+x_3=0\pmod 3$ instead. All three spatial gradients remain. The bottom of the scalar spatial half-Laplacian with potential $c$ on that color is
$$
 \frac{9/2+c-\sqrt{(9/2+c)^2-6c}}{2}.
$$
Indeed the positive lowest vector on the spatial torus is constant on each color by translations, and the two unselected colors agree by inversion. The two resulting equations have diagonal entries $3+c,3/2$ and off-diagonal entries $-3,-3/2$. At $\beta\le575$ the smaller root exceeds $1/2592$: the polynomial evaluated at $1/2592$ is positive and $1/2592$ lies below its midpoint. Thus a factorized original gauge marginal with a gapped quadratic part exists at the fixed negative endpoint for all these periods.

## The local four-gluino term on physical exteriors

Take the logarithm of each normalized Grassmann factor with constant term one. Write it in the staple frame, so that the integrated rotation is $R=\operatorname{Ad}(J^{-1}U)$ and the bond exponent is $B((\operatorname{Ad}J)R)$. The quartic term is half the second centered moment of that exponent. In fixed endpoint spin bases the coefficient with one bilinear from each of the two distinct spin copies is the entrywise covariance of $R$, after rotating the color frame. Contracting identical matrix entries of these two copies gives exactly
$$
 \sum_{i,j\;\mathrm{color\ entries}}\operatorname{Var}_s(R_{ij})
 =3(1-\rho^2).
 \tag{3}
$$
This uses $\|R\|_{\rm HS}^2=3$ and $\mathbb E_s R=\rho I$. The sign in (3) uses the two interleaved bilinears in their original order; moving both left endpoints together incurs their Grassmann interchange.

The full leading term is also explicit. In an orthonormal staple color frame let $L_i$ be the infinitesimal real rotation about its $i$th axis with unit angular speed. For $J=I$ a unit quaternion with imaginary vector $v$ gives $R=I\pm2\sum_i v_i L_i+O(|v|^2)$ near the identity, where the sign depends on the orientation of the quaternion coordinates and disappears in the square. The sums here are over the three color axes. In the one-link law $\sqrt{s}\,v$ tends to a standard three-dimensional Gaussian with convergence of all fixed moments. In the chart with positive scalar coordinate the density is proportional to $e^{s\sqrt{1-|v|^2}}(1-|v|^2)^{-1/2}$; outside any fixed neighborhood of identity the normalized mass is exponentially small. Scaling the chart and using $1-\sqrt{1-|v|^2}\ge |v|^2/2$ proves the claim. Thus
$$
 s\,\big[\log\mathbb E_s e^{B((\operatorname{Ad}J)R)}
                  -B(\rho\operatorname{Ad}J)\big]
    -2\sum_{i\;\mathrm{color\ axes}}B((\operatorname{Ad}J)L_i)^2\longrightarrow0
 \tag{4}
$$
coefficientwise, uniformly in $J$. For degree $2k$, $k\ge3$, the cumulant is bounded by $C_k s^{-k/2}$ for $s\ge1$ using the centered moments of $R$ and multilinearity. At a single bond $k\le6$ by the two three-color spin copies. This proves (4) in any fixed norm of the complete finite local coefficient vector.

For a selected link let $q_p$ be the fundamental half-trace of each of its six incident oriented plaquettes in the actual field. Evaluating its staple at the actual link gives
$$
 0\le6-L\le\sum_{p\ni e\;\mathrm{plaquettes}}(1-q_p).
$$
In the original absolute law on the whole bare cap the mean of the right side is $O(1/\beta)$, and the variables $\beta(1-q_p)$ are uniformly integrable as $N\to\infty$. For the latter use the [entropy per site](endpoint_pfaffian_pressure.md) in the [one-face tail inequality](fixed_sector_absolute_pressure.md) with the original pure Wilson reference. The same bounds hold on each fixed-negative-mass Pfaffian-sign sector by that proof. On $L<3$ one incident defect is at least $1/2$, so $\beta\Pr(L<3)\to0$. On $L\ge3$, $\beta(1-\rho)=4y(\beta L)/L$ differs from $2/3$ in $L^1$ by $O(\mathbb E(6-L)+1/\beta)$. It follows in these original exterior probabilities that
$$
 \beta(1-\rho)\longrightarrow 2/3,\qquad
 3\beta(1-\rho^2)\longrightarrow4
 \quad\text{in }L^1 .
$$
In (4) replacing $s$ by $\beta$ on the left makes the coefficient on the right $1/3$ instead of $2$. On the bad event the finite local coefficients are uniformly bounded before scaling, and $\beta\Pr(L<3)\to0$ pays the loss. The resulting $L^1$ statement holds for the entire coefficient vector in its staple frame, and also for its mean absolute error over the selected list by the one-link bound. This supplies a positive density of exactly integrated Wilson bonds, their sharp quadratic accretivity coefficient, and the leading induced interaction with the actual Majorana spin and color. The complete remaining gauge and fermion integrations, their volume growth and the original signed Ward sign are open.

[Positive quadrature with original clover marks](finite_wilson_link_cubature.md). [Exact geometry and tensor replay](check_independent_wilson_link_marginal.py). Distinct OpenAI Codex AI reviewer `transfer_review` checked the parity matching, odd seams, barrier, contracted quartic sign, physical tails and leading cumulants.

[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[character]: ../../stage45_wilson_probe_noise_20261128/b08_projection_noise.md
