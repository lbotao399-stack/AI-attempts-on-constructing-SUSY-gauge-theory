# Deterministic physical cold-to-hot odds on the measured translation orbits

Independent reviewer OpenAI Codex, scope_review, 29 November 2026. Wilson–Majorana B08.3, issue 149. Give the complete translation orbits of the cold and hot fields equal probability before including the physical Wilson and Pfaffian factors. Integrate every fundamental center lift with its Wilson weight. Take $V=N^4$, $\beta=4\log N$ and the full bare-mass interval $|m|\le1/2592$. The data-dependent inequalities below use the plaquette-energy enclosure, the hot closed-surface price, and strict accretivity of the original Wilson matrices. The short-loop calculation and the heat-trace remainder are deterministic. [Rational replay](replay_physical_odds.py) · [Spatial accretivity](../physical_period/spatial_gap.md) · [Center prices](center_surface_price.md)

The following numbers are strict lower bounds on $V^{-1}\log(\text{cold weight}/\text{hot weight})$ throughout the interval.

| $N$ | 8 sweeps | 16 sweeps | 48 sweeps |
|---:|---:|---:|---:|
| 36 | $123/100$ | $1/4$ | $7/500$ |
| 39 | $111/100$ | $1/4$ | $1/100$ |
| 42 | | $27/100$ | |
| 48 | | $3/10$ | |

**Trace integral.** Put $a=4+m$, $n=12V$, $D=D_W(m)$ and $B=aI-D$. The four directional hopping operators have norm one, hence $\|B\|\le4$. The certified real part of $D$ is at least $hI$ on each measured field, with $h\ge1/4096$ sufficient below. The original oriented Pfaffian $P_m$ is positive by continuation in $m$ and $2\log P_m=\log|\det D|$. Applying the scalar Frullani integral to every eigenvalue of $D$ in the right half-plane gives
$$
 \log P_m=6V\log a+
 \frac12\int_0^\infty
   \frac{n e^{-at}-\operatorname{Re}\operatorname{Tr}e^{-tD}}{t}\,dt .
$$
Fix an integration time $T>0$. The common per-site term is $6\log a+6\int_T^\infty e^{-at}dt/t$. Through degree $J$ the field-dependent correction per site is
$$
 -\frac1{2V}\sum_{k=1}^{J}
 \frac{\operatorname{Re}\operatorname{Tr}B^k}{k!}
                   \int_0^T e^{-at}t^{k-1}\,dt .
$$

**Long-time bound.** Schur triangularization writes the real parts of the eigenvalues on the diagonal of a unitary conjugate of $\operatorname{Re}D$. Jensen's inequality applied in each diagonal vector gives $\sum_j e^{-t\operatorname{Re}\lambda_j(D)}\le\operatorname{Tr}e^{-t\operatorname{Re}D}$. The massless real Wilson part is a scalar nearest-neighbor covariant Laplacian with orthogonal color parallel transports. Expanding the adjacency exponential in closed walks and taking absolute traces of unitary transports, including the seam, gives
$$
 |\operatorname{Tr}e^{-tD}|\le n e^{-mt} B_N(t),\qquad
 B_N(t)=\left(\frac1N\sum_{j=0}^{N-1}
                 e^{-t(1-\cos(2\pi j/N))}\right)^4 .
$$
For $t\ge64$, split each eigenvalue term at 64 and use $\operatorname{Re}\lambda\ge h$. The absolute trace is at most $n e^{-h(t-64)+64/2592}B_N(64)$. The integral of $e^{-h(t-64)}/t$ from 64 to infinity is less than six by splitting at 4096 and using $\log64+1<6$. From $T$ to 64 the positive majorant $e^{t/2592}B_N(t)/t$ is convex as a finite positive sum of $e^{ut}/t$ with real $u$. The trapezoidal sum using sixteen equal subdivisions between consecutive points of $T,2,4,8,16,32,64$ above $T$ is therefore an upper bound.

**Short-time bound.** For a real angle $\theta$, the operator $4I-\operatorname{Re}(e^{i\theta}B)$ is also a covariant nearest-neighbor Laplacian. In direction $\mu$ the forward shift carries the spin multiplier $e^{-i\theta\gamma_\mu}$ together with the original color transport, and the reverse edge carries its adjoint. These spin-color transports are unitary. The same closed-walk bound and Schur argument give $|\operatorname{Tr}e^{s e^{i\theta}B}|\le n e^{4s}B_N(s)$ for every angle. Cauchy's formula at $s=k/4$ thus gives
$$
 \frac{|\operatorname{Tr}B^k|}{n4^k}
 \le\min\!\left(1,\frac{k!e^k}{k^k}B_N(k/4)\right).
$$
Closed paths of odd length below $N$ vanish. A two-step return has complementary spin projectors and vanishes. At lengths four, six and eight the respective upper bounds improve to
$$
 \frac3{128},\qquad\frac{33}{2048},\qquad\frac{1743}{131072}.
$$
The separate two-half enumeration in the replay multiplies the unnormalized projectors $1\pm\gamma_\mu$ in the 16-element ordered Clifford basis. It joins every pair of half-walks with opposite lattice displacements. Only two equal Clifford masks contribute to the normalized spin trace of the product; for a mask of size $j$ their scalar product sign is $(-1)^{j(j-1)/2}$. The three-dimensional color trace has magnitude at most three. Dividing the resulting sum of absolute scalar coefficients by $8^k$ proves the three bounds. This checks the cyclic-loop enumeration independently, including immediate reversals through their zero spin products.

For each omitted degree $k\le32$, multiply its bound above by
$$
 \frac{6}{k(1-T/2592)}\left(1-e^{-4T}
                       \sum_{j=0}^{k-1}\frac{(4T)^j}{j!}\right).
$$
This follows by integrating the positive Taylor majorant on $[0,T]$. At higher degrees use $e^{-4t}\le1$ and sum the factorial majorant geometrically starting at $k=33$. To evaluate the free heat trace in rational arithmetic, the average of $\cos^j(2\pi l/N)$ over $l$ is exactly $2^{-j}\sum_{2u-j\equiv0\bmod N}\binom ju$ with $0\le u\le j$. Use the first 193 Taylor terms of $e^t$ in its denominator and add the positive geometric factorial remainder to the numerator for the average of $e^{t\cos(2\pi l/N)}$. The helper rounds the two final error contributions individually upwards to thousandths per site.

| Retained degree $J$ | $T$ | One-field absolute error per site, all four periods |
|---:|---:|---:|
| 2 | 1 | $147/1000$ |
| 4 | $31/16$ | $52/1000$ |
| 6 | $33/16$ | $40/1000$ |

In particular $\log P_m/V\ge6\log(4-1/2592)-147/1000>8.16$ by the first row and the positivity of the common tail. This is an absolute four-dimensional lower bound at each mass. The error table also gives a two-field comparison in which the common term cancels exactly.

**Fourth moment from the plaquette energy.** Let $u_p=\operatorname{tr}_{\mathbf2}U_p/2$. For each elementary plaquette, eight based oriented walks have normalized-projector spin trace $-1/2$ and the same real adjoint trace $4u_p^2-1$. Thus
$$
 \operatorname{Tr}B^4=-4\sum_p (4u_p^2-1).
$$
Its contribution to $\log P_m$ through time $T$ is $(2a^4)^{-1}[1-e^{-aT}\sum_{j=0}^3(aT)^j/j!]\sum_p(4u_p^2-1)$. Denote the measured cold plaquette energy by $E_c=\sum_p(1-u_{p,c})$. Since $u_{p,h}^2\le1$ and $u_{p,c}^2\ge1-2(1-u_{p,c})$, the cold-minus-hot fourth-moment correction is bounded below by $-4E_c/(4-1/2592)^4$. This allows the degree-four row to decide the 48-sweep comparisons using only the measured fundamental energies.

**Original center partition and score.** On the full set of center lifts the mass-dependent Pfaffian is constant. For the hot field let $c>0$ be a certified mean price on every realizable negative relative plaquette set. All such sets have the same center-kernel multiplicity. Summing over all subsets of the $6V$ plaquettes bounds the hot partition factor relative to the common flat multiplicity by $(1+N^{-8c})^{6V}$. The cold corresponding factor is at least one. The physical log odds per site are consequently bounded below by
$$
 \frac{4\log N}{V}(E_h-E_c)
 -\begin{cases}
 294/1000,&8\text{ or }16\text{ sweeps},\\
 104/1000+4E_c/[V(4-1/2592)^4],&48\text{ sweeps}
 \end{cases}
 -6N^{-8c}.
$$
The replay checks the hot and cold energy intervals against the field SHA-256 in their center-price receipts before evaluating this expression. It bounds $\log N$ below by the first 18 positive terms of $5\log2+\log(N/32)$ in the respective expansions of $2\operatorname{arctanh}[(u-1)/(u+1)]$. A positive Taylor lower sum for $e^{8c\log N}$ supplies the upper bound on the center correction. Each cold and hot field retains its own sea factor. Equal bare weights apply to the two measured orbits. Their weights in the unrestricted distribution of adjoint exteriors remain open.

For the variation over this cap, the spatial gaps of the measured fields exceed $h=1/1024$ after the negative mass shift. With $x=2592m$,
$$
 \partial_x\log P_m=\frac{\operatorname{Re}\operatorname{Tr} D^{-1}}{2\cdot2592},
 \qquad 0\le\partial_x\log P_m\le \frac{6\cdot1024}{2592}V<3V .
$$
The first inequality follows from $\operatorname{Re}D^{-1}=D^{-\dagger}(\operatorname{Re}D)D^{-1}$. Hence effective hot-to-cold mixing weights less than $e^{-bV}$ have absolute $x$ derivative at most $3V e^{-bV}$ after normalization, with $b$ taken from the table. No stochastic log-determinant input enters these bounds.

**Physical positive-volume union with no bare-weight choice.** Fix any rooted spanning tree of the periodic lattice. In $SO(3)$ the invariant link distance used here is the minimum of the two fundamental unit-quaternion chord distances over the signs of one lift. Trivialize all tree links by vertex gauges taking the root gauge equal to the identity. For a fundamental field the corresponding construction can be made on its adjoint projection; the residual freedom under the full vertex gauge group is then a simultaneous conjugation of the $d=3V+1$ remaining $SO(3)$ links. Product Haar measure pushes to product Haar measure on these $d$ links: condition on the $V-1$ tree links and multiply each independent non-tree Haar link by the resulting fixed endpoint rotations. No field-dependent Jacobian occurs. Independently the original fundamental Haar measure conditional on the adjoint field assigns uniform weight to the $2^{4V}$ link signs. Its physical density is their Wilson average times the common Pfaffian. It is invariant under every vertex gauge and spacetime translation.

For each reference field take the product of open chord balls of radius $r=2^{-76}$ on its $d$ tree-gauge coordinates, saturate it by simultaneous conjugations, restore all vertex gauges and center lifts, and take its full spacetime translation union. Denote the cold and hot events by $C$ and $H$. The radius and the events are independent of the bare mass. Let $w_c,w_h$ be their reference physical densities after center integration, with the common flat-center Haar factor included. Write $I(C),I(H)$ for the unnormalized physical integrals. Their positivity follows from the open boxes and the accretivity bound on them.

If the $d$ coordinates are within chord $\rho\le2r$ of a reference, choose the nearest fundamental sign separately on each, and take identity tree links on both fields. Join corresponding quaternions by shortest great-circle paths run in unit time; their speeds are at most $2\rho$. At each intermediate point the directional two-projector hopping change from the reference costs at most $2\rho$ per direction, and its path derivative costs at most $4\rho$ per direction. The reference real-part gap above $1/1024$ persists above $1/2048$ since the full change is bounded by $8\rho$. The log-Pfaffian derivative along this path has absolute value at most $6V(2048)(16\rho)$. The fundamental Wilson log weight changes by at most $24\beta V\rho$ by telescoping the four endpoint link factors in each plaquette. This endpoint cost applies uniformly on matched center lifts, hence to their sum. With $N\le48$, the ratio of the local physical density to the corresponding reference density lies in
$$
 [\exp(-2^{18}V\rho),\ \exp(2^{18}V\rho)] .
$$
Any global conjugation and translation preserves these comparisons.

Let $v(r)$ be the normalized $SO(3)$ Haar measure of one chord ball. One unsaturated product box gives $I(C)\ge v(r)^d w_c e^{-2^{18}Vr}$. Cover the residual conjugating $SU(2)$ by a net of mesh $\delta=r/(4V)$ in fundamental quaternion chord distance. A maximal separated net has size at most $128\delta^{-3}$ because its open balls of radius $\delta/2$ are disjoint and each has normalized Haar measure at least $(\delta/2)^3/16$. This last inequality follows immediately from the radial $SU(2)$ law $(2/\pi)\sin^2\theta\,d\theta$ on $0\le\theta\le\delta/2$. Conjugations at distance $\delta$ move each link by at most $2\delta$ by telescoping. Thus the entire saturated box lies in the union of that many boxes of radius $r(1+1/V)$. For small chord radius $u$ the $SO(3)$ radial Haar element is a constant times $u^2\sqrt{1-u^2/4}\,du$, by $u=2\sin(\theta/2)$ about either sign. Its last factor is decreasing, so $v(r(1+1/V))/v(r)\le(1+1/V)^3$. Raising to the power $d$ costs at most $e^{3d/V}\le e^{10}$; this use of mesh $r/(4V)$ controls the full dimension. Sum over at most $V$ spacetime translates for the hot upper bound. If $w_h/w_c<e^{-bV}$ as in the odds table, then
$$
 \frac{I(H)}{I(C)}
 \le V\,2^{13}(V/r)^3\exp(10+3\cdot2^{18}Vr-bV)
 <\exp(251-bV).
$$
Indeed $V<2^{23}$, $r=2^{-76}$, and $3\cdot2^{18}Vr<1$. The conditional probability of the hot-only portion $H\setminus C$ in the actual physical law on $C\cup H$ has the same upper bound. No estimate of an orbit stabilizer or of the overlap of these two unions enters. The unrestricted exterior outside $C\cup H$ is still open.

**Receipt identity.** The energy interval and the closed-set price for each row must refer to the same untranslated *normalized-link field construction*, with the matching SHA-256 of its stored underlying link array, seed, period, initialization and number of sweeps. For both fields one must also match the spatial-gap receipt to that SHA-256 before asserting the physical conclusion for the measured pair. The elementary heat inequalities and Clifford scalar bounds have no field-digest input. The degree-four comparison above uses the energy receipts alone for its moment correction. The two JSON arguments of the replay check energy/price identities and the numerical odds bound conditional on the stated spatial floor. Passing the native CRC-checked moment archive with `--gap-archive` also verifies all sixteen untranslated digests and $g-1/2592>1/1024$, where $g$ is the recorded massless spatial gap. All eight comparisons passed the full three-input replay with the native sixteen-field moment archive SHA-256 `51c98fb7ea486e0746779e0616e77301bd660e21441a385f8899e975a6708fa5`. Numerical Ward conclusions based on a separate mass-curve archive additionally require its untranslated field identity on the relevant measurement orbits.

**Unrestricted temporal links on the hot component.** Choose $q$ temporal links omitted by the chosen spanning tree. On the hot component drop their $q$ adjoint chord conditions completely. Leave every other condition and the cold component as above, translating the marked set with the hot box. Denote the enlarged hot event by $H_q$. This change integrates independent, physically variable $SO(3)$ links, including their full Wilson and Pfaffian weights.

In a fixed tree gauge first restore the anchor values of the $q$ chosen temporal links. The restricted coordinates are within $2r$ after the conjugation net, so the comparison with the hot reference costs the same $2^{18}V(2r)$ as before. Changing the restored temporal links arbitrarily preserves a real-part floor above $1/2048$: the reference spatial certificate holds for every temporal configuration, and the small spatial perturbation costs less than $8(2r)$. Each single-bond Wilson log-weight change costs at most $12\beta$ since six half traces can each change by at most two. This holds on every matched fundamental center lift. A changed adjoint temporal rotation has difference of rank at most two; on the two forward and two backward spin blocks the full matrix change has rank at most eight and norm at most two. Its determinant ratio is $\det(I+D^{-1}\Delta D)$, which has at most eight factors different from one, each of absolute value at most $1+4096$. Original Pfaffian positivity converts this to the upper ratio $(1+4096)^4$. Repeating for all selected bonds gives the physical density upper factor $\exp(q[12\beta+4\log4097])$.

There are $d-q$ restricted coordinates in each enlarged hot box. Against the cold comparator its Haar cost is at most $v(r)^{-q}e^{10}$. The same radial lower bound gives $v(r)\ge r^3/16$ and hence $\log(1/v(r))\le232\log2$. The fixed net and translation counts still apply. Since $\beta<16$ for these periods,
$$
 \frac{I(H_q)}{I(C)}
 <\exp(251+390q-bV).
$$
In particular $q\le bV/780$ gives a bound $\exp(251-bV/2)$. At period 36 after eight sweeps this permits 2600 unrestricted temporal adjoint bonds on the hot component. One can select that many non-tree temporal links by taking a spatial spanning tree on each time slice and $N-1$ temporal links connecting the slices. The possible hot contribution still has that upper probability under the exact positive physical restriction to $C\cup H_q$.
