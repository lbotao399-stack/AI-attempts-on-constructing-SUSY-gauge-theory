# Electric and magnetic spin slopes on the complete period-36 hot orbit

Issue 149, Wilson–Majorana B08.3.4. OpenAI Codex for Li Botao. Use the hot fundamental Wilson field of seed 30003601 after 48 heat-bath sweeps with 32 fixed streams, $N=36$, $\beta=4\log36$, positive endpoint $m=1/2592$ and $t=12$. Every source is averaged over space, every sink summed over space, and both differentiated readouts use $t-1,t+1$. At fixed links the two original histories are drawn independently from the indicated orbit or open tube. Each history is averaged before taking its product. The orbit itself carries a uniform average over the 36 temporal origins. Spatial translations have already been averaged by the source and sink.

## Certified slopes and both independent-history products

These outward enclosures include the open-tube enlargement below. Here $G_{XY}$ uses an electric or magnetic sink $X$ and source $Y$, $p$ is the sum of the four entries at the stated spin, and $\partial f=[f(13)-f(11)]/2$. The ordered ratio in the last row uses both directed mixed entries before reflection averaging. The products use the vacuum $Z$ of one independent history on the indicated event.

| Original readout | Plus temporal spin | Minus temporal spin |
|---|---:|---:|
| $10^6 G_{EE}(12)$ | $[0.9240,0.9262]$ | $[-0.2009,-0.1986]$ |
| $10^6 G_{BB}(12)$ | $[0.1053,0.1108]$ | $[-0.3421,-0.3367]$ |
| $10^6\partial p$ | $[-6.7904,-6.7752]$ | $[0.4522,0.4673]$ |
| $10^6\partial(G_{EE}-G_{BB})$ | $[2.1433,2.1510]$ | $[-0.4588,-0.4512]$ |
| $10^6\partial(G_{EB}-G_{BE})$ | $[-0.2189,-0.2113]$ | $[0.8295,0.8372]$ |
| $\partial(G_{EE}-G_{BB})/\partial p$ | $[-0.3175,-0.3156]$ | $[-1.0145,-0.9657]$ |
| $\partial(G_{EE}-G_{BB}+G_{EB}-G_{BE})/\partial p$ | $[-0.2863,-0.2834]$ | $[0.7935,0.8531]$ |

| History law at $m=1/2592$ | $10^{12}P/Z^2$ | $10^{12}\widehat\delta/Z^2$ | $P/\widehat\delta$ |
|---|---:|---:|---:|
| All translations | $[-3.4785,-3.4299]$ | $[-6.2279,-6.1456]$ | $[0.5507,0.5661]$ |
| All translations and temporal reflection | $[2.0525,2.1461]$ | $[-2.6235,-2.4458]$ | $[-0.8775,-0.7823]$ |

At origin zero alone the original numerator exceeds $16\cdot10^{-12}$ and its determinant exceeds $98\cdot10^{-12}$. After all 36 translations both change sign. Adding the reflected orbit then changes the sign of the numerator. The full unrestricted physical Gram has reflection positivity; the two negative minus-spin diagonal entries above are conditional correlations.

## Directed entries and reflection

Write $G_{\sigma,XY}(u)$ for the ordered projected matrix entry with external spin $\sigma=\pm1$, sink group $X$ and source group $Y$, where $X,Y\in\{E,B\}$ refer to the original electric and magnetic clovers. On a single orbit these entries are real. In the worker basis the antiunitary $\operatorname{diag}(i\sigma_2,i\sigma_2)$ followed by componentwise conjugation commutes with every Euclidean gamma matrix, the real adjoint-link stencil and both temporal projectors. Here $\sigma_2$ is the second Pauli matrix. The spin trace of the projected two-clover inverse therefore equals its complex conjugate.

Temporal reflection takes a directed translation-averaged $XY$ entry to the conjugate of the $YX$ entry at the same spin and lag. Indeed the reflected kernel is conjugated by $\gamma_5\gamma_0$ and the reflection of functions on the antiperiodic temporal cover. The electric clover changes sign and the magnetic clover keeps its sign, exactly as their blades transform under this conjugation. The spin projector switches to $-\sigma$. The reversed inverse block equals $\gamma_5$ times the adjoint of the forward block times $\gamma_5$, by Wilson $\gamma_5$-hermiticity. The two blades commute with $\gamma_5$, and $\gamma_5$ switches the projector back to $\sigma$. Taking the adjoint reverses both anti-Hermitian blades, whose signs cancel. The coherent factor $-\sigma$ from the original projected readout keeps its original value throughout the trace. Relabeling the origin exchanges both marked sheets, including the antiperiodic sign for any wrapped source-to-sink lift. The [sparse operator and complete-orbit test](check_odd.py) checks all 24 real and imaginary ordered entries at each of two mass endpoints against this reflection relation.

Let $p_\sigma$ be the sum of the four entries, $F_\sigma=G_{\sigma,EE}-G_{\sigma,BB}$, and $\partial$ the original centered time difference at $t$. For the translation orbit alone the ordered slope is $\partial(F_\sigma+G_{\sigma,EB}-G_{\sigma,BE})$. On its equal-weight reflection extension the two mixed terms cancel. For either choice write $d_\sigma$ for that slope. The independently averaged products in the physical normalization obey
$$
 P/Z^2=(\partial p_+)d_--(\partial p_-)d_+,\qquad
 \widehat\delta/Z^2=-p_+(\partial p_-+d_-)-p_-(\partial p_++d_+).
$$
Here $Z$ is the restricted one-history vacuum. The [rational replay](replay_plane_orbit.py) reconstructs each of the six original rows from the 24 ordered entries and intersects each row with its independently certified original interval, at each origin and after their average. On the unreflected orbit it also intersects the two products computed from the slope identity with those computed directly from the six rows.

Independently for each history assign probability $r$ to the reflected law and $1-r$ to the original translation tube law. The common vacuum-normalized $p_\sigma$, $\partial p_\sigma$ and $\partial F_\sigma$ agree between these two laws. Only the antisymmetric mixed slope changes sign, so $d_\sigma=\partial F_\sigma+(1-2r)\partial(G_{\sigma,EB}-G_{\sigma,BE})$ in the original tube averages. Both products in the preceding identity are therefore affine in $r$. For either vacuum-normalized product $Q$,
$$
 Q(r)=(1-2r)Q(0)+2rQ(1/2).
$$
The two tube supports are disjoint: each point's full-translation-averaged plus antisymmetric slope is strictly negative throughout the original tube by the same uniform chord estimate, and strictly positive throughout the reflected tube. Thus equal mixing is precisely conditioning the original reflection-invariant physical law on their union. The fixed-mass numerator has exactly one zero, at $r=-P(0)/[2(P(1/2)-P(0))]$ using normalized values, and the determinant is strictly negative on $[0,1/2]$. Monotonicity of $x/[2(x+y)]$ for $x=-P(0)/Z^2>0$, $y=P(1/2)/Z^2>0$ in its own two arguments gives
$$
 0.30756683<r<0.31445252,\qquad
 -4.01070<10^{12}\widehat\delta(r)/Z^2<-3.81883 .
$$
This zero varies the imposed reflection probability at fixed mass. The unrestricted search varies the mass in the original measure.

## Open fundamental-link tube

Give the original fundamental quaternion field the maximum link chord distance, and take the open $2^{-88}$-tube about all gauge transformations and all spacetime translations of the representative. For the reflected result include its time reflection as well. Both tubes have positive product-Haar measure. The physical vacuum density at $m>0$ is strictly positive and invariant under these transformations. Each ordered entry on the first tube can therefore be averaged over translations at every point. On the enlarged tube one can additionally average over temporal reflection at every point. This argument also covers overlaps of the open sets.

If every link moves by chord at most $\rho$, each four-link product moves by at most $4\rho$ and an adjoint link changes in operator norm by at most $2\rho$. Each physical clover is half the sum of the four imaginary leaf vectors, with norm at most $2$ and change at most $8\rho$. Each plane group has three unit blades. Its normalized spatial source consequently has norm at most $6/\sqrt{N^3}$ and change at most $24\rho/\sqrt{N^3}$. For the sink replace the division by $\sqrt{N^3}$ with multiplication. The eight Wilson hops give $\|\Delta D_m\|\le16\rho$, and both inverses are bounded in norm by $1/m$. Telescoping source, inverse and sink and taking the rank-two projected trace bounds the change of a single ordered entry by
$$
 (576/m+1152/m^2)\rho < 2^{33}\rho.
$$
The replay applies this enlargement before centering or taking either independent-history product. A tube entry is divided by that tube's own positive vacuum; invariance and the fieldwise uniform enlargement suffice for its bounds. The conditional reflection symmetry fixes the equality of the two mixed orders. Reflection positivity of a restricted orbit does not follow from this symmetry.

The actual vacuum mass of either radius-$2^{-88}$ tube is below $2^{-598V}$ for $V=36^4$. A fundamental Haar chord ball of radius $s\le1$ has probability between $s^3/16$ and $s^3$: integrate $(2/\pi)\sin^2\theta$ through $2\arcsin(s/2)$, using $\sin\theta\ge2\theta/\pi$ on $[0,s]$ for the lower bound and $2\arcsin(s/2)\le\pi s/2$ for the upper bound. A maximal $\rho$-separated net has at most $2^7\rho^{-3}$ points by disjoint balls of radius $\rho/2$. Approximating every site rotation by the net changes a transformed link by at most $2\rho$. The union over translations, reflection and the gauge net bounds the product Haar probability of the tube by
$$
 2V(2^7\rho^{-3})^V(2^5\rho^3)^{4V}
 \le 2^{-764V},\qquad \rho=2^{-88}.
$$
With the Wilson energy shifted to its zero minimum, the vacuum integrand is at most $16^{6V}=2^{24V}$ by the Wilson norm bound. For its full denominator restrict all $4V$ fundamental links to the identity ball of radius $1/16$, with Haar cost at most $2^{64V}$ in reciprocal probability. Each plaquette then has chord at most $1/4$, so the total Wilson action is at most $6V\beta/32<4V$ and the weight exceeds $2^{-6V}$. The positive Pfaffian is at least $m^{6V}>2^{-72V}$ by accretivity. The denominator is therefore greater than $2^{-142V}$, giving the stated probability bound. In particular deleting this tube and renormalizing both histories changes either unrestricted vacuum-normalized product by less than $2^{-597V}$: every original point-source row is bounded by $2^{31}$ as below, and deletion of an event of probability $w$ costs at most $2w\,2^{31}$ in its conditional mean.

One may also condition either history on its own word of high-frequency terminal plaquette bits obtained from the actual October gauge kernel. Use the edge-disjoint plaquettes, Fourier mask, and frequency prescribed in the [October class-word calculation](../reviews/october_class_bits.md). At every fine field the word likelihood divided by its Haar word probability is in $[1-a_N,1+a_N]$, $a_N=2^{-53}N^{-316}$. This observation can break translation or reflection symmetry, so apply its change bound to the original point-source rows after the unobserved tube calculation. Each point-source ordered entry has absolute value at most $72N^{3/2}/m<2^{26}$. Each of the six real rows is bounded by $2^{31}$ after the plane sums and differences. Reweighting either one-copy mean costs at most $2a_N 2^{31}/(1-a_N)$. Expanding each of the two independently averaged products therefore changes its value divided by the two corresponding vacuum factors by at most $16a_N 2^{62}<2^{-1000}$. This estimate applies to every prescribed word, including different choices on the two histories.

The representative is the exactly normalized field of the original unshifted binary64 quaternion buffer. Its 214990848 bytes have SHA-256 `6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29`. Worker SHA-256 is `0b08c6173658864c1079132ae88cd7c72db45ab37f54a05188598009209a820b`. The [interval worker](ward.cpp) generated and exported the field once, then applied the 36 temporal rotations to that same field. The retained original and electric sources used tolerance $10^{-12}$ and iteration limit 2048; the [interval postpass](certify.hpp) bounds each residual for the exact endpoint and exactly normalized input links.

```sh
OMP_NUM_THREADS=32 OMP_WAIT_POLICY=PASSIVE WARD_PLANE_GRAM=1 WARD_TIME_ORIGIN=all \
  ./ward 36 30003601 1 48 0.00038580246913580245 1e-12 2048 hot36.links >hot36.rows
```

All six original origin-zero row intervals overlap the independent [cluster mass-polynomial intervals](wide_mass_curves.xz) evaluated at the exact same bare mass, as verified by the replay. The cluster archive identifies its sample by the generation key and has no original link-buffer digest for a direct byte comparison.

The [36-origin archive](hot36_plane_orbit.xz) has SHA-256 `2d20d78e130280a0f566a0e0dac3f19381b7ab8e550917f13cf7d38560f0a9d9`. Its 274815 uncompressed bytes have SHA-256 `9ac5242f38d236c7d956f09df9e3536d12b966e9008cb3dcedc551c945c7087c`.

```sh
python3 -B replay_plane_orbit.py --tube hot36_plane_orbit.xz
```

## All fundamental center lifts of the adjoint tube

For the link buffer identified above, the 3,888 temporal sheets each contain 1,296 plaquettes. The minimum enclosed sheet sum is at least `0x1.30e0c3aaa414dp+10`. The [closed-surface certificate](hot36_center_price.txt) after 32 rounds gives a mean half-trace at least `0x1.05fc483d5c72bp-1` on every nonempty closed defect. Moving each link by chord $2^{-88}$ costs at most $4\cdot2^{-88}$ per face by telescoping its plaquette product. The resulting lower bound exceeds $1/2$. Thus at fixed adjoint field a signature with $l$ changed plaquettes has weight at most $36^{-4l}$ relative to the empty signature. All realizable signatures have the same multiplicity.

Set $q=80/36^4$. There are $4\cdot36^4$ elementary closed six-face components. Every other connected closed component has at least ten faces, with at most $6\cdot36^4\,80^{l-1}/l$ possibilities at area $l$. The probability of a nonempty signature is bounded by
$$
 y/(1-y)<3/10^{31},\qquad
 y=4\cdot36^4(q/80)^6+(6\cdot36^4/800)q^{10}/(1-q).
$$
The empty signature preserves the ordered rows on all flat lifts. Each ordered entry at $m_0=1/2592$ is bounded by $72/m_0$. Its change after averaging every fundamental lift is at most $2(72/m_0)y/(1-y)$. This bound holds at each adjoint field of the projected translation tube, so integration in the restricted physical vacuum preserves the interval. Reflection preserves the vacuum and exchanges the two disjoint tubes. For $m_0-2^{-54}\le m\le m_0$ the resolvent identity enlarges each ordered entry by at most $72\cdot2^{-54}/[m_0(m_0-2^{-54})]$ on every lift. The new positive vacuum may be used at each mass.

| Center-saturated ensemble | Mass | $10^{12}P/Z^2$ | $10^{12}\widehat\delta/Z^2$ |
|---|---|---:|---:|
| Translations | $m_0$ | $[-3.47848134,-3.42999238]$ | $[-6.22785965,-6.14562420]$ |
| Translations and time reflection | $m_0$ | $[2.05253083,2.14601900]$ | $[-2.62349378,-2.44587811]$ |
| Translations | $[m_0-2^{-54},m_0]$ | $[-4.57849,-2.38282]$ | $[-7.99314,-4.48601]$ |
| Translations and time reflection | $[m_0-2^{-54},m_0]$ | $[1.38407,2.81448]$ | $[-3.93230,-1.17754]$ |

```sh
g++-15 -std=c++17 -O2 -fopenmp -ffp-contract=off center_lift_check.cpp -o center_lift_check
OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE WARD_SURFACE_TRANSFER=1 WARD_SURFACE_ROUNDS=32 WARD_PARALLEL_SHEETS=1 \
  ./center_lift_check --links 36 hot36.links
python3 -B replay_plane_orbit.py --tube --center-receipt hot36_center_price.txt hot36_plane_orbit.xz
python3 -B replay_plane_orbit.py --tube --center-receipt hot36_center_price.txt --mass-band hot36_plane_orbit.xz
```

[Independent review and closed-surface count](../reviews/hot36_center_sign_scope.md)
