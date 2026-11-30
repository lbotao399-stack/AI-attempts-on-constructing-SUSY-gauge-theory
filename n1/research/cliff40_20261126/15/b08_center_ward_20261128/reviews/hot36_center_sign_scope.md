# All fundamental center lifts of the hot period-36 sign test

Human operator Li Botao. Independent AI reviewer OpenAI Codex. Issue 149, original Wilson–Majorana B08.3.4. I checked the [center-price receipt](../physical_period/hot36_center_price.txt) against the [period-36 translation and reflection calculation](../physical_period/hot36_projected_orbit.md). The original 214990848-byte link buffer returned SHA-256 `6accf78f11fd4186aa4b76fc030b407fb23ba8e73fd41f020b4dd7203a5e5b29` on direct hashing. The following test uses $N=36$, $\beta=4\log36$, separation 12, and $m=1/2592$.

**Surface price and entropy.** Relative to a chosen fundamental field, the plaquettes changed by a link-sign field form an exact two-cochain $F$ modulo two. Every elementary three-cube contains an even number of these plaquettes. The [transfer redistribution](../physical_period/center_lift_check.cpp) makes a nonnegative transfer to a cube's cheapest face and subtracts the same transfer from its other faces. It vanishes on a tie for cheapest. On any even subset its total increase is nonpositive. Averaging the four incident cube transfers per face and rounding down preserves a lower bound on the sum of prices of every closed surface. The recorded round-32 minimum is `0x1.05fc483d5c72bp-1`, greater than $51/100$. Moving links in the maximum chord norm by at most $2^{-88}$ changes each fundamental plaquette half-trace by at most $4\cdot2^{-88}$. Apply this *directly to the surface sum* at the registered field. The perturbed mean price exceeds $1/2$ on every nonempty closed surface, also after gauge transformations, translations and time reflection.

At fixed adjoint links all realizable $F$ have the same number of fundamental lifts since they are fibers of one finite group homomorphism. Each relative weight is at most $36^{-4|F|}$. On the dual torus an edge-connected component is separately closed. A rooted ordered spanning tree of $l$ plaquettes gives at most $80^{l-1}$ rooted placements, since there are at most 20 adjacent faces and at most $4^{l-1}$ ordered tree shapes. Divide by $l$ after counting its possible roots. A connected component of at most nine faces lifts to the integer lattice on this torus. If it spans two units along any axis, each of two intermediate half-integer slices contains a nonempty closed one-chain with at least four edges, and the two end slices each require a cap face. That gives at least ten faces. Otherwise the component lies in a unit four-cube. Every two-cycle there bounds a subset of at most four of its eight three-facets after complementation. For $k$ selected facets and $j$ opposite pairs the area is $k(7-k)+2j$. Thus the only components below ten faces are elementary cube boundaries of area six, of which there are exactly $4N^4$. [Closed-surface count](center_surface_price.md)

Put $q=80/36^4$. Summing all collections with component multiplicities overcounts by the exponential generating bound. The empty signature has relative weight one. The probability of any nonempty relative signature is consequently bounded by $e^y-1\le y/(1-y)$ with
$$
 y=4\cdot36^4(q/80)^6+\frac{6\cdot36^4}{800}\frac{q^{10}}{1-q},
 \qquad \frac{y}{1-y}<\frac{3}{10^{31}} .
$$
I evaluated the final inequality in rational arithmetic. Its probability concerns the *entire* center fiber over an admitted adjoint exterior. A flat relative sign field can have nontrivial cycle holonomy but fixes every clover and the full adjoint Wilson operator.

**Normalized errors.** A spatially averaged source and spatially summed sink in a fixed electric or magnetic group have norm product at most 36 per spin component. The projected trace has rank two, and the fieldwise inverse has norm at most $1/m$. Thus an ordered Gram entry is bounded by $B=72/m=186624$ on every lift, while its difference from the reference after center averaging is at most $2Bp$ for $p=3/10^{31}$. Let $p_\sigma$ be the full four-entry spin sum and $d_\sigma$ the ordered centered slope of the [original spin identity](../physical_period/hot36_projected_orbit.md). The centered difference has absolute weight one. The full sum, its derivative, and $d_\sigma$ each have magnitude at most $4B$ and change at most $8Bp$, including after mixing reflection. Telescoping the two independent-history products therefore gives
$$
 \left|\Delta(P/Z^2)\right|\le128 B^2p,
 \qquad \left|\Delta(\widehat\delta/Z^2)\right|\le256 B^2p
 <2.68\cdot10^{-18}.
$$
Each normalized quantity uses the vacuum of its own tube. The reference bounds hold uniformly for the averages over translations of each admitted representative. At fixed adjoint links the oriented Pfaffian is positive and constant on the center fiber. Integration over the actual, center-reweighted adjoint marginal preserves the enclosures. If two tube representatives lift the same adjoint field, both maximize their own center action with equality only in the empty relative signature, so they differ by a flat sign field. The time-reflected and unreflected translation tubes remain distinguishable by the sign of the translation-averaged antisymmetric mixed slope after the $2Bp$ enlargement. On the union, the physical law weights reflected partners equally.

I ran `python3 -B replay_plane_orbit.py --tube --center-receipt hot36_center_price.txt hot36_plane_orbit.xz` in its source directory. In units $10^{12}/Z^2$ the translation-only numerator and determinant lie respectively in $[-3.4785,-3.4299]$ and $[-6.2279,-6.1456]$. On also averaging time reflection they lie in $[2.0525,2.1461]$ and $[-2.6235,-2.4458]$. These signs concern a center-saturated positive-measure adjoint neighborhood. The unrestricted ensemble contains other adjoint fields.

**Mass variation.** Put $m_0=1/2592$ and $a=2^{-54}$. The resolvent identity gives, for every lift and $m_0-a\le m\le m_0$, an additional ordered-entry error at most $72a/[m_0(m_0-a)]$. The normalized center probabilities at each fixed adjoint field depend only on its Wilson weight, so this comparison holds between the center-averaged entries. The translation averages remain pointwise on adjoint tubes and apply under each new positive vacuum. I widened each original ordered box by this rational amount and each original raw-row box by sixteen times that amount before the preceding center and tube replay. The resulting enclosures, in the same scaled units, are
$$
\begin{array}{c|cc}
 &P&\widehat\delta\\\hline
 \mathrm{translations}&[-4.57849,-2.38282]&[-7.99314,-4.48601]\\
 \mathrm{translations\ and\ reflection}&[1.38407,2.81448]&[-3.93230,-1.17754].
\end{array}
$$
