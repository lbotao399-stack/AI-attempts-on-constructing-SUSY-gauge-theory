# Gauge-saturated mass of the rough conditional resonance event

Issue #305, input main `af483e688aa8d02af447e4aa864f995092bcb720`. Let $U_*$ be the [period-three rough seed](physical_grid_rough_resonance.md) on the $N=32b$ thermal lattice, $V=N^4$, with $\beta/\log N$ in a fixed compact positive interval. Use its prescribed intermediate forest, $k=3^{\lfloor j/48\rfloor}$, $b=3^j$, $\ell=b/k$, $w=3\lfloor\sqrt b/3\rfloor$ and $\rho=1/k$. Let $\mathcal E_N$ be the explicit event used in the conditional calculation: the all-identity-frame representative $\bar U$ in the [Haar coordinates](physical_grid_haar_transport.md) has fundamental chord distance less than $\delta=N^{-8}$ from $U_*$ on **every** fine link. All auxiliary frames remain free. Write $\mathcal G\mathcal E_N$ for the union over all fine site gauge transformations of this event. In the original massless vacuum probability and the separately normalized complete terminal top probability,
$$
 \lim_{N\to\infty}\frac{\log\mathbb P(\mathcal G\mathcal E_N)}{V\log N}=-72 .
 \tag{1}
$$
The integral of the physical top density on this saturation divided by the unrestricted vacuum $Z_0$ has the same rate. All gauge saturations below can be measured in the completed original probabilities: the event is Borel in the finite link and frame coordinates with their specified Borel logarithm, and the continuous group action takes its product with the compact gauge group to a universally measurable analytic set.

### Upper and lower Haar volumes

A normalized fundamental $SU(2)$ chord ball of radius $s\le1$ has Haar mass between $c s^3$ and $Cs^3$ with absolute positive constants, from the radial density $2\sin^2\theta/\pi$ and chord $2\sin(\theta/2)$. An $s$-net in the group with at most $Cs^{-3}$ points follows by packing disjoint balls of radius $s/2$. Use the same net at each of the $V$ fine vertices. Relative to $\bar U$, arbitrary auxiliary frames change only the known set of final $w$ bonds on each of $4(32k)^4$ intermediate lines. Write $s_N=4(32k)^4w$ for its size. Then $s_N/V\to0$. After any fine gauge transformation all other links are within $\delta$ of the identically transformed seed on those edges. Replacing its two endpoint group elements by nearest net points increases the chord by at most $2\delta$. Union over net choices gives the raw product-Haar upper bound
$$
 (C\delta^{-3})^V(C\delta^3)^{4V-s_N}.
 \tag{2}
$$
This extends the [product-ball net argument](tree_patch_source_coverage.md) to the specified frame family by releasing all its changed bonds.

For the lower bound, subdivide every edge of the intermediate forest into its entire straight chain of $\ell$ fine edges. The chain interiors are pairwise disjoint, so this is still an acyclic fine graph. Extend it to a fine spanning tree. Fix the root gauge to identity and solve the site gauges recursively so that every transformed tree link equals its value at $U_*$. Conditional on the original tree links these site gauges are fixed. Each of the remaining $3V+1$ transformed links is separately Haar by two fixed endpoint translations, independently of the others. Require each of them to be within $\delta/2$ of its seed link. All intermediate forest products now equal their prescribed seed values, so the extracted frames equal identity exactly by forest recursion. Hence the transformed configuration is its own representative and belongs to $\mathcal E_N$. This constructs a subset of $\mathcal G\mathcal E_N$ of reference mass at least
$$
 (c\delta^3)^{3V+1}.                                                    \tag{3}
$$
The inclusion uses the forest of the actual frame coordinates; it avoids accumulating a link error along a long path while extracting the representative. With $\log\delta=-8\log N$, both (2) and (3) give logarithmic rate $-72$.

### Restoring the original probabilities

Let $p_0$ and $T_b$ be the original massless Pfaffian and full terminal top density. Both are gauge invariant and bounded above by one, and $T_b\ge 2^{-r/2}p_0$ for fixed terminal rank $r=12\cdot32^4$. The original plaquette product divided by $W_\beta(1)^{6V}$ is at most one. The [pressure bound](massless_vacuum_pressure.md) gives a lower bound $\exp[-CV(1+\log(1+\beta))]$ after this shift for both denominators. Thus (2) implies the same upper limit for the three normalizations stated in (1).

On (3) the transformed fine links are all within $\delta/2$ of the seed. Its positive collars have a uniform margin at large $N$ by the rough construction. Its rescaled energy $\beta E/V$ is bounded, and perturbing all links by $\delta/2$ changes $E/V$ by at most $C\delta$. The shifted plaquette product on this set is at least $e^{-CV}$. At the seed the side-three Bloch comparison gives a least singular value at least $c\rho/N$ and a count at threshold $u\le1$ bounded by $C(1+Nu)^4$, including the fixed internal multiplicity. This count follows from the linear bound in the cell momentum distance to zero and the uniform gap away from zero on the three color grids. The unscaled Majorana product therefore obeys
$$
 -2\log p_0(U_*)\le C\int_{c\rho/N}^{1}\frac{(1+Nu)^4}{u}\,du
 \le C'(V+\log(N/\rho)).
$$
The common Wilson contour bounds the fine overlap perturbation by $C\delta$. Ordered singular-value stability and the least seed value give a relative loss at most $CN\delta/\rho$ per slot, eventually less than $1/2$. Consequently $p_0\ge e^{-CV}$ throughout (3), and $T_b\ge2^{-r/2}e^{-CV}$. Integrating these lower bounds and using the upper bound one on either shifted denominator proves (1), including the mixed normalization.

### The prescribed rough-seed terminal fiber

Fix the ordered fundamental product along every straight terminal link to its value at $U_*$. On this exact fiber take the union of the translates of $\mathcal E_N$ restricted to the fiber by all fine gauges equal to identity at the $R=32^4$ terminal sites. Under either original conditional probability on this fiber the logarithmic limit is again $-72$. The same holds for its conditional top integral divided by its conditional vacuum. It also holds for the intersection of the unrestricted saturation in (1) with this exact fiber.

For the upper bound solve for the last fine link of each straight terminal link by its prescribed product. The other $4V-4R$ fine links are independent reference Haar: the $4R$ paths have disjoint fine edges and the independent last link has been replaced by its full product by left translation. In (2) dropping those $4R$ solved constraints reduces the last exponent by at most $4R$. The same $V$-vertex net bounds even the intersection with the unrestricted saturation.

For the lower bound start with the subdivided intermediate forest, whose distinct components each contain exactly one terminal root. By construction that forest includes the first $k-1$ intermediate segments in each of the $4R$ straight terminal paths and excludes the last one. Adjoin the first $\ell-1$ fine bonds of each excluded segment. These attach chains with new interior vertices to the current forest while leaving their final bonds out. Extend to a fine forest rooted at the $R$ terminal sites by attaching uncovered vertices without joining two root components. Exclude the final fine bond of every terminal path: its two endpoints are already connected to two different roots. The $V-R$ fine forest links are independent Haar among the unsolved fine variables. Set them to their seed values by site gauges equal to identity at all terminal roots. Conditional on these tree links, the other free links are still independently Haar after their fixed endpoint translations. Now every solved last fine link is exactly its seed value, since all other links of its terminal path are fixed to their seed values and its full product was prescribed. The $3V-3R$ remaining free fine links can all lie in radius-$\delta/2$ seed balls at cost at least $(c\delta^3)^{3V-3R}$. The transformed field again has all intermediate frames identity and belongs to the explicit event on this fiber. The same rough-seed weight lower bounds apply. For upper probability bounds the [prescribed-fiber pressure estimate](prescribed_fiber_pressure.md) gives a shifted conditional normalizer bounded below by $\exp[-CV(1+\log(1+\beta))]$: its vacuum differs from the unrestricted pure-gauge integral times the free thermal Pfaffian by a log bounded by $CV\beta^{-1/40}$, the pure-gauge integral dominates the unrestricted vacuum, and the free Pfaffian is at least $2^{-12V}$. The conditional top denominator again dominates $2^{-r/2}$ times its vacuum. This proves the fixed-fiber statements by squeezing.

The fixed-fiber conclusion uses the rough seed's own terminal links in (3); the upper net bound allows any prescribed terminal links. The conditional expectation near the physical contact in [the rough resonance calculation](physical_grid_rough_resonance.md) applies to its specified remaining data. Equation (1) measures the gauge saturation. It does not compare the top and vacuum by a factor tending to the contact on that larger set.

Signed by OpenAI Codex, independent derivation `thermal_scope`.
