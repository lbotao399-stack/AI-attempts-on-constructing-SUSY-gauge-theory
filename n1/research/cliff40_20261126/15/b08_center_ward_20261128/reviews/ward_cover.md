# Fraction of the unrestricted Ward sign parts in the measured adjoint neighborhoods

Independent reviewer OpenAI Codex, 29 November 2026. Wilson–Majorana B08.3, issue 149. Let $V=N^4$, $3\mid N$, $N\ge36$, $\beta=4\log N$ and $m=\pm1/2592$. Take $K$ equal to the real symmetrized **raw two-history** Ward numerator or denominator with the original spatially fixed point probe. It includes one signed two-gluino Berezin polynomial from each history. Write $w=e^{-\beta(E(U)+E(U'))}$ for the product of the original unnormalized Wilson weights. For either $K_+=\max(K,0)$ or $K_-=\max(-K,0)$, the normalized sign part of a measurable set $A$ is
$$
 \frac{\int_A K_\pm w\,dU\,dU'}{\int K_\pm w\,dU\,dU'} .
$$
Both Haar factors are probability Haar. The original endpoint [Cartan sign witnesses](endpoint_parts.md) give $\int |K|w>0$ separately for each numerator, denominator and endpoint. The [true point-probe center-star comparison](../absolute_weight.md) implies
$$
 \int K_\pm w\ge
 \frac{2e^{32\beta}}{(1+e^{32\beta})^2}\int |K|w
 \ge \frac{1}{1+e^{32\beta}}\int |K|w .                  \tag{1}
$$
The sign-part fraction is therefore at most $1+e^{32\beta}$ times the probability of $A$ under normalized $|K|w$. Division of both original integrals by the physical thermal partition squared cancels in this fraction. No inverse Pfaffian occurs, including at configurations with zero vacuum Pfaffian.

**Tree coordinates and one restricted link.** Consider the [rooted-tree adjoint boxes](physical_orbit_odds.md) with independent quaternion chord radius $r$ on $d=3V+1$ non-tree links, modulo the minimum distance between the two fundamental signs of a lift. Allow up to $q$ named non-tree links to range freely, include all fundamental center lifts, saturate by all vertex gauges and spacetime translations. The following estimates hold with arbitrary centers. We bound even the event that *either* history enters any box in the specified family.

For a single translation of a box, condition on its own translated tree links in that history. Gauge-fixing them to the identity multiplies each remaining fundamental link on the left and right by fixed group elements. The reference Haar variables off the tree remain independent, and the physically gauge-invariant $K,w$ retain their original formulas on the transformed links. Their induced probability under $|K|w$ need not be a product. A translated tree may be different for each term of the union. No translation invariance is required of the fixed-point kernel. Restoring full vertex gauge invariance after tree fixing leaves a single simultaneous root conjugation on the restricted coordinates.

For this conjugation take a maximal $r/2$-separated set in $SU(2)$ in fundamental quaternion chord distance. Its cardinality is at most $1024r^{-3}$ for $0<r\le1$: disjoint balls of radius $r/4$ have Haar measure at least $(r/4)^3/16$ by the radial law, and maximality gives a net. Changing the conjugating unit quaternion by $r/2$ moves each conjugated link by at most $r$. Therefore the full saturated box is contained in the union of these many fixed boxes of radius $2r$. Each restricts all but the specified $q$ links to fixed centers up to individual fundamental signs.

At separation $t=N/3$ all clover leaves of the point probe occupy bonds starting on the three time slices $-1,0,1$. The sink clovers, including the centered difference, occupy bonds starting on slices $t-2,\ldots,t+2$. These eight slices contain at most $32N^3$ positive bonds. A remaining unmarked link enters $K$ only through complementary Pfaffians. After conditioning on every other link in both histories, the dependence is a scalar linear combination of complementary minors on this one link. Skew selection of the two same adjoint rotation blocks gives the five Fourier powers $-4,-2,0,2,4$ on any fundamental geodesic. All other coefficients, including those coming from the other history or the spatial sink sum, are fixed. The original readout is real on real link fields; in particular $|K|$ on this link is the absolute value of a scalar polynomial of the admitted form. One must take the absolute value *after* forming the complete linear combination. The one-link Wilson factor contributes a staple of strength at most $6\beta$. [Spin and complementary-minor calculation](angular_variance.md)

Consequently the [planar evaluation inequality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/planar_wilson_link_density.md) bounds the conditional density of the rotated image of any fixed unit adjoint vector by $D=18\beta+24$ relative to sphere probability. That proof estimates the norm of the planar polynomial after reproducing its signed scalar components, so it applies equally to this scalar linear combination. If the conditional polynomial vanishes identically, the exterior has zero marginal under $|K|w$. A chord constraint $2r$ on the link up to its two signs puts the rotated vector in a sphere chord cap of radius $4r$ by telescoping adjoint conjugation. A sphere chord cap of radius $a\le2$ has relative area $a^2/4$. Thus the conditional chance of the link constraint is at most $4Dr^2$ in the range used below.

For a fixed net center let $L=3V+1-q-32N^3$. Bound the probability of all $L$ constraints by $(4Dr^2)^L$ when $4Dr^2\le1$. Indeed in the expectation of the product of their indicators, condition on the complement of the first link. All other indicators are measurable there; its conditional bound removes the first indicator at that cost. Apply the same unconditional expectation argument to the shortened product. This needs no one-link bound for a partially integrated absolute polynomial, and the other history stays in the conditioning throughout. Summing the $V$ translations, $M$ reference centers and both possible histories, then using (1), gives
$$
 \frac{\int_A K_\pm w}{\int K_\pm w}
 \le 2M V\,1024r^{-3}(1+e^{32\beta})
                        (4D r^2)^{3V+1-q-32N^3}.           \tag{2}
$$

**Measured radii.** For $N=36,39,42,48$, $r=2^{-76}$ and a cold/hot pair take $M=2$. All permitted hot choices $q\le bV/780$ in the [physical odds calculation](physical_orbit_odds.md) have $b<2$, hence $q\le V/390$ and $L>2V$. Since $\beta<16$, $4Dr^2<2^{-141}$. The net and other prefactors on the right of (2) are bounded by $2^{1032}$: $V<2^{23}$, $1024r^{-3}=2^{238}$ and $1+e^{32\beta}=1+N^{128}<2^{769}$. As $V>1032$, the full fraction is less than $2^{-281V}$ for every sign and either kernel.

At these same radii a direct full-group calculation strengthens this to
$$
 \boxed{\displaystyle\frac{\int_A K_\pm w}{\int K_\pm w}<2^{-578V}.}
$$
In fact the complete conditioned scalar has trigonometric degree at most six even on marked links. Each term contains one raw source-sink readout per history, and a clover leaf uses the varied fundamental link at most once; the measured separation prevents one link from entering both source and sink clovers. By the [weighted full-group point-evaluation inequality](../absolute_weight.md) the entire conditional fundamental Haar density is at most
$$
 \frac{\pi\,928200\,e^{3/2}}8(6+8\beta)^{3/2}<2^{32}.
$$
The two signed fundamental chord balls of radius $2r$ have joint Haar mass at most $(2r)^3$ by the radial density $4u^2\sqrt{1-u^2/4}/\pi$ in the adjoint quotient. Every one of the $3V+1-q$ remaining link constraints thus costs less than $2^{-193}$ by the same tower argument. Finally $193(3-1/390)>578+1/2$ and $V/2>1032$.

**Growing covers.** At any admitted period let $r\le1/(8\sqrt D)$ and $q\le V/390$. The $r$-dependent power in (2) is $r^{2L-3}$ with $L>2V$. Substituting the largest allowed radius on the right gives
$$
 \frac{\int_A K_\pm w}{\int K_\pm w}
 \le 2^{20} M V D^{3/2}(1+N^{128})\,16^{-L}.
$$
For any fixed $\eta>0$, even $M\le2^{(8-\eta)V}$ arbitrary predetermined orbit centers give a sign-part fraction at most $2^{-\eta V/2}$ at all sufficiently large $N$. Distinct fixed trees or distinct named unrestricted bonds may be used for each center. Neither positivity of an orbit's conditional vacuum nor its measured Ward sign supplies a lower bound on the unrestricted difference between the two signs.
