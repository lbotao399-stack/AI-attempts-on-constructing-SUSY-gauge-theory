# Regular windows of the actual moving substitution

Use the [same finite law](README.md) and the boxes and exponent
$\alpha\in(0,1]$ of [Concentration §2](concentration.md).
Use the native terminal ratio $L$ and smoothing order $J$.
For the estimates below take
$$
 \chi=\alpha/64,\qquad \gamma=\chi/32,\qquad
 \delta_0=y^{-\chi},\qquad \delta=y^{-\chi/2},\qquad
 t=N-\lfloor\gamma\log y/\log L\rfloor,\qquad R=L^{N-t}.
$$
Thus $y^\gamma/L<R\le y^\gamma$ and $R/T\to0$. The level
$t$ here is an auxiliary stage between the fixed terminal
stop $s$ and $N$. Keep the original delayed physical start
below $s$.

## 1. Potential queries and the original link law

Use [Bands §§1,4](../overlap_schedule_bands_dec26.md),
[Repair §§2–3](../overlap_occupied_repair_dec24.md),
[Integrand §1](../overlap_occupied_integrand_dec24.md) and
the [moving-column proof](../../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/U13/U13-actual-moving-observer-regular-supported-kinetic-gap-and-raw-history-rarity-dec30.md).
For each root at $t$ take a deterministic hull in microscopic
units containing all queries of its product through $N$.
A step covers a bounded number of cells at fixed $J,L$, even
after adding the complete repair windows, all predictor inputs,
all allowed order and forest choices, the straight comparison
paths and their lifted plaquette exchanges. The widths in
microscopic units add in a geometric series. A cube of radius
$C_{J,L}R$ therefore suffices. Include all input sites of
the root and a four-bond enlargement of the disjoint children
of that root. Take the hull large enough for the paths sorted
in [Angle §2](angle.md). There is no use of a canceled coefficient
to shrink this list of queries.

For a root require every microscopic face chord in the hull
to be at most $\delta_0$. At all steps down to $t$ require
the actual discrepancy $r(U_e Q_e^{-1})$ of each positive
coarse link in its queries to be at most $\delta_0$.
Here $Q_e$ is the selected predictor for that bond. Call a
root failing either test irregular. Whole tags are shared
as in [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§7.1, pp. 36–38, and (118.11), p. 951.

We check the amplification through the moving number of levels.
If the input face chords on the required patch are at most $b$,
each comparison of the rooted axial paths of §7.1 costs at most
$C_J L^2 b$ by exchanging adjacent steps in that patch.
For the frame minimizer take these frames as trial. Its mean
squared chord is at most $C_J L^4 b^2$. Each specific ordered
comparison, in particular one with the root, has weight at least
$1/(24 p_0^2)$, with $p_0\le C_J L^4$ the number of patch sites.
Thus the selected frames differ from the axial frames by at most
$C_J L^6 b$. The axial alternatives satisfy the same bound.
Every sample for a bond is consequently within $C_J L^6 b$
of the straight fine connector between the two roots. Testing
the bond minimum by the connector and using the triangle
inequality in the weighted two-norm gives the same bound with
factor two for the predictor. The sampled alternative satisfies
the bound directly. The next coarse plaquette is compared with
the four straight sides by telescoping, then with identity
by the $L^2$ elementary faces. For input bound $b$ and
discrepancies at most $\delta_0$ this gives
$$
                      b_{\rm next}\le C_J L^6 b+4\delta_0 .
$$
The constants here concern only the §7.1 patch of side
$(2J+6)L$ rounded up to odd. They precede $L$.
Require $C_J L^6+4\le L^8$ when choosing each allowed ratio,
increasing $C_J$ to cover the connector estimate as well.
Starting at $\delta_0$ the bounds on the face chords and
connector differences over the full depth are at most
$$
                  L^{8(N-t)}\delta_0
                  \le y^{8\gamma-\chi}=y^{-3\chi/4}\le\delta .
$$
Apply the induction on the successive needed patches from
finest to coarsest. At fixed $J,L$ these bounds eventually fit
all repair thresholds, and $C_L(\delta+\delta_0)$ in Repair (3)
is below the identity radius of the clip. Thus the actual
compatible argument equals the raw field at the required
links of a regular root, including the version of Integrand §1.
The argument imposes no equality of these fields outside
the tested windows.

## 2. Too many failures in one microscopic box

Use the partition of [Concentration §2](concentration.md).
For each box $I$ take a deterministic enlargement by a fixed
multiple of $T$ containing all the above hulls of roots with
a child or an input site in $I$. This works eventually since
$C_{J,L}R/T\to0$. The number of microscopic faces is bounded
by $C T^4$ there. The number of potential discrepancy tests,
counted once per physical positive bond and level, is at most
$C_{J,L} T^4(1+\log y)$. The test roster is determined before
looking at the field.

For $k=\lceil A y^{2\chi}\rceil$ with $A$ a sufficiently large
fixed constant on the plateau, the chance of at least $k$
microscopic faces with $r_p>\delta_0$ in this roster is at most
$$
                 P_N\exp(-99 z k\delta_0^2/200) .                   \tag{1}
$$
Indeed $\delta_0>64\tau$ eventually, so apply [Tilt (1)](tilt.md)
with **all** faces of the enlargement. There is no count of the
possible failed subsets in (1).

For a single discrepancy, condition on the previous finer data
and the shared predictor outcomes at that step. The bond law
is Haar translated by the predictor, with density proportional
to $\exp(-\kappa_{\rm noise}\beta r^2/2)$, where
$\kappa_{\rm noise}>0$ is the prescribed block stiffness.
A Haar ball of chord $\beta^{-1/2}$ about identity has mass at
least $c\beta^{-3/2}$ by the radial density
$2\sin^2\varphi/\pi$ on $[0,\pi]$ and $r=2\sin(\varphi/2)$.
By [Weights §1](../overlap_deletion_product_dec28.md) and
[Interval §1](../overlap_window_interval_dec28.md) the coupling
on these $N-t$ steps lies between $c_{J,L}y$ and $C_{J,L}y$.
The conditional failure probability is bounded by
$$
        C_{J,L} y^{3/2}\exp(-c_{J,L}y\delta_0^2).
$$
For any $k$ prescribed distinct tests take the product of
these bounds. Within a step use the conditional product of
positive bonds. Across steps condition successively, starting
with the last draw. The estimates are uniform over the shared
choices. The sea density precedes all these normalized kernels.
The remaining draws have mass one. Thus the probability of
at least $k$ such discrepancies is at most
$$
         \exp(C_{J,L} k\log y-c_{J,L} y k\delta_0^2),                \tag{2}
$$
also after the union over $k$-tuples from the roster.

In (1)–(2), $k\delta_0^2\ge A$, $k\log y=o(y)$ and
$z/y\to9/11$. There are at most $(d/a)^4$ boxes and
$\log(1/a)/y\to3\pi^2/11$. Choose $A$ so both exponents
beat $6\log(1/a)$ for large $N$, absorbing the indicated
polynomial. With probability at least $1-a$ every box
passes both counts.

## 3. The site set that matters to the operator

In every irregular root take all its microscopic disjoint
children and **all** its potential input sites. Let $\mathcal A$
be their union. One failed test can cause irregularity only
at roots within $C_{J,L}R$ of that test in microscopic units.
The roots are $R$-spaced, so their number is at most $C_{J,L}$,
and each contributes at most $C_{J,L}R^4$ sites. On the event
of §2,
$$
              |\mathcal A\cap I|
                   \le C_{J,L}y^{2\chi+4\gamma}
                         \quad\hbox{for every box } I.
$$
Intersect with $M\le a^{1/256}$ of [Concentration (2)](concentration.md).
Call this event $\mathcal G$. All predicates are finite Borel
tests, including the spectral trace at the closed endpoint.
Equations (2),(5) there give
$$
 \boxed{\begin{aligned}
 \mathbb P_m(\mathcal G^c)&\le P_N a^{1/128},\\
 \|\mathbf1_\mathcal A v\|^2
   &\le (a^{1/256}+C_{J,L} y^{-6\chi+4\gamma})\|v\|^2
                           \quad(v=Ev,\ \mathcal G).
 \end{aligned}}                                                     \tag{3}
$$
This controls the actual spatial mass of every coherent low
vector. No site participation bound or restriction of the
vector to regular cells was assumed.
