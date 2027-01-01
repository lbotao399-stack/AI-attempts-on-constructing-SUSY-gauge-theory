# The link volume and cancellation of the gauge exponential

Write $\mu$ for normalized Haar measure on SU(2). We need a
lower bound with **three powers of the radius per link**.
The proof uses covering and left invariance.

## A single link

Use the [top row](Chart.lean) of a fundamental matrix as a point
$(s,v)$ on the unit sphere of $\mathbb R^4$. Take the real part
of the first entry as $s$. The chord squared from $u$ to $w$
equals $\|1-u^{-1}w\|^2$. Let $P$ be the Haar mass of the
[open cap](Cap.lean) $s>1/2$. It contains the identity, so $P>0$.

For $0<\delta\le1$ divide each of the other three coordinates
into [cells](Cells.lean) with index $\lfloor8(v_i+1)/\delta\rfloor$.
There are at most $17/\delta$ indices per coordinate. Inside
one triple of cells the coordinate differences are at most
$\delta/8$. Subtracting the two sphere equations and dividing by
$s+s'>1$ bounds the scalar difference by $6\delta/8$.
Thus the [chord squared](Diameter.lean) is at most $39\delta^2/64$.

Choose one representative for each nonempty cap cell. The
[cover](Cover.lean) by translated balls and the product formula
give [`box_lower`](BallMass.lean)

$$
 \mu^{4V}\{\forall e,\ \|1-U_e\|\le\delta\}
 \ \ge \big[P(\delta/17)^3\big]^{4V}.
$$

## The gauge and sea weights

Fix [positive constants](Core.lean) $c,\rho$ with
$25214976\rho\le1$ and collar at least $c$ when
$\|1-P_{\rm face}\|\le4\rho$. Existence follows from
[continuity at the identity](Collar.lean). Take $\delta=\rho/n$.
The [plaquette chord](FourChords.lean) is at most $4\delta$.
For $0\le\beta\le n^2$ the exponent loss per face is at most
$8\beta\delta^2\le1$. There are [exactly six faces](PlaquetteCount.lean)
per site in the gauge action. Its [density](GaugeBounds.lean)
is at least $(e^\beta e^{-1} c)^{6V}$ on this box and at most
$e^{6\beta V}$ everywhere.

On even boxes the original vacuum has a common orientation on the
support, including the possibility of zero. Thus the massless
partition norm equals the integral of the nonnegative vacuum norm
against the gauge weight. We can [restrict below](Integration.lean)
to the box and use the [Pfaffian floor](links.md). At mass one,
[`unit_sea`](UnitSea.lean) identifies the partition norm with the
gauge mass. Cancelling $e^{6\beta V}$ gives the
[relative estimate](Cancellation.lean)

$$
 |Z(0)|\ge (K n^{-18})^V |Z(1)|,\qquad
 K=\big[P(\rho/17)^3\big]^4(e^{-1}c/64)^6 .
$$

Twelve powers come from the link box and six from the Pfaffian.
[`volume_cost`](VolumeCost.lean) uses $C=1/K$.

## At fixed physical period

Write $s=1/a$. The [running assumption](Running.lean)
$\beta/\log s\to 3/\pi^2$ implies $\beta\le n^2$ eventually
because $n=L s$ with $L>0$ fixed. Once $s\ge 2^6 C L^{18}$,
[`expense_bound`](TrajectoryCost.lean) gives

$$
 2^p |Z(1)|/|Z(0)|\le (s^{19})^V .
$$

The factor $2^p$ pays for ordinary moments after removal of $j!$.
A single slot word costs at most the gauge mass before division,
by the mass-one minor bound. The two [envelopes](Envelopes.lean)
therefore give [the extensive estimates](Extensive.lean) whenever
$V\le m j$, where $j$ is the length or order. No cancellation
between different link fields is needed in the numerator.
