# Common lattice segments and the cost of two opposed paths

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D04, D06 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the compact lift and sampling](wilson_radial_target_dec23.md)
at **e78c8045790e50150b7d77d91fc2831bcf2d1a6e**.
The geometric estimates below do not use a gauge law. All
distances in this note are physical unless specified as
numbers of bonds. Write
$$
 M=\lceil a^{-1/4}\rceil,\qquad \eta=1/M,\qquad
                  B=\lceil\beta^6\rceil .
$$
Thus $aB=o(\eta)$ on logarithmic coupling paths. Round each
point to a nearest fine site coordinatewise with a fixed tie
rule. Each coordinate rounding is nondecreasing and moves
that coordinate at most $a$. All paths lie in the common lift.

## 1. Fixed polygonal observations

Use a finite graph of polygonal paths in the compact box.
Within each supporting affine line choose its first axis
of largest absolute direction component. Parameterize by
the increasing coordinate on that axis. Place ticks at all
multiples of $\eta$ of this coordinate. Round the tick
points. From one tick to the next join the rounded sites
by runs in order $x,y,z,t$, with the signs of the actual
displacements. The full tick path in the lift is monotone
in each coordinate, with either sign allowed separately.
Connect any rounded graph point on this line to its preceding
tick (the point itself at a tick), by the same run rule.
For an oriented segment concatenate its start connector,
the tick path and the inverse of its end connector. For
decreasing tick order reverse the stored tick path. The
product acts between the corresponding endpoint frames.

Reverse use gives exactly the inverse. Inserting any number
of subdivision points on one line changes no product. The
two identical connectors cancel and the tick path on the
line composes, also at a backtrack. The connector of one
line at a crossing need not be the connector of the other
line. The endpoint site is common. These rules specify
a path for each input segment independently of all later
observations.

Subdivide collinear overlaps at all their endpoints. Identify
equal subintervals, reversing when needed, and ignore empty
ones. Let $q$ count the remaining oriented representatives.
Each is a product of at most three coordinate-monotone paths,
has at most $C/a$ bonds and stays within $C\eta$ of the
physical segment. For each representative choose a closed
subinterval in its interior, of fixed positive length and
separated from every other representative. This is possible
since distinct lines have at most one common point and
collinear representatives have disjoint interiors. For all
sufficiently small $a$ a tick step inside that subinterval
has an axial run of at least $\eta/(2a)$ bonds along its
parameter axis. It is used once and no other representative
uses those bonds. Indeed connectors have length at most
$C\eta$ in physical units, and the tick part is monotone.
These runs can be selected simultaneously for all $q$.
Thresholds here may depend on the fixed graph.

## 2. Paths whose endpoints are summed

For an anchor $Y$ and fine position $X$ use the straight
segment from $Y$ to $X$. Divide it into $M$ equal steps,
round the division points, then use signed $x,y,z,t$ runs
in each step as above. Use this prescription for a transported
field even when a fixed polygonal observer happens to have
the same two endpoints. Denote this path by its endpoints
when discussing distances. It is monotone on each axis and
lies within $C\eta$ of the segment. All fixed anchors and
positions lie in a common bounded box.

If $|X-Y|_\infty>10aMB$, the last step has a run of at
least $B$ bonds since that coordinate changes by more than
$10aB$ before rounding. Hence among its last $B$ bonds
there is a straight piece of length at least $B/4$.
For a fixed axis of displacement $d$ in absolute physical
units each step on it has length between
$d/(aM)-2$ and $d/(aM)+2$ in fine units, if the lower bound
is replaced by zero when negative. In particular if
$d\ge\eta$ each axial interval of $L=\lceil\beta(1+\log\beta)^2\rceil$
bonds meets at most two of these runs in an axial bond,
since $\eta/(aM)-2>L$ eventually. For a fixed polygonal
representative the same count is bounded by a constant:
a nonzero component of its tick direction is fixed and
its two connectors each have just one such run.

We use two elementary volume counts. For any physical
line segment in the box the volume of its $\rho$-tube
in the fine count $a^4$ per site is at most $C(\rho+a)^3$
for $0<\rho\le1$. Cover the segment by at most
$C/(\rho+a)$ balls of radius $2(\rho+a)$. For any one of
the discrete paths the number of sites at distance at most
$2B$ **in fine units** is at most $Ca^{-1}B^4$, by the
bond count alone. For the portion of such a monotone path
in a ball of radius $\rho$ one can use
$C(1+\rho/a)B^4$ for its fine $2B$ neighborhood. Between
the first and last points in the ball each coordinate
moves by at most $2\rho$.

## 3. The reciprocal pair

Let $X,Z$ be the two fine positions and $Y,Y'$ their anchors.
Require $X$ within $2aB$ of the discrete path from $Y'$ to
$Z$, and $Z$ within $2aB$ of the path from $Y$ to $X$.
Count the pair including its two ordinary weights $a^{5/2}$.
Uniformly for fixed anchors in the box,
$$
 \boxed{\displaystyle
       a^5\,\#\{(X,Z)\text{ meeting both conditions}\}
                        \le C B^4\sqrt\eta .}                       \tag{1}
$$
In particular the price tends to zero even though neither
endpoint need have a free last interval.

For $|X-Z|\le\sqrt\eta$ first choose $X$ in the box, then
count the part of its path within $2\sqrt\eta$ of $X$ using
§2. The result is at most
$C a^5 a^{-4}(1+\sqrt\eta/a)B^4$.
For $|X-Z|>\sqrt\eta$ there are $s,t\in[0,1]$ such that
$$
      Z=X+s(Y-X)+O(\eta),\qquad X=Z+t(Y'-Z)+O(\eta).
$$
Here vector errors have norm bounded by $C\eta$.
Thus $s,t\ge c\sqrt\eta$. In the direction of $Z-X$,
the projections of $Y-X$ and $Y'-Z$ are respectively
positive and negative for large cutoffs. Their orthogonal
components have norm at most $C\sqrt\eta$. Consequently
the segment from $Y$ to $Y'$ contains a point whose
projection is that of $X$, at distance at most
$C\sqrt\eta$ from $X$. This case is impossible for $Y=Y'$.
For distinct fixed anchors count $X$ in this tube and $Z$
within $2aB$ of the path of $X$. The cost is at most
$C a^5 a^{-4}\eta^{3/2}a^{-1}B^4$. This proves (1).
For a fixed finite anchor set one can sum this bound over
the two anchor choices before selecting any tag at either
site.

## 4. Unequal anchors at a mixed contact

Take two paths ending at the same $X$ with $Y\ne Y'$.
Their product is read back to one anchor and forward from
the other. Choose the point $P=(X+Y)/2$. Except at a set
of $X$ of fine volume at most $C\eta^3$, there is a straight
part of the first path used once, of length at least
$c\eta^2/a$ in fine units, avoiding the second path and
any prescribed finite list of other paths as in §§1–2.
The constant can depend on the distinct anchors, the box
and the number of paths, uniformly in the other endpoints
held fixed.

Indeed first exclude $P$ within $C_1\eta$ of any of the
other fixed segments by the tube bound and the affine
rescaling by two. To exclude the segment $Y'X$, use
$$
 \operatorname{dist}(P,\operatorname{line}(Y',X))
  = \frac{|Y-Y'|}{2|X-Y'|}
            \operatorname{dist}(X,\operatorname{line}(Y,Y')) .
$$
This is the two expressions for the triangle area, for
$X\ne Y'$. Exclude the corresponding tube including $Y'$.
The step at $P$ stays within $C\eta$ of $P$. Its longest
run is used just once by monotonicity. In particular
$$
 \boxed{\displaystyle
  \text{outside fine volume }C\eta^3,\quad
     \text{the free length is at least }c\eta^2/a .}                 \tag{2}
$$
Indeed the tube already excludes $|X-Y|\le\eta$, and the
largest of four displacements is at least $|X-Y|/2$.
Choose $C_1$ larger than the combined rounding and step
constants. Both lengths in (2) and §1 exceed $B$ and
$L+2$ eventually. If every nonzero moving axial run must
also exceed $L$, discard the four strips of width $\eta$
at each anchor, at additional volume $C\eta$ per endpoint.
For a product involving another summed position apply this
argument with that position fixed, then sum it with its
own volume weight. This counts coincidences as well.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
