# Counting the original ray sites with one variation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6abc79158a784995d0b6afee2e4951145145b5cd).

Use [Cuts §1](cuts.md) throughout. Work in the prescribed
compact lifts with the paths of
[Geometry §2](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md).
A ray joins a fixed anchor $Y$ to a variable site $X$ using
$M_0=\lceil a^{-1/4}\rceil$ ticks. Subdivide the segment at
equal parameters, round, and join successive division points
by ordered coordinate runs. Use all original ties, signs
and seam transitions. In particular two uses of the same
anchor and site have identical paths. Use the fixed common
lifts and margins in
[Basic §§1–2](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
Write $D_*=\lceil y^6\rceil$. A negligible error means
$O_A(a^A)$ for every fixed $A$ after the stated sums.

## 1. Expansion and powers

Use precisely the original measured expansion of
[Tree §§1–3](../overlap_adjoint_20261205/overlap_tree_compensation_dec29.md),
[Shift §§1–3](../overlap_adjoint_20261205/overlap_marked_shift_dec29.md)
and [Estimates §1](../overlap_adjoint_20261205/overlap_tree_estimates_dec29.md).
At first leave out the sixteen local columns. They are
restored in [Action §3](action.md). The new elementary
ordinary and equation rows are those of
[Table §1](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md).
At site $v$ they have deterministic profile, spin and
tag factors and sizes $a^{5/2}R_v\lambda(v)$ and
$a^{3/2}R_v(D\lambda)(v)$, respectively. There is no
independent birth for a ray. Use one combined equation
square. The equation translation, velocity hits and
incident removals are unchanged, including a mark on
the equation transport.

Hold the sites of equation to ordinary pairs, common
births and fine ordinary half pairs fixed first. Call
them passive for this count, even when a tangent will
meet one of their transports. Keep the actual products
and prefixes. The sum of absolute site weights for each
such pair is bounded at fixed roots and widths, allowing
the common constants and $P_y$. For an ordinary half pair
keep in addition its factor $a$. This follows from
Estimates §1 and counting Cauchy–Schwarz for the new
site envelope $C a^2$. Use the same width and root sums
as there with the additional fixed ray anchors. A root
appearing only once must be an exposed end, another
specified anchor or a retained site. The turns of a ray
are **not** exposed roots. A velocity and differentiated
generator transform together in the original contraction.
Apply these rotation tests before the absolute bounds.
At a repeated root sum two coefficients by their square
budgets. All these sums cost at most $P_y$ for the
errors with a power gain.

The remaining terminals consist of ordinary sites, including
a shifted site, equations going to output, and clovers.
Let their first two counts be $m,r$ and let $\delta_v=0,1$
count the variation. Apart from the terminal envelopes
$h^{-2}$ and $P_y$, the price at fixed positions and bond
is bounded by
$$
                 a^{m/2+(2-\epsilon)r-\delta_v/2},
                   \qquad 0<\epsilon<1/8.                         \tag{1}
$$
Use $h=n=d/a$ up to a fixed constant for a ray. This is
Estimates (1), with the same assigned output columns.
Fine half pairs already set aside contribute their own
powers. When $m=r=0$ the extra velocity, if present, has
the single-letter gain of Estimates §1. An output-only fine
form has its additional gain there. A transporter variation
also has its factor $y^{-1/2}$, to be used on the surviving
terms.

## 2. Witnesses and one possible cut

Let $q$ count the remaining **ray** terminals. It excludes
the rays in passive entries. Fix the original widths, roots,
passive entries and invariant stencil positions. At each
fixed terminal assignment use [Cuts](cuts.md) if there is a
transporter tangent. It costs at most $P_y$ possible bonds
after signed errors. This count alone does not allow a cut
to be held fixed while still varying its own path.

Use the following second restriction on the original paths.
Each terminal needs a witness within $12D_*+O(1)$ in fine
maximum distance. This can be a fixed item, an end of
another walk including turns, or the cut on **another**
walk. Its own cut is insufficient. Here are the details
that permit simultaneous use of these two restrictions.

* Use [Endpoint §§1–2](../overlap_adjoint_20261205/overlap_measured_endpoints_dec27.md)
  and the full-output argument in
  [Ray contacts §2](../overlap_adjoint_20261205/overlap_breaking_rays_contacts_dec28.md).
  Include the retained sites at $t$. A short unwitnessed
  path has an isolated rotatable root. For a long one
  use the last $D_*$ bonds, splitting the other walks at
  their collinear ends and at the actual cut if present.
  An interval of another walk meeting these last bonds
  with neither end close continues a further $D_*$
  unused bonds past the terminal coordinate. Replace
  through intervals with all their uses identified. Then
  the terminal adjoint has a free part. This works with
  either direction of each axis by monotonicity.
* For the marked path itself use a fixed fraction on one
  side of the one cut, excluding the velocity link. Bounded
  extra stencils and prescribed windows can be skipped as
  in [Local action §2](../overlap_adjoint_20261205/overlap_local_action_dec29.md).
  Source §2 needs only $O_A(y^5)$ bonds. The numbers of
  crossings and ends here are polynomial in $1/a$, enough
  for the negligible errors. Include the actual nonaxial
  representatives before these tests. Their turns do not
  have to be removed independently of a ray.
* Both restrictions are geometric. For discarded assignments
  apply the relevant signed comparison to the original
  coefficient. On their intersection retain the unchanged
  coefficient. This avoids a comparison between the two
  different auxiliary Haar constructions.

Choose one arrow from each terminal to a witness. There
are boundedly many systems of **target labels** apart from
polynomial fixed data. Count the choices of the target
end inside the following bounds. At a variable cut first
identify the target path. When its site is known, sum the
possible cut positions only once.

A tree feeding any known path costs at most $P_y$ in
reverse order. Indeed a cell of side $h$ enlarged by
$O(D_*)$ meets at most $C(h+D_*+1)$ vertices of a given
monotone path per lift. The sum of signed coordinates in
its monotone directions increases by one at each step.
Repeated zero ticks furnish just one possible location.
This bound, the polynomial size of each witness ball
and $h^{-2}$ suffice, even for a target ray. The same
argument counts the first use of a variable cut. Later
uses have fixed position. There are boundedly many lifts
and the remaining fixed graph has polynomially many
monotone pieces. For a cut on a path not used as a
witness apply the fixed-site bound **last**.

## 3. Directed cycles

If a cycle uses the variable cut, count its cut first
within that cycle, before the trees pointing into the
cycle. An arrow to a fixed path, including a passive
pair, cannot lie on a cycle. Cycles containing only
nonrays have the bound of Estimates (2), including
its reciprocal-pair argument. We give the other counts.
Use $T=a^{-1/4}$ so $M_0\le2T$ eventually.

### At least three vertices

Release a smallest-side site first and drop its outgoing
arrow. In reverse order count each arrow by the polynomial
volume of a witness ball and the number of ends on the
target. A ray target costs an extra $T$. Count at most
one extra factor $n$ for a variable cut. If the dropped
arrow was the only one using that cut, the fixed-site
bound suffices instead. Thus for increasing sides
$h_1,\ldots,h_l$ and $q_c\ge1$ rays, the cost apart
from $P_y$ is at most
$$
              h_1^4\, n\, T^{q_c}\prod_{i=1}^l h_i^{-2}.
$$
This is bounded. The first two inverse squares pay
$h_1^4$. The last side is $n$ and pays $n T^3$ up to
a period constant. If $q_c>3$, at least $q_c-3$ other
ray sides remain to pay the extra factors.

### Two vertices

* Two rays cost at most $P_y T$. Use an arrow which does
  not point to a variable cut, at least one of the two.
  One site is free and the second has $O(P_y T)$ choices
  from the first. The free count $O(n^4)$ is paid by the
  two envelopes. If necessary sum the cut last.
* For a ray and a nonray of side $h$, use the arrow
  **from the ray** if it points to a normal end of the
  nonray. This costs at most $P_y h^4/(h^2n^2)$.
  The possible cut on the ray can still be counted last.
* The exceptional alternative is the arrow from the ray
  to a variable cut on the nonray. The ray terminal
  then lies in the enlarged nonray cell, so it has at
  most $P_y h^4$ choices. At fixed ray terminal the other
  arrow points to an uncut end on that ray, giving at
  most $P_y T$ choices. Apply the fixed-site cut count
  now. This costs at most $P_y T(h/n)^2$. In particular
  one never pays the full volume of the torus for this
  ray endpoint.

If the numbers of double-ray cycles and exceptional mixed
cycles are $b,c$, then $2b+c\le q$ and $c\le1$. For
$q\ge2$, $2q-2-b-c\ge1$. Each ray carries at least
$\sqrt a$ from (1), even if sent to output. Thus the
net gain is at least $a^{1/4}$ up to $P_y$ after the
variation and all turn costs. With $q=0$ there is no
turn cost, even if many passive intact rays are present.
See [Cycles.lean](Cycles.lean).

## 4. One free ray

Now $q=1$. We can do better than the mixed-cycle count.
Hold all passive ray endpoints and the measured graph
fixed. The remaining **nonray** elementary walks, even if
their sites are still variable and chosen after $X$, have
at most $P_y$ straight runs. This includes trees at all
widths, six-run clovers, gauge stencils and any passive
nonray partners. We construct a single exceptional set
for the free endpoint $X$ independent of those choices.

Use [Ray geometry §1](../overlap_adjoint_20261205/overlap_measured_rays_dec27.md).
If fewer than two displacements from $Y$ exceed
$100a M_0 D_*$ in absolute value, the fine volume with
site mass $a^4$ is at most $P_y(aM_0)^3$. Otherwise
take a large axis. Its runs in the middle third have
length at least $100D_*-2$, and their lines are distinct
by a second large coordinate. In each of three transverse
coordinates the affine coefficient of $X$ is at least
$1/4$. A coincidence with any fixed parallel line costs
$O(a^3)$ of volume per tick, including rounding and the
bounded lifts. There are at most $P_y M_0$ fixed lines
from the other rays and the graph. Even excluding the
union over all middle ticks costs $P_y M_0^2 a^3$.
The resulting exceptional volume is at most
$$
                    P_y(a^{9/4}+a^{5/2})\le P_y a^{9/4}.            \tag{2}
$$
Outside it the $P_y$ remaining arbitrary lines cannot
cover the distinct runs of the middle third. A single
marked cut and finitely many windows still leave a
free stretch on the original path. Apply Source §2 to
that one adjoint, with all other factors in the complement.

On the exception count the free ray first in the
construction of the assignments. Its envelope $C a^2$
times the site count in (2) is at most $P_y a^{1/4}$.
With the ray held fixed the nonray terminals have the
$q=0$ bound of §§2–3. In particular their arrows to
this ray can use any of its turns. No incidence on
the free ray itself is required in this count. This
choice of order matters for a reciprocal witness.
The remaining $\sqrt a$ on the ray pays the worst
variation in (1). Thus the terms with any unpaired
ray are negligible to order $P_y a^{1/4}$.

## 5. Passive entries

It remains to consider $q=0$. A passive mixed pair with
one ray against a nonray is at the same fine site.
The proof of (2) works with its nonray partner among
the arbitrary $P_y$ lines. A pair from distinct fixed
ray anchors at that site has the same exceptional
volume by [Count (3)](../overlap_adjoint_20261205/overlap_local_ward_count_dec28.md)
and [Ray contacts §3](../overlap_adjoint_20261205/overlap_breaking_rays_contacts_dec28.md).
Indeed for equal middle ticks a meeting contradicts the
fixed anchor separation. For unequal ticks the three
transverse differences have coefficient of size
$|k-k'|/M_0$. Sum over $k'$ using $\sum_{j\ge1} j^{-3}$
and average over the middle $k$. Failure of every free
run requires a meeting for a positive fraction of all
middle ticks, since the variable nonrays have only
polynomially many lines and the fixed coincidences of
(2) have already been excluded. The cost is at most
$P_y(a M_0)^3$. A tangent still allows the comparison
on a free subinterval.

The ray envelope restricted to this exceptional set has
counting square norm at most $P_y a^{9/8}$. Apply
Cauchy–Schwarz to the other envelope. The resulting gain
pays even a lost $a^{-1/2}$ from (1). For a fine ordinary
half pair its explicit factor $a$ already suffices.
These arguments keep every other passive site fixed,
then use absolute bounds on its site weights. Thus no
circular independence of the exceptional sets is needed.
The nonray terminal sum at fixed passive sites costs
$P_y$ by §§2–3 before (1).
See [Geometry.lean](Geometry.lean) and [Mass.lean](Mass.lean).

Only equal-anchor passive ray entries remain. Without a
tangent on them their color contraction is the identity.
With such a tangent, [Prefix](prefix.md) treats one
occurrence before combining the variations.
