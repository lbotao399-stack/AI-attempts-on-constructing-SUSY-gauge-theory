# Independent review of the rounded-ray estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Rays (1)–(6)](overlap_measured_rays_dec27.md)
under its cited hypotheses**, working-tree blob
**d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**.
I checked all 11 local pins against
[Endpoint](overlap_measured_endpoints_dec27.md)
**95053738d7184cde5fc35e2dade4b754733fb6aa**,
[Networks](overlap_measured_networks_dec27.md)
**87fce4392b9473174e14d323c690590e144650d0**
and main **d183397cc627d42af73e3311c399e582060f92a0**,
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless adjoint SU(2) Majorana half-overlap,
periodic gauge, spin antiperiodic on all four axes, smooth
collar, trivial imposed center, zero angle, positive exponent,
fixed orientation, all saturations and the original denominator.
Use only the geometry of the Wilson reference. Keep the compact
lift, margins, fixed anchors, original ties and time offset.
The list of other walks is fixed before counting the first
endpoint.

## Transverse coordinates and variable endpoints

In a run along $\mu$, lower-numbered coordinates have
completed step $k$ and higher-numbered ones have completed
$k-1$. This gives (2) for either sign. With $M_0$ steps,
a transverse coefficient $u>0$ restricts the endpoint to
physical length at most $C a/u$ counting the mesh. At
middle steps all three costs are $C a$. There are at most
$C(1+y)^C M_0^2$ choices of a run and fixed parallel line.
The excluded volume is at most $C(1+y)^C a^{5/2}$.
Two large displacements suffice for the grid comparison.
One supplies the long run and the other distinguishes its
lines even if the grid is selected as a function of $X$.

For a second ray to $X'$ within $C aD_*$ of $X$, a bond in
both copies of step $k$ would give
$$
 (1-(k-1)/M_0)|Y-Y'|\le C(\eta+a+aD_*).
$$
This uses the full anchor separation and the diameter of a
step. For unequal steps the three transverse differences
have the same absolute slope $|k-k'|/M_0$. The count (4)
is valid uniformly over the offsets.

For independently varying $Z$ and distinct anchors, the two
middle parameters in §2 differ by at least $1/10$. The
orthogonal projection off the line through $Y',Z$ is affine
along the first segment. Its values at the two parameters
determine its values at both ends with coefficients bounded
by ten each. Hence simultaneous meetings imply that the
distances of $Y$ and $X$ from that line are at most $C\eta$.
Taking the exterior product with base point $Y'$ bounds
the distance of $X$ to the fixed line through $Y,Y'$ by
$C\eta/|Y-Y'|$. The box and anchor separation are fixed.
The tube costs $C(\eta+a)^3$ independently of $Z$.
This permits dropping the first arrow of the reciprocal
pair and summing only the other witness at fixed $X$.

## Common anchor

Monotonicity makes elapsed length equal to the one-norm
distance from the rounded anchor. Reciprocal maximum
distances at most $10D_*$ therefore give a path-length
difference at most $40D_*$ and endpoint distance at most
$40D_*+80D_*$. In §3 the three discarded volumes, up to
polynomials in $1+y$, are bounded by
$$
 aM_0D_*,\qquad M_0^2(aM_0)^3,\qquad M_0(aM_0).
$$
Their powers are $3/4,7/4,1/2$, respectively. The first
axis in the first step agrees automatically. The long
transverse displacement prevents all different-step
matches, so any mismatched line has a free stretch.

On the common prefix use Source §2 on **one** fundamental
product in both occurrences. Keep the physical, coordinate
and first-column windows excluded from the selections.
The invariant tensor in the product of two real adjoints
is the color metric. Its squared norm is three. The Haar
projection thus gives exactly Cells (6), and the common
earlier rotations preserve the metric. A single free
adjoint has zero Haar mean. These statements use the
specified margins and the fixed microscopic list.

## Additional refinement by /root/curl_review

In (4), for fixed $k$ the sum over $k'\ne k$ costs at most
$$
 C\big(a M_0(1+D_*)\big)^3
 \sum_{\substack{1\le k'\le M_0,\ k'\ne k\\
                 \mathrm{second\ ray\ steps}}}|k-k'|^{-3}
 \le 3C\big(a M_0(1+D_*)\big)^3 .
$$
There are at most two steps at each positive distance
and the sum of inverse cubes is at most
$1+\int_1^\infty x^{-3}\,dx=3/2$. The two-large-axis
exclusion has the same power. This sharpens (1) to
$C(1+y)^C a^{9/4}$.

The same power suffices in (6), with **identical endpoints**
in the common-path case. Require only two displacements
larger than $100(1+C_1)aM_0D_*$. Failure costs
$C(aM_0D_*)^3$. On all four axes exclude fixed lines in the final
three steps. Their transverse coefficients are at least
$1/2$ eventually, so fixed parallel line exclusions cost
$C(1+y)^C M_0a^3$. For each large axis the other large axis prevents matching
at any different step as in §3. If one of the six large-axis lines
fails to match, that run has a free stretch.

Otherwise, for each coordinate $\nu$, use a large axis
$\mu\ne\nu$. Its three transverse readings include both
division points $M_0-1$ and $M_0-2$ in coordinate $\nu$.
The rounded values for the two rays agree at both points.
Order the endpoints in this coordinate so $Z_\nu\ge X_\nu$.
Nearest-site rounding at the penultimate point gives
$$
 (1-1/M_0)(Z_\nu-X_\nu)\le a .
$$
The only possible nonzero difference is $a$. Subtract
$X_\nu$ and measure in fine units, so the rounding lattice
is the integers even on the time lift. At $r=1,2$ steps
back the two real values differ by $1-r/M_0$. To round
to the same integer the smaller one must satisfy
$$
 \frac{r(Y_\nu-X_\nu)}{aM_0}
       \in\mathbb Z-\frac12+[0,r/M_0] .
$$
Doubling the $r=1$ condition puts the $r=2$ value in
$\mathbb Z+[0,2/M_0]$. This is disjoint from
$\mathbb Z-1/2+[0,2/M_0]$ for $M_0>4$, including ties.
Thus $Z=X$. The final step has more than $D_*$ bonds and
every run in it is clear. Use the last $D_*$ bonds of
the full common path.

I checked 160,908 coordinate cases with rational anchor
offsets and both choices at ties. Of 49,152 two-large-axis
tests, 12,308 had identical endpoints and 36,844 had an
unmatched selected line. The finite checks supplement the
proof. These estimates concern path geometry and the
specified Haar comparison. They do not certify a spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
