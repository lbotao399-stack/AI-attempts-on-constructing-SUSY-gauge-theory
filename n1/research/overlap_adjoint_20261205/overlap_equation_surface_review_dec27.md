# Independent review of the derivative of the sharp root restriction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Surface (1)–(6)](overlap_equation_surface_dec27.md)
under the stated hypotheses**, revised working-tree blob
**dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
I checked all 14 local pins against main
**3d8c32204ee840a776acbda52310da3ed6335503** and
[Force](overlap_equation_probes_dec27.md)
**2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**,
[Suffix](overlap_equation_suffix_dec27.md)
**5fa8743df1527e46395b40f01ea808a230f12692** and
[Cells](overlap_equation_cells_dec27.md)
**af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
The November PDF blob is
**693327be07b624cd7c98344da10f6c6bab533fbb**.
I reviewed these three inputs, contributed the discarded-face
tag in Force and requested the clarifications about translation
and the placement of $Z_N$ in Surface.

Keep the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, orientation,
all saturations and one vacuum denominator.

## Angular derivative

In [Current (2), (13)](ward20_current_and_defect.md)
the backward summand is right multiplication by the site
generator, since left multiplication by its transported
generator gives the same tangent. Both summands have
zero Haar divergence. Their common factor in
[Deletions (4)](overlap_composite_contacts_dec25.md)
is $-g^2/2$. The chord $2\sin(\theta_p/2)$ increases at
$\alpha$. Its derivative cancels the reciprocal Jacobian
in the delta function. Failure therefore gives the positive
outward derivative and (1) has the stated minus sign.

At fixed other links the six plaquettes are isometries
of the varied link. Two distinct staples have coincident
centers only on a null set. Their distinct threshold
spheres intersect in zero surface area. Nonincident
thresholds are null in the other variables.
[Weights §4](gauge_weight.md) supplies smooth weighted
coefficients on every rank. Thus the product of the other
pass tests in each term is evaluated at $U^0$.
The link reversal takes a left tangent to the negative
right tangent at the inverse. Radial projection commutes
with reversal and the two endpoint gauge rotations.
This verifies the signed transformation even on the
backward term with its coefficient evaluated at $U^0$.

All six incident chords are at most $t_N+\Delta$
on the segment. Their weights are positive there.
The six ratios in (3) cancel the changes of exactly
those factors. The sine ratio restores the surface
density with the original $2/\pi$. The nonincident
weights and independent tests are unchanged.

## Repeated derivatives and interpolation

For the original word use the positive line selection
of [Probes §2](overlap_coincident_marks_probes_dec26.md)
with no physical labels, events or radius increases.
For $m$ coordinates at radii $y^{-\varepsilon}/(1+m)$
the total initial cost is at most
$$
       C h_N^2 y^{-\varepsilon}\frac{m}{1+m}
                             \le y^{-\varepsilon/2}
$$
eventually. In [Retained (3)](overlap_joint_schedule_variation_dec26.md)
sum the distinguished input over the labels. Every
other occurrence uses the common hit bound. Its rooted
series is independent of the number of labels.
The contracted totals and the extracted scalars are
summable. The pure part of Probes (10) costs at most
$C_de^{Cm}$ before the selection cost
$((1+m)y^\varepsilon)^{m/2}$. This proves (5)
on the actual schedule, also for $m\le3K$.
No estimate on growing mixed lists enters.

For the complex radial displacement use the analytic
inverse on a reverse hop. The Wilson perturbation has
only the two endpoint sites and costs $C|z|$. On the
fixed contour of [Bonds §2](overlap_division_bonds_dec24.md)
the distance conjugations at either endpoint retain
the Neumann bound for sufficiently small $|z|$.
Subtracting the original resolvent places the
perturbation between two resolvents. Each external
coordinate therefore has its own summable exponential.
Cauchy estimation on a fixed circle gives (6), including
all repeated derivatives of a single hop. The smooth
collar requires no complex continuation.

In the positive Berezin exponent each part of the
partition of the $K$ labeled derivatives supplies one
quadratic insertion. At most $K^K$ partitions occur.
The product of factorials of the part sizes is at most
$K!$. Only pairs incident on a new letter admit a fine
contact. For $K\ge n$ the remaining centered word has
length at most $n+2K\le3K$. Take the endpoint suprema
in (6) before using (5) on each word. This proves (4)
without dividing by a fermionic coefficient.

Equation (2) reproduces the Taylor polynomial through
degree $K-1$. At each remainder position $r$ the
absolute kernel cost satisfies
$$
 \int_r^\Delta |K_\Delta(s)|\,
            \frac{(s-r)^{K-1}}{(K-1)!}\,ds
       \le \frac{K^2\Delta^{K-1}}{K!}.
$$
Restore the actual weights at $r$ using the same
bounded ratios. After division by $y\log y$ the
upper limit of the logarithmic error in §3 is at
most $-B+C$ for each fixed word and fixed polynomial
cost. The choice of $B$ therefore gives every requested
power of $a$.

## Restoration

For $s>0$ in (3) the actual face $p$ fails. The other
tests at $U^0$ are held values in the $5b_N$ halo of
its assigned group in [Startup §§1–4](overlap_occupied_startup_dec24.md).
Other actual failures remain in the packing. Even for
two occurrences on one group,
$$
     2\log(K^2/\Delta)\le (2B+4)\log y+4\log 2
$$
eventually. By [Step (3)–(4)](overlap_schedule_step_dec26.md)
one flag gain pays this, the placement costs and the
required event reserve.

Restore the whole translated row on the smooth profile.
For plus output its charge is $-1$. Keep $Z_N$ outside
[Support §2](overlap_regulator_support_dec27.md) during
the first integration and the subsequent lift.
The first-step bound on this row is
$e^{-4S_N^{2-\epsilon}}$. Both current coefficients
and the gauge coefficient cost at most
$e^{-2S_N^{2-\epsilon}}$. Restoring $Z_N$ in
[Rough (1), (4)](overlap_channel_rough_dec27.md)
gives $C_{t,d,\epsilon}e^{-S_N^{2-\epsilon}}$
on the signed marginal. The opposite output follows
by reflection.

The ordinary row needs no chain or singular collar
truncation. Its polynomial size fits Force §2.
The shared group and omitted-root estimates of Force
apply. The inspection window is shorter than the
exclusion lengths in Suffix §3 and Cells §2, so no
conditional derivative falls on (3). The comparison
with the surface uses coefficients independent of the
varied link after integrating unused draws. The
restored marginal estimate applies to the ordinary
row with all roots present.

I checked 1,325 Legendre moments through $K=50$,
384 projected SU(2) tangents under gauge transformations
and inversion, and 26,443 partition terms through nine
derivatives of a finite Grassmann exponential by exact
arithmetic.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
