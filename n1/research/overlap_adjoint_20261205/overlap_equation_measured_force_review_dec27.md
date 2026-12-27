# Independent review of the measured action derivatives

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Measured force (1)–(5)](overlap_equation_measured_force_dec27.md)
under the stated hypotheses**, revised working-tree blob
**a029db5a1e91d5e5e0e2a22cd24940dbf71c6840**.
I verified the 18 local pins against main
**3d8c32204ee840a776acbda52310da3ed6335503** and
[Cells](overlap_equation_cells_dec27.md)
**af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**,
[Force](overlap_equation_probes_dec27.md)
**2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b** and
[Suffix](overlap_equation_suffix_dec27.md)
**5fa8743df1527e46395b40f01ea808a230f12692**.
The November PDF blob is
**693327be07b624cd7c98344da10f6c6bab533fbb**.
I reviewed these three inputs, contributed the discarded-face
tag in Force and requested the reciprocal scale clarification
after (2).

Keep the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center, zero angle, positive exponent, orientation,
all saturations and one vacuum denominator.

## Five readings and the two raw maps

In [Supercurrent (4), (7)](overlap_supercurrent_separated_dec25.md)
the three field readings have weight $9/2$. Each of the two
remaining readings has field weight $7/2$ and one derivative
on the test. There is no lower constant-profile reading or
three-slot reading in the specified charge and output.
Thus [Columns §4](overlap_schedule_columns_dec26.md)
has identity reading on this multiplicity. The full five
directions are needed before quotienting by field equations.

At level $l$ the conversion from the test length $\rho_l$
of Columns to the mesh $a_l$ multiplies the two coefficient
entries by $\rho_l/a_l$. For the derivative-to-derivative
block of Columns (6) the three factors give
$$
       \frac{\rho_l}{a_l}
       \frac{\rho_{l+1}}{\rho_l}
       \frac{a_{l+1}}{\rho_{l+1}}=\frac1{L_{l+1}} .
$$
For every block the conversion at an interior level cancels
its inverse in the ordered product. The $L_{l+1}^{4}$ from
the child sum cancels the corresponding averaging factor.
This gives the propagated physical reading
$\mathcal L_{N,r}^{-1}v$ with $\mathcal L_{N,r}$ of (1).

At $N$, [Fields (4)–(5)](overlap_fields_all_dimensions_dec25.md)
gives one slot and one curvature in the physical stencils.
The field derivatives may act on either factor.
A mesh difference has bounded coefficients, and the profile
derivatives on the raw current columns have factor $a_N$.
The resulting cost in [Breaking (3)](overlap_schedule_breaking_dec26.md)
is bounded by $C_{J_N}|v|$ directly at the raw start.
This argument never infers a bound on the larger mesh test
ball from a bound only on the smaller Columns test ball.

Subtract the Breaking raw lift from the physical one.
Their field readings agree on constants and their current
readings agree on affine tests. On every subsequent step
use the common linear placements of
[Placement §1](overlap_channel_step_dec27.md).
After each propagated difference subtract the Breaking lift
of its newly generated reading. The unread remainder
contracts by $C_{J_k}L_k^{-3/2}$ including the child sum.
A reading $z_l$ generated at $l$ contributes
$\mathcal M_r\cdots\mathcal M_{l-1} z_l$ at $r$,
with empty product for $l=r$. Factoring the full product
on the left gives exactly the order of (2).
Breaking (6) leaves $4C_{J_k}/L_k$ per inverse step.
By Breaking (1) the sum of relative errors is at most
$$
       \frac{4 C_{J_N}^{\,2}}{L_N}\,\frac{1}{1-1/3}
          \le \frac12
$$
eventually, including the enlarged pre-ratio costs.
This is one change at the raw start. The inverse of the
parenthesis in (2) costs at most two.

In [Transport (1)–(2)](overlap_channel_transport_dec27.md)
use $\rho_N$ now for the full matrix norm.
The ratio of the scales at $r$ and at zero is
$M_{0,r}^{1/2}h_rt_r/(h_0t_0)$, fixed through the cutoff
limit. Thus the corrected reciprocal scale gives
$$
  \|\mathcal L_{N,r}^{-1}\|/\rho_N+
         \rho_N\|\mathcal L_{N,r}\|
                \le C_r\exp(C S_N^{1/2}).
$$
The two terms in (1) use respectively $1/(\rho_N Z_N)$
and $\rho_N Z_N$. Use $1/2\le k_1\le1$ eventually and
Transport (2) at the selected periods, with $N$ above
their onsets. The first factor can also be bounded using
the bounded bare vector of Breaking (8)–(9) in Transport §3.
Since $S_N^{1/2}/y^\delta$ tends to zero for every
$\delta>0$, these estimates prove (1).

## Insertion and variation

With the physical right inverse throughout,
[Curvature (5)–(7)](overlap_equation_curvature_dec27.md)
gives the exact cancellation of the third field component
of the second term in (3). Each of the five remaining
coefficients divided by $Z_N$ is bounded by
$C_\delta\exp(C_\delta y^\delta)|V|$.
Work on unit vectors first. For an added finite stencil
there are boundedly many roots per fixed slot. The
displacements do not change the charge of its paired
copy or the single fine contact at a given endpoint.
A test $a_N\partial f$ costs one additional ordinary
derivative on the smooth family. These observations give
the same starting powers for Force §§2–5, including the
omissions. The long-suffix buffer in Suffix §3 includes
all added displacements.

For a unit component $v$ of the physical raw lift,
the vector $a_r^{-4}\mathcal L_{N,r}^{-1} Z_N v$
produces precisely $\mathcal D_N[Z_N v]$.
Use [Limits (1)](overlap_schedule_limits_dec26.md) on
its fixed physical basis and (1) on its coefficients.
Keep the formal derivative entries as in
[Short §1](overlap_schedule_short_distance_dec26.md).
This proves Suffix (1) separately on the extra columns.
For (3) itself apply Curvature (7) with empty complement.
There are no polynomial contacts and no singleton scalar.
Small losses of the form $\exp(C_\delta y^\delta)$
with $\delta<1/5$ fit the decay of Cells (2).

At fixed $t,d$ first compare with the actual centered
marginal of (3) by Cells (2), retaining the direct measured
incidences. Only then replace that marginal by
$\mathcal H_{t,N}(V)$ using Curvature (7) at $s=t$.
The elementary tensor factor has bounded variation at
each fixed coefficient by Cells §2. The triangle inequality
and linearity in $V$ give (4) before any output bra.

For (5) the full cost of [Products (12)](overlap_schedule_products_dec26.md)
at $t$ multiplies just the first error. On the tensor side
the ordered substitutions give the centered density of
[Mixed starts (1)](overlap_original_current_hybrid_dec27.md).
The separation kills every local subtraction joining the
groups. All within-group terms remain. Integrating the
density bound against the reference probability and
appending the common draws gives the second variation
bound independently of $t$. The two loop choices use
Curvature (4), with divisor four at side two.
The order is fixed $t,d$ first, then $t$ increasing,
then the selected periods, or the stated slow diagonal.

I checked the mesh changes, ordered products, regenerated
readings and component cancellation in SymPy with exact
rational arithmetic on 30 intervals of noncommuting
five-dimensional matrices. The result concerns the two
action derivatives with their four mixing directions.
It gives no unrestricted moving-level bound or cubic
overlap comparison.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
