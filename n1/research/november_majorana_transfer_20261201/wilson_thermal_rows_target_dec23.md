# Bounds for arbitrary monotone Wilson paths and contacts for three families

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14 and
C18 at B08.5, D01–D04, D10 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Input main **e33239fdb4ee7047e5822ec146d0c60072a9b62f**,
map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
Output [November Majorana transfer](./). References to older
files in this packet are to this main.

## 1. Estimate to test

[The six-clover density §§1–3](wilson_magnetic_density_dec23.md),
blob **f41b820e35bf23e8c1509c7b74b959438f2bb629**, uses one
common choice of path per site on odd variables, a logarithmic
piece bound and constants at fixed order. [The analytic cell
estimate §§1–2](wilson_cell_series_dec22.md), blob
**3ef2f342a330b8999accc6fd24e5fc9c6881da88**, uses a common
ternary tree. Test the ordinary and equation series with
**independent** paths for each tag and site, no bound on turns,
in the Fourier norm for the original terminal variables. The
first missing estimates are attenuation on a final staircase,
a placement count summable over every degree and the signed
gauge integral of the remaining mixed transport. The last
calculation must distinguish a repeated connector from two
independent gauge observations. Seek separate internal
technical and scope reviews before assessment.

For arbitrary monotone paths require an all-degree bound
and a common subsequence for each countable prescribed family.
Identify the connector explicitly for fixed physical choices
among the interleaved tree, four runs and six runs. A choice
alternating with the cutoff need not have a full-sequence
limit. See [the two limit orders and counterexample](wilson_thermal_rows_limits_dec23.md).
These are bounded source results. They leave the physical mass
calibration, unrestricted composites and the cubic spin
comparison in the open interval unresolved.

## 2. Regulator, normalizations and actions on the tests

Use [the joint sequence (1)](wilson_magnetic_cells_target_dec23.md),
blob **cf35917acbf186b68d44028175e6e73f881dfe52**,
$$
   b=3^{5j},\qquad a=(36b)^{-1},\qquad N=36\cdot3^{6j},\qquad
                 \beta=4/g^2=4\log N,\qquad |m|\le1/2592 .
$$
Keep the physical Wilson integral $I$, exponent
$-\lambda^TCD_W(m)\lambda/2$, charge divisor $\operatorname{Pf}(C)$
and thermal denominator $Z_1=I[1]$. Time spin is antiperiodic,
spatial spin and gauge periodic. Use the periods $N$ for $t,y,z$
and $L_1$ for $x$. The [two-transfer theorem (1)–(2)](wilson_cylinder_transport_dec22.md),
blob **3ef4e8aff63e638617b7dfaf1e1bb391ecbdc22f**, gives the
following domains.

* Take $L_1$ a multiple of $N$, at least $L_*(N)$ of that
  theorem. Use every mass in the stated cap, including sequences
  approaching the center of the critical search.
* For $L_1=N$ use $Z_2/Z_1\le2$, where $Z_2$ adds an
  antiperiodic $x$ spin. In particular take the closed complement
  of [the open one-loop interval (2)](wilson_orbit_window_dec22.md),
  blob **c091996901e9760cfd0c1d77ab36bff1b28ce1dc**.

All cut estimates apply on this sequence. They require
$\beta/\log N$ in a compact positive interval, the displayed
mass domain and the two lengths. They do not require
$N=36b^2$ of the earlier cell calculation. No minimum
growth rate for $L_*(N)$ is used. The short physical period
is $Na=3^j$. Every fixed box together with all its prescribed
cells eventually embeds in one lift away from the seam.

Use a fixed finite set of widths $u=b/3^k$ for nonnegative
integers $k$, cells nested with common grid origin, lower
corner convention. For every fine site $v$ in a fixed physical
box allow distinct odd equation and ordinary tags $\xi,\zeta$
at that site, all on the left, equations first. For each
individual tag choose a deterministic path from its own cell
corner to $v$ with nondecreasing coordinates. Write $R_v$
for its transport back, retaining the tag dependence and the
spin sign. With unit component covectors the site insertions are
$$
       a^{3/2} R_v(D_W(m)\lambda)(v),\qquad
       a^{5/2} R_v\lambda(v).
$$
The [November signed shifts, WilsonFrame and lap_factor,
lines 20–56](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**, use spin
commutation, unitarity and the common signed inverse. Here each
shift permutes the sites with an orthogonal adjoint factor and
the scalar seam sign. Thus a reversed shared word cancels
exactly with its forward word, while an unmatched word acts
by the actual product. We use no overlap gap. The descending
time-first ternary tree gives exactly the original
[successive mean (1)–(4),(9)–(10)](../stage30_20261124/wilson/exact_blocking.md),
blob **e002bf79664cbee709479407f7ae9a9728935fc1**, times
$(au)^{5/2}$ after summing a constant ordinary test on a cell.
Other transports are choices of inserted observables only.

In the left-source exponential use the original positive
equation quadratic correction of [ordered contacts (3)](wilson_critical_products_dec21.md),
blob **a71f928510b93ca042d71b72a31e3ead6c82b118**. With $F$
the equation covectors before $D_W$, the exponent of that
correction is $\xi^T F D_W C^{-1}F^T\xi/2$. It removes the
equation–equation source block alone. In particular $k'$ equations
in a coefficient must pair to distinct ordinary partners on
their own sites. Each mixed source pair at $v$ gives the entry
$$
                    -a^4 R_{i,v} C^{-1} R_{j',v}^T.                 \tag{1}
$$
Unit covectors on either side have been suppressed. The remaining
$p$ ordinary rows give their **undivided** integral times
$a^{5p/2}$ with all transports. Use the exterior permutation
signs. This follows at invertible fields by square completion and
at every field by simultaneous scalar shift and continuity of
the original polynomial. It keeps the signed minors without
an inverse at a singular field.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
