# From three local estimates to the second moment

This argument works on **one** positive measure. Fix a
physical period $d$ and put $M=a_N\kappa_{\rm probe}/\beta_N$,
$m=a_N\rho_N$, $0<\rho_N$ and $\beta_N\rho_N\to0$. Fix
$\kappa_{\rm probe}>0$ sufficiently small for the
[signed estimates](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/binding.md).
Append the original normalized chronological kernels to the
bare measure at $M$. Call this probability $\mathbb P_N$.
It includes the branch choices and their shared tags.
The [raw observation identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source70_20261230/U10/u10-actual-current-raw-gauge-observable-birth-physical-marginal-bra-preservation-primary-pin-dec30.md)
explains which marginal to mark in a signed source calculation.

## Local hypotheses

Use the deterministic site-centered cubes of
[the comparison](application.md), with the indicated
read buffers. The following three estimates suffice,
uniformly in the center and the fine cutoff $N\ge j$ on
the late tail. Take $\theta=9/10$.

| Quantity on the physical history | Required upper bound on the log of the expectation |
|---|---|
| $\exp(\theta z_W \sum_{B} r_p^2/2)$ at $j=N$ | $o(\beta_N)$ |
| $\exp(\theta\beta_j\sum_B\lvert W_j\rvert^2/2)$ at $j<N$ | $o(\beta_j)$ |
| $\exp(c_j\beta_j t_j\sum_{B,r_p>t_j} r_p)$ at $j<N$ | $o(\beta_j)$ |

Here $z_W$ is the true Wilson coefficient, $z_W/\beta_N\to1$.
For the third row take $c_j>0$ and $K_j$ as in
[Clipping](clipping.md), with $c_j K_j\ge 72/5$.
The third coefficient may be small. Its reciprocal and
the clipping constants must fit the stated schedule.
There is **no product** of the three observables.
They will be tested separately.

The first two estimates are of the form in the
[bare](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source70_20261230/U10/u10-actual-bare-full-local-action-thermal-root-normalized-signed-disk-and-variance-tail-receiver-dec30.md)
and [current](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source70_20261230/U10/u10-actual-current-retained-physical-weak-metric-thermal-mark-and-summable-local-native-rank-event-receiver-dec30.md)
arguments of packet 70. The third needs only a **linear**
large-chord estimate. See the [local strong reserve](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source62_20261230/U10/u10-actual-clipped-strong-fine-seed-row-thermal-mark-output-absorbed-by-weighted-owner-reserve-dec30.md).
[Strong plaquettes](strong.md) derives the third estimate
under the original integrated and marked primitives by
using the next fine seed list. The two square tests
require full coverage of their inserted sources, with
genuine supports and their normalizing denominator.
In particular a fixed-plateau estimate must also hold at
every relevant transition to give the version here.

[Thermal](thermal.md) proves a sufficient pair of bounds
conditional on the specified integrated, signed-source
and schedule estimates. Its first inequality in (28)
uses one nonnegative cost. In each channel the full
clipped action dominates the sum of the weak cost and
$b_f$ times the large-chord cost by
[`chord_price`](TransportRow.lean). Use the least $b_f$
at that level. The average does not dilute the price
of a large plaquette since each rotated channel includes
that physical face once in a buffered box. Taking
$c_j=(9/10)\min b_f$ and $K_j=16/\min b_f$ proves
the two current tests at the same inverse coupling.
This argument applies to a finite read box with a
suitable buffer. Alternatively require just the full
clipped cost to be at most 16.

## Simultaneous success

By Markov's inequality the first two tests, at the
threshold 16, and the third at $K_j$, each have failure
probability at most

$$
 \exp\{-(72/5-o(1))\beta_j\}.                         \tag{21}
$$

The noise bound in [Transports §3](transports.md)
gives the same estimate on every required cube. Use the
true inverse coupling of the noise draw, asymptotic to
the adjacent ones, and fix $B$ so that
$\theta_{\rm noise}\kappa B/2>72/5$ with
$0<\theta_{\rm noise}<1$. The number of bonds there is
$o(\beta_j)$, and the noise bound holds uniformly under
the law of the earlier steps. Thus no hypothesis on a
new normalized noise mark is needed.

Assume the stated uniform running law
$\beta_j/\log(1/a_j)\to3/\pi^2$ and a minimum block
ratio three. There are at most $C(d/a_j)^4$ tests of
each type at level $j$, charging a noise test to its
output mesh. For any fixed

$$
 0<\sigma<\frac{216}{5\pi^2}-4
$$

the probability of a failure at level $j$ is at most
$C_d a_j^\sigma$, for all sufficiently late $j$. There
is room, for example, for $\sigma=1/4$. There is also
room in the deterministic budget, since
$16<9\pi^2/5$. The two strict margins serve different
purposes. For a fully specified version let
$x=\log(1/a_j)$ in [the rate check](TransportRate.lean).
Require inverse coupling at least $(3/10)x$ and log
moment at most $x/20$. Indeed
$(72/5)(3/10)-1/20=4.27>4+1/4$.
This $x$ is used only to pay for the count, and need
not equal the parameter $x_j$ of the action estimates.

Summing from $s$ to $N$ gives at most
$C_d a_s^\sigma/(1-3^{-\sigma})$. Fix **one** sufficiently
late $s$ making this at most $1/2$ and satisfying the
deterministic requirements. The success probability
is at least $1/2$, uniformly in $N\ge s$. This argument
does not assume independence of the overlapping tests
or between levels. It uses neither a variance-weighted
tail nor probabilities of agreement with another mass.

## Return to the physical mass

By [(20)](application.md) the bare index then belongs
with probability at least $1/2$ to
$S=\{-J,\ldots,J\}$, where
$J=\lceil4C_A(d/w_s)^4\rceil$ or a fixed upper bound on
this number. Normalization of the subsequent kernels
makes this an assertion for the original $\pi_M$.
Write $L=2J+1$, fix $q=1/(8L)$, choose an integer
$n>8L$ and set $\tau=\pi/(2n)$. Then
$L(q+1/n)<1/2$.

Assume the genuine signed estimates in the
[one-probe criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/criterion.md):
the two-sided phase samples at $k\tau$, $1\le k<n$,
at $M$ with tolerance $D=O(1)$, and the four real rays
at $m$ with tolerance $E=O(u)$, where
$u=(m/M)^2$. Use the **same** extracted quadratic at
both radii, scaled by $u$ in the second test. These
additional inputs concern the unmarked original
partition. See [Disk](disk.md) for the application
across changes of ratio. There is no analytic
continuation of a probability of good histories.

Choose a fixed $K\ge (D-\log q)/(1-\cos(2\tau))$,
$K\ge0$. For all late cutoffs $4uK+4E\le1/2$. Apply
[`probe_window`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/WardImbalanceWindow.lean).
For $h_*=\log((1+\sqrt5)/2)$ it gives

$$
 h_*^2\,\mathbb E_{\pi_m}\nu_N^2
       \le64(uK+E)=O((\beta_N\rho_N)^2).                \tag{22}
$$

In particular $a_N^2\mathbb E_{\pi_m}\nu_N^2/(2m^2)
=O(\beta_N^2)$. This pays the global index contribution
under the stated conditions. The corresponding weighted
moment follows from the same hypothesis by the tail
theorem in the one-probe argument. The
[combined statement](TransportConclusion.lean)
also gives convergence of the event probability
$\pi_m(\nu_N\ne0)$ to zero under these conditions.
[Sectors](sectors.md) bounds the individual pure
coefficients and the tail at every integer threshold
using a further fixed pair at the probe and a moving
pair at each smaller mass. These conclusions concern
the signed imbalance. Balanced near-zero modes and
pointwise fermion inverse bounds require other estimates.

One can replace the three exponential estimates by any
simultaneous probability bound giving fixed positive
success, with the corresponding choices of $q,n$. In
particular, the quantitative Markov argument is a
sufficient condition. The geometric argument handles
arbitrarily many clipped plaquettes and failures of
admission **within** its local budgets. The remaining physical
input is to establish the simultaneous estimates
used in [Thermal](thermal.md) and in the signed tests
for the selected family.
