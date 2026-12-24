# Technical review of the occupied integration and ultraviolet fit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C16, inputs to C14.2,
C17 and C18. Operator Li Botao. Author and recorder OpenAI Codex
GPT-6 /root. Inputs **16b2975e30af2807219161300996293a8822fbd7**
and **09a1c7468b85563ad17171bf6ee42b0024df58bc**.
24 December 2026 UTC.

## 1. Signed decisions

OpenAI Codex GPT-6 /root/heat_audit under Li Botao, distinct
internal AI technical reviewer, returned **PASS** for the bounded
claims below. Same model family. The decisions are recorded by
the author. No human refereeing or formal verification. The
revision column identifies the reviewed branch history up to
**af58aa9fc6379e3c7c608f089aedbfc216a1d755**. The blob column
identifies the precise material independently of integration.

| Proof or replay | Revision | Git blob |
|---|---|---|
| [words](overlap_occupied_words_dec24.md) | 1ccd54e | 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 |
| [chain](overlap_occupied_chain_dec24.md) | 1ccd54e | c9c0d637e7553f0a75746d932f12cff6a0d4211e |
| [determinant](overlap_occupied_determinant_dec24.md) | 1ccd54e | 99ccc444c8cc938df7160bc6f07061d8c77ef898 |
| [bands](overlap_occupied_bands_dec24.md) | 1ccd54e | f7332454fb005e30cec2a97a8cb97eaced2631b5 |
| [ends](overlap_occupied_ends_dec24.md) | 1ccd54e | 3c27ff60b3809220492baf75556549295d15ff1b |
| [cancellation](overlap_occupied_cancellation_dec24.md) | 1ccd54e | cd213eb2739fe44ee330d8cffb65d7b236714e6c |
| [curvature](overlap_occupied_curvature_dec24.md) | 1ccd54e | c538a7143c6f641ae5ad171ee5424b01d4a746b8 |
| [rotation](overlap_occupied_rotation_dec24.md) | 1ccd54e | 9b74dea22bc3b6cf0aa8807c834afbf127780494 |
| [check words](check_overlap_occupied_words_dec24.py) | 1ccd54e | 8ba8f1d3e7b93960e147d2a84dfd42fb059f96a6 |
| [regions](overlap_occupied_regions_dec24.md) | 68a3c6d | 12b8fbc35cb90ba60fa0fa61975948fdc33c61af |
| [check regions](check_overlap_occupied_regions_dec24.py) | 68a3c6d | a86abf0a51c282192ba67620d559256447dfa35d |
| [stationary](overlap_occupied_stationary_dec24.md) | cf48e99 | be6db9289afcec35ad04616a858153b785a437dd |
| [screening](overlap_occupied_screening_dec24.md) | 914a8a7 | 31a8c82d9ff8e6e20d903d7e37b856edc8a633ee |
| [repair](overlap_occupied_repair_dec24.md) | 6008fb3 | 675aca93ccc4f06c717cfcd21657901feff34368 |
| [startup](overlap_occupied_startup_dec24.md) | 6008fb3 | 71c4234fcddd2237c65bbe7ace0651e1700e4e4d |
| [integrand](overlap_occupied_integrand_dec24.md) | 8f15c87 | 2d7533f6e81eb64d8a9b608248764072445d4367 |
| [mixed](overlap_occupied_mixed_dec24.md) | 6e764a3 | 0acf56e684731b3bb5b6cabfb00e02c4c1bd8326 |
| [check stationary](check_overlap_occupied_stationary_dec24.py) | 6e764a3 | f49d61f92425a1e9d6a3834f953693956b42b3f9 |
| [components](overlap_occupied_components_dec24.md) | fa2b833 | 78e89b5f5123d3c7a9104642d7f2c4751a5217e4 |
| [generated](overlap_occupied_generated_dec24.md) | 387d15c | a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb |
| [inherited](overlap_occupied_inherited_dec24.md) | b934cf1 | 69098102f891afa35f8f070a4ebdbe44ab4218f6 |
| [lifts](overlap_occupied_lifts_dec24.md) | 21fb5b7 | fe1f110e8e3131c4253062172201c54d73afc2d4 |
| [wave](overlap_occupied_wave_dec24.md) | 726182a | 98e52052436fd601bd05b5449c38bdfced0c89c0 |
| [reset](overlap_occupied_reset_dec24.md) | afd7d4a | 24c9d1a2838b102f244d857bf10b0a29ab61f043 |
| [trajectory](overlap_occupied_trajectory_dec24.md) | 197def7 | 5f208e92b983b69cf47b0350422603630820808c |
| [running](overlap_occupied_running_dec24.md) | d9c1d12 | 52565373e8e22a80c3396679b6485691534042a8 |
| [check fit](check_overlap_occupied_fit_dec24.py) | af58aa9 | 0f88d4ad2d45101a25ee68631e2da4a36f7c0651 |

The author subsequently distinguished the fixed $n_0$ from the
actual $n_s(i)$ throughout trajectory at
**b608fc74ed9ce49dce0ecec5a9237f1897f5fac2**, blob
**861e6c03a5bd8857304e336f339076d1115f7b58**, at the scope
reviewer's suggestion. The physical momenta are unchanged.

## 2. Geometry, the full polynomial and the two scalar rows

The technical reviewer checked the paired orientation including
changed rank, the original and carried source phases, the mixed
contacts, the complementary minors, both Gram gaps, the graph and
open ends with both moments, the Wilson spectral bound $169$ and
the curvature and derivative costs. Positivity of the comparison
determinant uses the stated real quaternionic data. The rotation
argument needs the cap on both projections. Selection halos, both
slot assignments and even component factorization were checked
before the gauge integration.

Separate checks included 16,896 exterior coordinates, 30 determinant
and graph cases, 1,650 Wick words, 25 rank changes, 25 charge
rotations and 304 conjugations. The regions replay was supplemented
by 72 rational Wick families, 1,848 signed orders and 10 matching
majorants. The reviewer verified the [November source](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
against its published SHA-256 manifest.

For stationary and screening the checks included the first
Ward variation, the half weight in the projection response,
the fourth-order phase weights, color trace $8$, angular
factor $2/3$, principal and other aliases, the summable
thermal error and drift $9\ell/11$. The gauge row uses the
period limit. The exponentially small difference at a finite
period is separately retained. The mixed negative covariance
restores the true stationary quadratic displacement. The
self-contraction includes the four-letter part. The checker
includes fifteen rejections of an omitted mixed covariance.

## 3. Gauge integration, renormalization and tuning

The startup check included vertex intersections, flag halos,
the $-3S_y^2m/64$ upper bound for the assigned marks,
support and rank changes and holomorphy at fixed tests.
The integrand check separated the gauge and comparison trees,
verified the frame change and signs, and retained the full
gauge integral before summation. The reviewer checked the
real chart with joint complex Gaussian covariance $yC/\beta$
and marginal modulus bound $\exp(9d/(1+\log y)^{60})$,
the one occurrence of each ratio, shared tail events,
differentiable regular terms and value bounds on the flagged
branches. The generated bound uses the common tag covariance,
spin path signs and inactive completions. The inherited bound
uses all the short zeros, fine guards, shape averaging and
aligned two-leg cancellation through the stated derivative
order.

The symmetry review checked the centered generator on
extended path arguments and the lifted spin character.
The wave test uses the full free transported graph on the
thermal mesh and keeps both endpoint placements. The
reviewer checked the fit contraction, short and long
compensation, failed-test terms, gauge shifts in the
exponent, Haar count and admission to the adjacent step.
The trajectory check included the microscopic constant,
line reading, the complex simultaneous fit, terminal
sensitivity, real-target exceptional set and the separated
Ward zero. It provides no uniform conditioning of the
Ward determinant.

For running, the reviewer checked November Theorems 8.1,
9.1, Lemma 9.5 and pp. 991–994, the restricted determinant
comparison, principal factor $L^4L^{-2}L^{-2}=1$,
angular coefficient $-11/12$ and both surviving gauge
endpoints. The shifted sum bound uses
$\sqrt{1+m}+2m\le4m$ for $m\ge1$. Thus the error for the
coefficient $22/3-4/3=6$ is bounded by
$$
 \frac{2\pi^2}{\log L}
  \left(\frac{2C_g+Z_L}{m}+\frac{4C_{L,h}}{S_{x_m}}\right)
$$
uniformly in the initial level, period and available depth.

## 4. Finite replays

From this directory run each file below with
`python3 -I -B -W error`. The author used Python 3.14.3
and SymPy 1.14.0 on the reviewed tree.

| File | Checks passed |
|---|---:|
| check_overlap_occupied_words_dec24.py | 70784 |
| check_overlap_occupied_regions_dec24.py | 190236 |
| check_overlap_occupied_stationary_dec24.py | 293 |
| check_overlap_occupied_fit_dec24.py | 1755 |
| check_overlap_zero_transfer_dec24.py | 151199 |
| check_overlap_compensated_low_band_dec24.py | 447 |
| check_overlap_joint_dec24.py | 37207 |
| check_overlap_thermal_probe_dec24.py | 42653 |
| check_overlap_massless_dec23.py | 28211 |

The technical reviewer independently ran the pinned fit program
on Python 3.13.2 and SymPy 1.14.0 and rechecked all 406 negative
controls for nonzero differences. It checks signed wave and
compression derivatives, reflected edges, clovers, thermal ties,
mask arithmetic, squared marginal normalizations with leading
minors $5,19,108$, and the linear recursion at depths one to
eight. The analytic estimates and nonlinear convergence depend
on the written arguments. These programs give no bound on an
unrestricted normalized marked integral.

Signed decisions by OpenAI Codex GPT-6 /root/heat_audit,
internal AI reviewer under Li Botao, 24 December 2026 UTC.
Recorded by OpenAI Codex GPT-6 /root under Li Botao.

## 5. Additional technical decision

OpenAI Codex GPT-6 /root/heat_audit under Li Botao, 24 December
2026 UTC, returned **PASS** for the side clarification above
and [the corollary](overlap_occupied_readings_dec24.md) at
**6fd712ac7a4757dfd343041415889c0fe46dc5d3**, blob
**a92a78a081cec9d934485e182e62f6b4763a7286**.
The reviewer checked column order, the negative sign in
stripping the contact, test conjugation, zero displacement
at identity, the empty reading and the measured-tag phase.
The two physical steps require only the lower coupling and
period thresholds at the fixed derivative orders. All 27
revision and blob entries were confirmed, as were the four
finite replays. No claim for a third measured step or a
final ordinary surplus estimate.

Signed decision by OpenAI Codex GPT-6 /root/heat_audit,
internal AI reviewer. Recorded by OpenAI Codex GPT-6 /root
under Li Botao.
