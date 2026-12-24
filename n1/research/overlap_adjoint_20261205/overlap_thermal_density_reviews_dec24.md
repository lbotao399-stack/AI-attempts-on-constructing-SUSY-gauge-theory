# Review of the cubic pressure correction and the low count

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input main **34cafef8b2bebf4468def1b1f4745e7511e48161**.
I record the decisions of distinct internal Codex GPT-6 Luna AI
reviewers below. Each review was local and read-only. The decisions
use the cited analytic inputs. No human or formal review is claimed.

## 1. Analytic decisions

| Reviewer | Commit accepted | Scope |
|---|---|---|
| /root/rectangular_review24 | 9c5f69a987dc0afccdc303acec96537edbf8aba3 | [Selected traces and velocities](overlap_thermal_density_masks_dec24.md), including the small-height correction |
| /root/short_frame_review24 | 783077a7f3dd106d22f4c3e1c0d06cdfade540b0 | [Frame derivatives](overlap_thermal_density_frames_dec24.md) including the moving frame |
| /root/cubic_trace_review24 | 90f35d4d28282c9f8337f424493c45d385eba6d0 | [Cubic trace](overlap_thermal_density_cubic_dec24.md) and divergence cancellation |
| /root/quadratic_link_review24 | 4650b737ffbe3c4c68b9502ac9d4a624aeaa73eb | [Link velocities](overlap_thermal_density_velocity_dec24.md), alignment, telescoping and truncation |
| /root/adaptive_selection24 | 9c5f69a987dc0afccdc303acec96537edbf8aba3 | [Subdivision and selection](overlap_thermal_density_selection_dec24.md) with the stated tilted-event hypothesis |
| /root/full_integral_review24 | 9c5f69a987dc0afccdc303acec96537edbf8aba3 | [Pressure](overlap_thermal_density_pressure_dec24.md), both signs of the tilt, event hypothesis and original normalization |
| /root/spectral_application24 | b2b1930a05cb1a62f3b83ffb2685a1deae55b472 | [Spectral count](overlap_thermal_density_spectrum_dec24.md) and [response](overlap_thermal_density_response_dec24.md) |

For heights below $\beta^{-1}$ the trace comparison in masks (3)
uses monotonicity at $\beta^{-1}$ before integrating over a
logarithmic interval of length $\log 3$. This was added on review.
In response §3 the older stopped entropy proof keeps its own
two-buffer bound at depth $\lceil C_1\beta^{23/16}\rceil$.
The new depth $\lceil C_1\beta^{59/40}\rceil$ belongs to
response (2)–(3). Only (2) is needed for the final moving matrix
in (5). The reviewer checked this distinction.

## 2. Implementation and scope

At **b2b1930a05cb1a62f3b83ffb2685a1deae55b472**
/root/density_check_scope24 accepted the bounded statements
and the checker, with C14.1 remaining partial. Both this reviewer
and /root/spectral_application24 replayed the 9,196 checks.
I ran the following with Python 3.14.3 from this directory
using `python3 -I -B -W error` on each file.

| File | Passing finite checks |
|---|---:|
| [check_overlap_scale_dec22.py](check_overlap_scale_dec22.py) | 71,995 |
| [check_overlap_local_quadratic_dec19.py](check_overlap_local_quadratic_dec19.py) | 2,710 |
| [check_overlap_path_spectrum_dec20.py](check_overlap_path_spectrum_dec20.py) | 7,758 |
| [check_overlap_thermal_probe_dec24.py](check_overlap_thermal_probe_dec24.py) | 42,653 |
| [check_overlap_thermal_descent_dec24.py](check_overlap_thermal_descent_dec24.py) | 19,440 |
| [check_overlap_thermal_density_dec24.py](check_overlap_thermal_density_dec24.py) | 9,196 |

The tests check finite identities and powers only.
Under the [original law](overlap_thermal_density_target_dec24.md)
the pressure error per site is bounded by $C\ell^K\beta^{-9/5}$
for $0\le m\le1$, $\ell=1+\log\beta$. The resulting count
has additive error per site at most $C\ell^{20+K}\beta^{-14/5}$
and includes every zero. The coefficient statement retains
its quartet hypothesis. The moving response uses
$e^{-B\beta}\le m\le e^{-b_0\beta}$ with $B>b_0>0$ fixed.

The [physical mean test (1)](overlap_thermal_density_target_dec24.md)
still requires a stronger count or a direct estimate on
the transported columns. The earlier physical pressure estimate
remains stronger at exponential mass for the vacuum ratio.
Issue 305 remains open. Map 1.11.0 and its grades are unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
