# Review of the thermal flow and the two-subtraction probability

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1 at C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input **69ede0f86d4eaa9cc1ea3e737c133e47cab07399**, with main
through **7ef0ee900968475625861842939283c2f11bac5a**.
I record the separate read-only internal Codex GPT-6 Luna
AI reviews. Each used the stated analytic inputs. No external
human refereeing or formal verification is claimed.

## 1. Technical reviews

| Reviewer | Accepted commit | Scope |
|---|---|---|
| /root/smoothing_foundations24 | 636994da42e8278d393d033c8a33c112903bd9dd | [Target](overlap_thermal_flow_target_dec24.md) and [flow](overlap_thermal_flow_heat_dec24.md). Gauge sign, heat estimates, semigroup derivative and conditional count implication |
| /root/band_technical24 | b918df3569135e3b047871237b2fdbc6ffbcfa49 | [Band](overlap_thermal_flow_bands_dec24.md). Dyadic chains, complex sign contour, six resolvents and seven factors after differentiation |
| /root/comparison_technical24 | 580b2b49fc51ced27ce720e079933a0a84b82285 | [Comparison](overlap_thermal_flow_comparison_dec24.md). Both physical masses, floor, original denominator and the endpoint remainder |

The flow review identified the separation of the polynomial
heights and the physical masses. Comparison (1) retains the
polynomial height in an auxiliary law and exposes its event
probability. It does not apply the endpoint estimate at either
exponential height. The two signs in band (2) are independently
chosen. The checker was added after the analytic reviews.

## 2. Replay

At **65baac6bbd738bc20849a6b04aa61329a95f39ca** I ran
`python3 -I -B -W error` on each file from this directory with
Python 3.13.2 and SymPy 1.14.0.

| File | Passing finite checks |
|---|---:|
| [check_overlap_path_frames_dec20.py](check_overlap_path_frames_dec20.py) | 285,008 |
| [check_overlap_path_form_dec20.py](check_overlap_path_form_dec20.py) | 11,268 |
| [check_overlap_path_floor_dec20.py](check_overlap_path_floor_dec20.py) | 18,471 |
| [check_overlap_thermal_density_dec24.py](check_overlap_thermal_density_dec24.py) | 9,196 |
| [check_overlap_thermal_descent_dec24.py](check_overlap_thermal_descent_dec24.py) | 19,440 |
| [check_overlap_thermal_probe_dec24.py](check_overlap_thermal_probe_dec24.py) | 42,653 |
| [check_overlap_thermal_flow_dec24.py](check_overlap_thermal_flow_dec24.py) | 190,430 |

The new checker tests the discrete curl and heat symbols, moving
frame, axial means, ordered derivative, chain identity, mass
inequalities and powers. The counts certify only those finite
tests. The uniform analytic estimates require the written proofs.

## 3. Scope and correction

At **6d457f7577f31f23aea74408f8372b7f100e7baf** the separate
scope reviewer /root/flow_scope24 accepted the bounded research
claims and replayed the checker. The reviewer identified a redundant
equality in the four-factor test. At
**65baac6bbd738bc20849a6b04aa61329a95f39ca** the same reviewer
verified the replacement with 126 ordered rational matrix bounds
and reran all 190,430 checks. The proof notes are unchanged.

[Physical means §3](../../milestones/spectral_sources_1_11.md)
still requires the full ordinary surplus estimate on the prescribed
paths and resolutions with the original normalization. The tilted
probability in comparison (1) remains unbounded at the required
accuracy. Issue 305 remains open. C14.1 remains partial and
map 1.11.0 is unchanged.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
