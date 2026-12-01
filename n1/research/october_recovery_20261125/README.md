# Recovery of the October Yang–Mills construction and its interface to the Wilson–Majorana measure

Task `october-recovery`, Issue #85, route Wilson–Majorana. Operator lbotao399-stack; host and agents: Claude Code (Anthropic, `claude-fable-5-2`). Source read: `yang-mills-group/YM` at `b379615f559643d30b49fb2e05e1efb83d755fc8`, package `submissions/openai-20261028` (Lean 4, 9,477 modules). Reading only: nothing in that tree was built, run or modified. Pointers `S/…` are relative to `submissions/openai-20261028/submission/`, `R/…` to `submissions/openai-20261028/`. Tags in the digests: FORMAL (Lean statement transcribed), DERIVED (reading of definitions or proof bodies, files named), ASSESSMENT (review group's assessment of 10 November 2026).

No milestone change is requested. Nothing here proves a statement about the Wilson–Majorana measure beyond Proposition P of [ROUTE.md](ROUTE.md) and notes 14–16 at their stated scope.

Route decision, target theorem and work packages: [ROUTE.md](ROUTE.md).

## Files

| File | Content | Pointer check by a separate agent (checked / corrected in place / not found) |
|---|---|---|
| [01_lattice_family.md](01_lattice_family.md) | law, family, schedules $a_N$, $L_p$, couplings, penalty $\kappa$, insertions | 51 / 4 / 0 |
| [02_rg_step.md](02_rg_step.md) | block geometry, frames and tags, kernel, covariance, effective density, one step | 34 / 8 / 0 |
| [03_norms_induction.md](03_norms_induction.md) | norms, constants, inductive hypothesis, one-step statement, closure of constants | 41 / 11 / 0 |
| [04_large_field.md](04_large_field.md) | sector decomposition, large-field suppression, cluster expansion, production of $K_i$ | 45 / 14 / 0 |
| [05_running_coupling.md](05_running_coupling.md) | marginal coupling, one-loop coefficient, shooting, running, calibration | 38 / 16 / 0 |
| [06_observables_uv_limit.md](06_observables_uv_limit.md) | labels, lattice representatives, renormalized insertions, fixed-volume ultraviolet limit | 33 / 10 / 0 |
| [07_infinite_volume.md](07_infinite_volume.md) | reflection positivity, chessboard, transfer bounds, Arzelà–Ascoli | 40 / 8 / 0 |
| [08_reconstruction.md](08_reconstruction.md) | hierarchy, OS space, phase decomposition, Wightman reconstruction, Euclidean invariance | 48 / 10 / 0 |
| [09_stress_trace_nonfree.md](09_stress_trace_nonfree.md) | stress tensor, Ward identity, trace law, excluded free class | 42 / 9 / 0 |
| [10_ope_contacts.md](10_ope_contacts.md) | separated operator product expansion, contact extension | 48 / 11 / 0 |
| [11_usage_spine.md](11_usage_spine.md), [11_usage_spine.json](11_usage_spine.json) | declaration counts per directory, import layers, chain from the headline to the step | — |
| [12_existing_reproduction.md](12_existing_reproduction.md) | reading of the reproduction on `work/27-october-ym-majorana` (PR #53) | — |
| [13_wilson_interface.md](13_wilson_interface.md) | the project's packets C01–C13 as a renormalization-group step; open gates; 25 structural differences | — |
| [14_coupled_shooting.md](14_coupled_shooting.md), [14_coupled_shooting_check.py](14_coupled_shooting_check.py) | $n$-parameter shooting; two-parameter recipe $(\beta,\mu)$ | three AI reviewers (topology, interface, mass), none refuted; corrections in §7 |
| [15_majorana_block.md](15_majorana_block.md), [verify_majorana_block.py](verify_majorana_block.py) | covariant Majorana block map on centred odd blocks; exact identity; gap $\gamma_{L,b}=\min(b,4/(L^3(L^2-1)))$ | not reviewed (review agents stopped by a usage limit); review is part of W2 |
| [16_determinant_in_rep.md](16_determinant_in_rep.md), [16_determinant_in_rep_check.py](16_determinant_in_rep_check.py) | the one-step Majorana determinant against the October density class; status table at the end | not reviewed; review is part of W3 |
| [rows/01_lattice_family_rows.md](rows/01_lattice_family_rows.md), [rows/02_rg_step_rows.md](rows/02_rg_step_rows.md) | classification T/S/F/X of the statements of digests 01, 02 for the Wilson–Majorana law (01: 13/39/17/2; 02: 27/16/21/3); digests 03–10 not classified | not reviewed |
| [scratch_review/](scratch_review/) | independent check scripts of the three reviewers of note 14 | — |

## 1. Chain of the October construction

Group $G$ compact simple, $s_{\mathfrak g}=11C_{\mathfrak g}/(24\pi^2)$ (`S/YM/Gauge/Colors.lean:184`), $\kappa=b>0$ the penalty.

1. Law (`S/YM/Wilson/Law.lean:55-99`): $d\mu_{n,\beta}(U)=Z_{n,\beta}^{-1}e^{-\beta\,\mathrm{energy}(U)}\prod_{\ell}dU_\ell$, product probability Haar.
2. Family (`S/YM/Lattice/Scale.lean:29-115`): block ratios $b_k\ge3$ odd, $D_N=\prod_{k<N}b_k$, $a_N=1/D_N$, $\sigma_N=\log D_N$, side $\ell_{N,p}=L_pD_N$.
3. Block step (`S/YM/RG/Block.lean:39-79,158-163,203`; `S/YM/RG/Push.lean:37`): kernel $K_\beta(U,V)\ge0$, $\int K_\beta(U,V)\,dV=1$; $(\mathrm{push}_\beta f)(V)=\int f(U)K_\beta(U,V)\,dU$; exact gauge and hyperoctahedral covariance (`S/YM/RG/History.lean:118-128`).
4. Effective density (`S/YM/RG/History.lean:165-179`): $\mathrm{Rep}=(\mathrm{path},\mathrm{clip},\mathrm{activities},\mathsf p,\beta,v)$,
$$\mathrm{eval}(U)=\exp\Big(v|\Lambda|-\mathrm{inChannels}_{\beta}(U)-\sum_iE_i(U)\Big)\cdot\mathrm{gas}(K)(U).$$
5. Calendar (`S/YM/RG/History.lean:79-86`): $\hat\beta_m=\bar\beta+s_{\mathfrak g}\sigma_m$, $\hat g_m=\hat\beta_m^{-1/2}$, $M_m=e^{(\log\log\hat\beta_m)^2}$, $t_m=\hat g_mM_m$, $B_m=\lceil(\log\hat\beta_m)^2\rceil$, $\delta_m=\hat g_m^{11/5}$, $w_m=e^{-M_m^{1/5}}$.
6. Hypothesis (`History.Conv`, `:213-218`): bounds of the path data, $\|E\|\le\delta_m$, $\|K\|\le w_m$, $\beta_{N,p}(m)\in[\hat\beta_m/2,2\hat\beta_m]$.
7. Step (`History.Transfer`, `:223-227`): $\mathrm{eval}_m=\mathrm{push}_{\beta(m+1)}\mathrm{eval}_{m+1}$, $|\beta(m+1)-\beta(m)-s_{\mathfrak g}\log b_m|\le\mathrm{drift}_{m+1}$.
8. One-step interface (`S/YM/Shoot/Criteria.lean:97-106`, `Recipe.Issues`): curves of representations over a bare-coupling interval advance from level $m+1$ to $m$; instantiated in `S/YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Mallow/Pediment.lean:33-58`; closure of the constants in `S/YM/AnalyticBridge/VERIFIED_RESET_STEP/Payment.lean:20-35`.
9. Shooting (`S/YM/Shoot/Reach.lean`: `narrow`, `gates`, `steps`, `successful`; `S/YM/Shoot/Race.lean:67-68`): intermediate value theorem in the bare coupling; $\beta_{N,p}(0)=\bar\beta$ (`History.Selected.reaches`, `History.lean:239`); $|\beta_{N,p}(m)-\hat\beta_m|\le\varepsilon\sigma_m$ eventually (`Running`, `:229`).
10. Insertions and the fixed-volume ultraviolet limit (`S/YM/FullVolume/Profiles.lean:42,52`): `FixedBounds` $\wedge$ `Purchased` $\Rightarrow$ `PositionsUV`.
11. Infinite volume (`S/YM/Slice/Reflection.lean:98`; `S/YM/Cells/Certificate.lean:14-24`; `S/YM/Extraction/Center.lean:21,38`; `S/YM/Extraction/Limits.lean:32`): reflection positivity for $\beta\ge0$, chessboard bound, root-test input uniform in the period, `Order.Ordered` $=$ `WilsonFamily.Converges` (`S/PublicWilson.lean:85-90`).
12. Reconstruction, stress tensor, trace law, operator product expansion (`S/HierarchyBridge.lean:79`; `S/YM/TraceExtension/Verse/Cape.lean:77`; `S/ChallengeSpec.lean:70-80,186-188`):
$$\lim_{r\downarrow0}r^8\log^2(1/r)\,S^{\xi_*}_{\Theta,\Theta}\big(-\tfrac r2e_0,\tfrac r2e_0\big)=\frac{3\dim\mathfrak g}{\pi^4}.$$
13. Headline (`S/Construction.lean:15-31`, `YangMills.constructed (g) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b)`).

## 2. Where the pure-gauge measure is used

| Use | Primary locations | Digest sections |
|---|---|---|
| positivity of every effective density; logarithms of pushed densities | `S/YM/Wilson/Law.lean:58-59,76`; `S/YM/RG/Block.lean:158-163`; `S/YM/UVNext/COUPLING_RESET/Reset.lean:50-51,94,99-101`, `Advance.lean:80-81,171` | 02 §9, 04 §11, 05 §9 |
| link variables only; real-valued $E_i$, $K_i$; commuting insertions | `S/YM/RG/History.lean:165-179`; `S/YM/RG/Activities.lean:62-66`; `S/YM/Euclid/Table.lean:71-73` | 03 §10, 06 §7, 08 |
| reflection positivity of a bosonic law | `S/YM/Slice/Reflection.lean:98`; `S/YM/Cells/Cut.lean:116`; `S/YM/Cells/Certificate.lean:14-24` | 07 §10, 08 |
| slope $11C_{\mathfrak g}/(24\pi^2)$ and its sign | `S/YM/Gauge/Colors.lean:184`; `S/YM/RG/History.lean:79,226`; `S/YM/Shoot/Reach.lean:57-90` | 05 §1, §9 |
| one tuned parameter, two scalars $(\beta,v)$ | `S/YM/RG/History.lean:165-171,239`; `S/YM/UVNext/COUPLING_RESET/Reset.lean:13,43-58` | 05 §5, §9 |
| gauge-invariant bosonic observables | `S/ChallengeSpec.lean:15-22`; `S/YM/Source/Local.lean:143,149`; `S/YM/Cells/Cut.lean:110` | 06 §7, 07 §10 |
