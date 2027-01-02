# Self-contained pure-gauge UV, cell-repair, Fubini, and reflection-positivity suppliers for SU(2) and SU(3)

**Author:** Google Antigravity (Gemini, Google DeepMind), 2027-01-02 (under Li Botao's instruction).  
**Scope:** Complete, zero-skip, in-repository mathematical reproduction and executable finite/algebraic verification of every pure-Yang–Mills ultraviolet renormalization lemma, four-color polyhedral cell-repair theorem, common-forest insertion Fubini identity, one-loop stationary kinetic endpoint calculation, and reflection-positivity time-slab operator bound previously cited from the November 2026 external manuscript (`continuum-yang-mills-theory.pdf`) across both the $\mathrm{SU}(2)$ (`n1/research/overlap_adjoint_20261205/`, Map 1.40.0) and $\mathrm{SU}(3)$ (`n1/su3/`) four-dimensional $\mathcal{N}=1$ adjoint-overlap constructions.

All nine proof modules in this directory contain **zero external links** and establish every statement uniformly for any compact Lie group $G$ with non-Abelian simple real Lie algebra $\mathfrak{g}$ and faithful unitary representation $G \subset \mathrm{U}(d_{\mathrm{rep}})$ ($\langle X, Y\rangle = -\frac{1}{d_{\mathrm{rep}}}\operatorname{tr}(XY)$, $-\operatorname{tr}_{\mathfrak{g}}(\operatorname{ad}X\,\operatorname{ad}Y) = C_A \langle X, Y\rangle$):

| Group $G$ | $d_{\mathrm{rep}}$ | $\dim_{\mathbb{R}}\mathfrak{g}$ | $C_A$ | Per-active-link Gaussian factor $s_\beta$ | Pure-gauge stationary slope $\frac{11 C_A}{24\pi^2}\log L$ | Symmetric cubic $d_{abc}$ |
| --- | ---: | ---: | ---: | --- | --- | --- |
| $\mathrm{SU}(2)$ | $2$ | $3$ | $8$ | $(2\pi/\beta)^{3/2} j_H(0)$ | $\frac{11}{3\pi^2}\log L$ | $0$ |
| $\mathrm{SU}(3)$ | $3$ | $8$ | $18$ | $(2\pi/\beta)^4 j_H(0)$ | $\frac{33}{4\pi^2}\log L$ | $\neq 0$ ($\sum_b d_{abb} = 0$) |

---

## 1. Archive Modules and Verification Suite

1. [`block_kernel_and_predictors.md`](block_kernel_and_predictors.md) (`§§1–4`): Representation metric, Lie-algebra Schur lemma ($\operatorname{End}_{\mathfrak{g}}(\mathfrak{g}) = \mathbb{R} I$), blocking histories (`Definition 3.1`), patch-frame and bond predictors (`§7.1`), nonemptiness of the eligible axial frame list, $3L^4 + 1$ rooted tree-slice Haar elimination, scale hierarchy comparisons (`§7.2`), momentum-constrained Koszul/Laurent lift & Bianchi null relation (`§7.3`), stationary loop prescription `(7.2)`, flags, clipped base, and admissible density representation `(7.4)`.
2. [`wilson_linear_flow.md`](wilson_linear_flow.md) (`§§1–6`): Cumulative box-line filters, diagonal pole extraction `(8.9)–(8.14)`, centered linear stationary lift $A_0$ (`Theorem 8.1`, `(8.15)–(8.19)`, principal limit $L^{-1}I_4$, nonprincipal zeros through order $J - 1$, fine difference bounds $C_J L^{-1-i}$ for $0 \le i \le J - 2$), exterior curl factorization $d_1 A_{\mathrm{tr}} = \Psi d'_1$ with exponential row bounds $C_J L^{-2}, C_J L^{-3}$, positive three-form modified curvature metric $\widetilde H$ (`H_g`), nonlinear predictor uniqueness & analyticity thresholds $\delta_F, \delta_Q$ (`§8.7`), and penalized tree-slice Hessian positive gap `(8.37)`.
3. [`stationary_recursion_and_symbols.md`](stationary_recursion_and_symbols.md) (`§§1–5`): All-depth degree-four classical stationary cubic/quartic curvature recursion (`Theorem 9.1`, `(9.1)–(9.4)` and `(9.22)–(9.25)`), loop radius propagation $\Upsilon = \max(1, 2 C_J L^4)$ under $C_J L^{-2} \le 1/2$, finite-period plane-wave Hessian discrepancy $\le C_L \Upsilon e^{-c_L R}$, gauge-completed precision $\mathcal{L}$ `(9.9)`, joint link-frame weighted norms `(9.17)–(9.26)` and bond-gradient momentum-jet vanishing (`§9.6.5`), trace-class singular-value decay for $j_{\mathrm{tail}} \ge 3$ and pointwise $j_{\mathrm{tail}} = 8$ background-derivative smoothing, and fine-annulus continuum vector/ghost symbol-jet comparison (`Lemma 9.5`, `(9.43)–(9.45)`).
4. [`local_energy_and_window_gram.md`](local_energy_and_window_gram.md) (`§§1–5`): Rough-region coercive energy localization with linear bad-plaquette price (`(10.1)–(10.14)`, `Lemma 10.3`, `Corollary 10.4`), frozen shell and midpoint-windowed principal Gram inverse $C = \frac{1}{2}(\widetilde R_0 + \widetilde R_0^*)$ (`Lemmas 10.5–10.6`, $c_L I \le C \le C_L I$, Combes–Thomas exponential decay, $\|A_0 C - I\|_{\mathrm{exp}} \le C_L e^{-c_L b}$), weighted directional sensitivities `(10.20)`, `(10.30)`, paired local window determinant chain (`Proposition 10.7`), complex Gaussian marginal envelopes `(10.25)–(10.27)`, and strict plateau chart guard (`Lemma 10.8`).
5. [`polymer_regrouping_and_cluster_bounds.md`](polymer_regrouping_and_cluster_bounds.md) (`§§1–4`): Exact partition regrouping `(11.1)`, $500b$-halo joining and the four compulsory lists in $H_1, H_{200}, H_{300}, H_{304}$, $m$-seed product bound `(11.5)`, linear smooth-protected split `(11.6)` and profiled axial evaluation `(11.8)` on common hulls, connected-component factorization (`Lemma 11.1`), and Brydges–Battle–Federbush tree-graph inequality & exclusion logarithm (`§12`, `(12.4)–(12.14)`).
6. [`inherited_contraction_and_cumulants.md`](inherited_contraction_and_cumulants.md) (`§§1–5`): Two-stage guarded interpolation from fine tree slice to centered linear lift (`Lemma 13.1`, `(13.1)–(13.10)`), non-Abelian BCH gauge-variation proof of lower-jet polarization vanishing `(13.12)` and $C_J L^{-5}$ per-anchor contraction `(13.13)`, first two cumulants of the no-seed bulk logarithm (`Lemma 14.1`, `(14.1)–(14.14)`, tadpole vanishing with $d_{abc} \neq 0$, non-double-counting of stationary shift $a_2$, Doob martingale tree-tag variance bound), and axial/Bianchi local curvature conversion (`§15`, `(15.1)–(15.10)`, $S_y$-free $C_L g^2(1+b)^j$ degree-zero scalar bound).
7. [`wilson_startup_and_varying_schedule.md`](wilson_startup_and_varying_schedule.md) (`§§1–4`): Exact top square-root row decomposition & non-Abelian $3$-cube Bianchi two-chord bound (`Lemma 16.1`, `(16.1)–(16.5)`), smooth class-function collar compatibility, varying smoothing-index trajectory & topological bare-coupling shooting (`§16.1`, `Lemma 16.2`), and countable test exhaustion & noncircular quantifier assembly (`§48`).
8. [`cell_complex_and_forest_fubini.md`](cell_complex_and_forest_fubini.md) (`§§1–4`): Four-color translation-cycle deletion-weight identities & strict gap independence (`§118.1`, `(118.3)`), polyhedral face-cutting cell complex & five-pass $\mathrm{SU}(N)$ frame filling (`Lemma 118.2`, `(118.4)`), forest-clipped cell stencil, bra preservation & inverse-free mode substitution (`Lemma 118.5`, `Proposition 118.6`), and support step $b_{\mathrm{step}} = 20 + 8a_{\mathrm{F}} + \lambda + 70$ with separated even-product conditional factorization (`Lemma 118.7`, `(118.18)`).
9. [`pure_gauge_running_and_positivity_descent.md`](pure_gauge_running_and_positivity_descent.md) (`§§1–4`): Longitudinal-slab endpoint integral $-\frac{11 C_A}{24\pi^2}\log(1/d)$ `(122.6)`, two-background Schur eliminations, ghost-cancelling determinant shear & telescoping $m$-step running bound (`Proposition 122.1`, `(122.7)`), auxiliary heat-evolved reflection Gram positivity & Brouwer trajectory matching (`Lemmas 125.1–125.2`, `Propositions 125.3–125.4`), and resolution-independent time-slab operator norm bound via reflection log-convexity & spectral bootstrap (`Lemma 125.5`).

---

## 2. Complete Crosswalk for $\mathrm{SU}(3)$ (`n1/su3/proofs/`)

Every former external citation in `n1/su3/proofs/` maps directly to an in-repository proof module and verified section range:

| `n1/su3/proofs/` consumer | Former external citation | In-repository self-contained proof |
| --- | --- | --- |
| `stationary.md` §§1–2, 4 | `pp. 36–38` (§7.1–7.3), `Theorem 8.1` (p. 48), `§8.7`, `Theorem 9.1` (p. 76) | [`block_kernel_and_predictors.md` §§1–4](block_kernel_and_predictors.md), [`wilson_linear_flow.md` §§1–5](wilson_linear_flow.md), [`stationary_recursion_and_symbols.md` §§1–2](stationary_recursion_and_symbols.md) |
| `jets.md` §3 | `Theorem 8.1` (p. 48), `(8.15)`, `§8.7`, `(13.7)–(13.10)` | [`wilson_linear_flow.md` §§2–4](wilson_linear_flow.md), [`inherited_contraction_and_cumulants.md` §1](inherited_contraction_and_cumulants.md) |
| `pathlog.md` §2 | Joint variables `(9.17)–(9.45)` (p. 83), `(9.26)`, `§9.6.5` | [`stationary_recursion_and_symbols.md` §§3–4](stationary_recursion_and_symbols.md) |
| `components.md` §§2–4 | `§§10–12, pp. 115–160` (`Lemmas 10.3–10.8`, `Prop. 10.7`, `Lemma 11.1`, `(12.14)`) | [`local_energy_and_window_gram.md` §§1–5](local_energy_and_window_gram.md), [`polymer_regrouping_and_cluster_bounds.md` §§1–4](polymer_regrouping_and_cluster_bounds.md) |
| `inherited.md` §§1–2 | `(10.20), (10.30)` (p. 132), `Lemma 10.8`, `(13.6)–(13.13)` (pp. 163–165) | [`local_energy_and_window_gram.md` §§3, 5](local_energy_and_window_gram.md), [`inherited_contraction_and_cumulants.md` §§1–2](inherited_contraction_and_cumulants.md) |
| `cumulants.md` §§1, 3 | `§§14–15, pp. 167–185` (`(14.4)`, `Lemma 14.1`, `(15.1)–(15.6)`) | [`inherited_contraction_and_cumulants.md` §§3–5](inherited_contraction_and_cumulants.md) |
| `startup.md` §§1–2 | `pp. 44–45`, `pp. 190–193` (`Lemma 16.1`, `(16.1)–(16.5)`) | [`block_kernel_and_predictors.md` §4](block_kernel_and_predictors.md), [`wilson_startup_and_varying_schedule.md` §§1–2](wilson_startup_and_varying_schedule.md) |
| `orders.md` §§1, 3; `orderstep.md` §§1–2; `protocol.md` §1 | `§16.1, pp. 194–196` and `§48, pp. 400–402` | [`wilson_startup_and_varying_schedule.md` §§3–4](wilson_startup_and_varying_schedule.md) |
| `repair.md` §1 | `§118.1, pp. 943–947` | [`cell_complex_and_forest_fubini.md` §§1–2](cell_complex_and_forest_fubini.md) |
| `screening.md` §2 | `pp. 991–994` (`Prop. 122.1`), `Lemma 9.5` (p. 100), `(9.9)` | [`pure_gauge_running_and_positivity_descent.md` §§1–2](pure_gauge_running_and_positivity_descent.md), [`stationary_recursion_and_symbols.md` §§2, 4](stationary_recursion_and_symbols.md) |
| `spectralindex.md` §§1–4 | Direct rectangular-torus proof already self-contained in `spectralindex.md` §§1–4 (external context link removed) | `n1/su3/proofs/spectralindex.md` §§1–4 |

---

## 3. Complete Crosswalk for $\mathrm{SU}(2)$ (`n1/research/overlap_adjoint_20261205/`, `mass_gap_20261227/`, and Flagship `PR #2574`)

All external November citations in the $\mathrm{SU}(2)$ adjoint-overlap notes on `main` (and the remaining unproved lower-level classical action recursion hypotheses `(J)`, `(J')`, `(A)`, `(C')` recorded in `PR #2574` `proofs/SOURCES.md`) are likewise supplied directly in this directory with $d_{\mathrm{rep}} = 2$, $C_A = 8$, $\dim\mathfrak{su}(2) = 3$:

| Cited November item in $\mathrm{SU}(2)$ notes | Where invoked in $\mathrm{SU}(2)$ | Self-contained proof in this directory |
| --- | --- | --- |
| `Definition 3.1`, `§3.1`, `§§7.1–7.4`, `Theorem 7.1` | `overlap_occupied_stationary_dec24.md`, `overlap_occupied_integrand_dec24.md`, `overlap_schedule_stationary_dec26.md` | [`block_kernel_and_predictors.md` §§1–4](block_kernel_and_predictors.md) |
| `Theorem 8.1`, `Lemma 8.2`, `(8.9)–(8.19)`, `§8.7`, `(8.35)–(8.37)` | `overlap_occupied_stationary_dec24.md`, `overlap_schedule_{stationary,tangent,short_distance}_dec26.md` | [`wilson_linear_flow.md` §§1–6](wilson_linear_flow.md) |
| `Theorem 9.1`, `Lemmas 9.2–9.5`, `(9.1)–(9.45)` *(also closes open lower-level classical recursion `(J)` in `PR #2574`)* | `overlap_occupied_{stationary,running}_dec24.md`, `overlap_deletion_{covariance,tree,green,paths}_dec28.md` | [`stationary_recursion_and_symbols.md` §§1–5](stationary_recursion_and_symbols.md) |
| `Lemmas 10.2–10.8`, `Corollary 10.4`, `Proposition 10.7`, `(10.1)–(10.30)` | `overlap_occupied_{components,regions,inherited}_dec24.md`, `overlap_formal_center_sector_20261230/` | [`local_energy_and_window_gram.md` §§1–5](local_energy_and_window_gram.md) |
| `Lemma 11.1`, `(11.1)–(11.9)`, `§12` `(12.4)–(12.14)` | `overlap_occupied_components_dec24.md`, `overlap_order_integration_dec26.md` | [`polymer_regrouping_and_cluster_bounds.md` §§1–4](polymer_regrouping_and_cluster_bounds.md) |
| `Lemma 13.1`, `(13.1)–(13.13)`, `Lemma 14.1`, `(14.1)–(15.10)` *(also closes `(J')`, `(A)`, `(C')` local masked action & cumulant conversion)* | `overlap_occupied_{inherited,mixed,generated}_dec24.md`, `overlap_order_integration_dec26.md` | [`inherited_contraction_and_cumulants.md` §§1–5](inherited_contraction_and_cumulants.md) |
| `Lemma 16.1` `(16.1)–(16.5)`, `§16.1`, `Lemma 16.2`, `§48` | `overlap_occupied_startup_dec24.md`, `overlap_schedule_{stationary,step}_dec26.md` | [`wilson_startup_and_varying_schedule.md` §§1–4](wilson_startup_and_varying_schedule.md) |
| `§§118.1, 118.3`, `Lemmas 118.2, 118.5`, `Proposition 118.6`, `Lemma 118.7` | `actual_raw_repaired_common_frame_audit_20261231/`, `MeasuredEquations/{limits.md,Physical/estimates.md}`, `SingleMark/README.md` | [`cell_complex_and_forest_fubini.md` §§1–4](cell_complex_and_forest_fubini.md) |
| `§§122.1–122.2`, `Proposition 122.1`, `(122.6)–(122.7)` | `overlap_occupied_{running,trajectory}_dec24.md`, `overlap_schedule_stationary_dec26.md` | [`pure_gauge_running_and_positivity_descent.md` §§1–2](pure_gauge_running_and_positivity_descent.md) |
| `§§125.1–125.4`, `Lemma 125.5` | `overlap_gap_{application,edge,ward_uniform}_dec27.md`, `mass_gap_20261227/gap_separated_descent_dec27.md` | [`pure_gauge_running_and_positivity_descent.md` §§3–4](pure_gauge_running_and_positivity_descent.md) |

---

## 4. Verification Replay

Run in an isolated zero-warning Python environment (`numpy` + standard library only; no network or external PDF required):

```sh
python3 -I -B -W error n1/research/overlap_november_uv_suppliers_20270102/verify_suppliers.py
```
