# Vacuum-Subtracted Complete Mass Response, Coarse-Volume Pressure Floor, and Same-History Paired-Source Comparison (`november_vacuum_subtracted_mass_response_20261201`)

## Packet Overview & Governance

- **Packet Directory**: `n1/research/november_vacuum_subtracted_mass_response_20261201/`
- **Coordinating Issues**: Issue `#150` (`cliff40-16`, `B08` physical mass/Ward response) and Issue `#270` (`[MAIN-NOV-TRANSFER-README]`, `## Next construction step`), serving `[MAIN-NOVEMBER-PRIORITY]` Workstreams 1 and 3 (`Critical mass and physical normalization` and `Physical sources and signed normalization`)
- **Primary Milestone Gates**: `B08`, `C16`, `C14`, `C18` (interfacing downstream `B09`, `D02`, `D07` in `[MAIN-MILESTONE-CATALOG]`)
- **Active Route**: `wilson_majorana` (untwisted 4D $SU(2)$ adjoint Majorana Wilson fermion + canonical Wilson plaquette action, ratio-$3$ centered blocking, $4 \mid c$, antiperiodic temporal / periodic spatial fermion BCs)
- **Human Operator**: `Li Botao`
- **AI System**: `Google Antigravity (Gemini)`
- **Branch**: `work/150-november-vacuum-subtracted-mass-response`
- **Base Commit SHA**: `2bc49aaff6fcbe8e9540c05a3938772989327073` (`origin/main`)
- **Score & Non-Claim Policy (`[MAIN-AGENTS-POLICY]`, `[MAIN-MILESTONE-LEDGER]`)**:
  - `score_change_requested = false` (`25/40`, `26/40`, `40/40` unchanged).
  - `d_e_f_or_continuum_claimed = false` (no claim on `D01`--`D12`, `E01`--`E16`, `F01`--`F10`, or 4D continuum existence).
  - `open_pr_premises_promoted_to_main = false`: all `6` companion unmerged PR references (`#268`, `#275`, `#278`, `#279`, `#280`, `#281`) are quarantined under `"ref_status": "open_pr_not_merged_premise"` in `source_registry.json` and `VacuumSubtractedMassResponse.lean` (`Theorem 21`).
  - `n1/research/november_majorana_transfer_20261201/` (merged scope of `#270`) is untouched. Independent adversarial scope review (`scope_review.md`) is pre-allowed in `OPTIONAL_REVIEW_FILES` for a distinct reviewer model.

---

## Deliverables Manifest (6 Files, 100% 7-Bit ASCII)

| File | Role & Exact Verification Summary |
| :--- | :--- |
| `README.md` | Packet overview, theorem summary, non-claims, open-PR quarantine, and standalone reproduction commands. |
| `vacuum_subtracted_mass_response.md` | Complete mathematical proofs of **Theorems 1, 2, and 3**, negative controls `NC1`--`NC4`, remaining unconditional suppliers, and `1`-to-`1` cross-reference of all `52` entries in `source_registry.json`. |
| `VacuumSubtractedMassResponse.lean` | Self-contained `Lean 4.19.0` (`--trust=0`, zero Mathlib, `0` `sorry`, `0` custom axioms) formalization proving **`21` public theorems** with `#print axioms` on every public theorem (`propext`, `Classical.choice`, `Quot.sound` only). |
| `verify_vacuum_subtracted_mass_response.py` | `100%` exact `int` + `fractions.Fraction` (`0` floats, AST zero-float & packet-wide 7-bit ASCII self-audit) verification suite passing **`76` assertions** standalone (`77` with explicit `--source-cache`, `0` failures) across `7` suites, including an exact multi-shell (`N_RG = 1..5`) 8-Grassmann + 2-state gauge polynomial RG run down to a negative Ward root $x_* = -1/8 < 0$, Berezin-paired complementary-blade density bounds, and negative controls `NC1`--`NC4`. |
| `source_registry.json` | Machine-verified `52`-entry source registry (`25` `main` @ `2bc49aaf`, `21` `pinned_november_upstream` @ `53f81caf` / `986dd35e` with `13` `main`-manifest-backed and `8` external-cache-backed entries, and `6` `open_pr_not_merged_premise`), cited `1`-to-`1` in `vacuum_subtracted_mass_response.md`. |
| `scope_review.md` | 2-round independent adversarial mathematical, Lean, provenance, and governance review (`ACCEPT`). |

---

## Scientific Summary: Discharging the Conditional "Next Construction Step" of `#270`

This packet conditionally discharges the exact analytical obligations isolated in `[MAIN-NOV-TRANSFER-README]` (`L102-106`) and `[MAIN-NOV-CRITICAL-PRESSURE]` (`Sec. 5, Eqs. (20)-(24)`), bridged with `[MAIN-NOV-GRADED-PAIR]`, `[MAIN-CLIFF40-16-README]`, and `[MAIN-CLIFF40-18-TERMINAL-NORM]`:

1. **Theorem 1 (Implicit-Function Sensitivity & Exact Fine-Volume Cancellation, `Sec. 1`)**:
   - Under conditional `C^1` / Cauchy-holomorphic contraction $\|D_p \mathcal{T}_{N_{\mathrm{RG}}}\|_{\mathcal{U}} \le Q \le 1/4$ (`(H-Shoot-C1)`), proves $N_{\mathrm{RG}}$-uniform trajectory tangent bounds $\|\partial_x p^*(x)\|_{\mathcal{U}} \le (1 - Q)^{-1}\|\partial_x \mathcal{E}_{\mathrm{IR}}(x)\|_{\mathcal{U}} \le \frac{8}{3 r_\mu}$ and the sharper upward mass-tangent decomposition $|\partial_x \mu^*_s(x)| \le C_\mu'(5/12)^s + \frac{12}{7} C_{\mathrm{fb}} \hat{b}_1^{-1}$ distinguishing direct $A_{0:s}^{-1} \le (5/12)^s$ decay from indirect $(\partial_x b^*_t, \partial_x z^*_t)$ feedback.
   - Defines the specified accumulated vacuum & Berezin-Gaussian scalar $Y_{N_{\mathrm{RG}}, c}(x) := \operatorname{Pf}(C_0)\,Y^+_{N_{\mathrm{RG}}, c}(x) = \operatorname{Pf}(C_{N_{\mathrm{RG}}})\,\mathrm{e}^{6 V_{N_{\mathrm{RG}}} z^*_{N_{\mathrm{RG}}}(x)}\prod_{s=1}^{N_{\mathrm{RG}}} \mathrm{e}^{-\Delta E_{0,s}(p^*(x)) V_s}$ (`(H-Step-Vac)`, from the inverse-power Berezinian of $\lambda = \mathrm{e}^{-z^*_{N_{\mathrm{RG}}}(x)/2}\psi_{N_{\mathrm{RG}}}$ on $12 V_{N_{\mathrm{RG}}}$ Grassmann modes) and proves $Z_{N_{\mathrm{RG}}, c}(x)/Y_{N_{\mathrm{RG}}, c}(x) \equiv Z_{\mathrm{red},0}(x; c)$ with **exact cancellation of $+6 V_{N_{\mathrm{RG}}}\partial_x z^*_{N_{\mathrm{RG}}}(x)$ and every fine-volume shell derivative** (`Eq. (1.8)`), refuting unsubtracted $81^{N_{\mathrm{RG}}} c^4$ blowup (`NC1`) and frozen-trajectory chain-rule omission (`NC2`).
2. **Theorem 2 (Coarse-Volume Mass Response on $x_* < 0$, Berezin-Paired Full Density Norm, & `Eqs. (21)-(24)`, `Sec. 2`)**:
   - Under terminal coarse regularity `(H-Term-Reg)` on $I_* = [\min(0, x_*), \max(0, x_*)]$ (explicitly covering **negative** physical SUSY Ward roots $x_* < 0$ in both $c$-uniform Regime `2A-i` on an $x$-independent positive-measure collar $\mathcal{G}_0$ and fixed-$c$ inverse-free minor screen Regime `2A-ii`), proves $|\int_0^{x_*} (\partial_x Z_i/Z_i - \partial_x Y_i/Y_i)\,\mathrm{d}x| \le |x_*|\kappa_{\mathrm{resp}} c^4 = A_{\mathrm{resp}} c^4$ (`Eq. (21a)`) and $|Z_i(x_*)/Y_i(x_*)| \le \int \|\operatorname{density}_i(U_0; x_*)/Y_i(x_*)\|_{\mathrm{Ber}, h_0, r_{\mathrm{src},0}}\mathrm{d}U_0 \le U_i$ (`Eq. (21b)`, with complementary-blade factor $h_0^{-12 c^4}$).
   - Derives the real-axis fixed-root pressure floor $Z_i(x_*)/Y_i(x_*) \ge U_i \mathrm{e}^{-2 A c^4}$, exact $U_i$ cancellation in $\operatorname{Stated}(X_i) \le \mathrm{e}^{2 A c^4} = \operatorname{Globe.expo}(-2A, c)$, and local `Tide.fresh` bound $\mathrm{e}^{2 A (2r + 1120)^4} w$ at $J.J = 4$ (`Eqs. (22)-(24)`) without any complex-disk zero-free hypothesis.
3. **Theorem 3 (Same-History Reflection Positivity & Volume-Free Both-Parity Pair Transfer, `Sec. 3`)**:
   - At the single Ward root $x_*$ (avoiding `[UPSTREAM-QCD-PRESSURE-RUNS]` existential $[1/2, 1]$ selection and per-observable retuning, `NC3`), combines ratio-$3$ positive-slab reflection positivity (`Posy` / `duo_positive` in `[UPSTREAM-CHIRAL-LEGION]`) and conditional 4-axis reflection `(H-Refl-4D)` with unit-modulus odd phase $\omega_{\mathrm{odd}} \in \{1, \mathrm{i}\}$ (`[UPSTREAM-CHIRAL-SMOKESTACK]`, `[UPSTREAM-CHIRAL-GCHESS]`, `[MAIN-NOV-GRADED-PAIR]`) with the nonlinear supremum bootstrap $S_0^2 \le \max\{U_{\mathrm{pair}}^2, U_{\mathrm{pair}} S_0\} \implies S_0 \le U_{\mathrm{pair}}$ and `awaken` transfer (`[UPSTREAM-CHIRAL-WAKE]`, `[UPSTREAM-CHIRAL-BRIDGE]`), while retaining coincident $x = y$ odd Schur contacts (`NC4`).

---

## Standalone Verification Commands

1. **Lean `4.19.0` `--trust=0` kernel verification** (`0` `sorry`, `0` custom axioms, `21` public theorems):
   ```sh
   ~/.elan/bin/lean -t 0 n1/research/november_vacuum_subtracted_mass_response_20261201/VacuumSubtractedMassResponse.lean
   ```
2. **Zero-float exact rational/integer Python audit** (from `/tmp` with isolated flags, `0` `.pyc` artifacts; optionally pass `--source-cache "$NOVEMBER_UPSTREAM_CACHE"` to also verify the `8` external-cache-only upstream files in addition to the `13` `main`-manifest-backed upstream blobs):
   ```sh
   REPO_ROOT="$(git rev-parse --show-toplevel)"
   (cd /tmp && python3 -I -B "$REPO_ROOT/n1/research/november_vacuum_subtracted_mass_response_20261201/verify_vacuum_subtracted_mass_response.py" --json)
   ```
