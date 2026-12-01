# Closure Dependency Table, Two-Cutoff Cauchy Comparison, and Budget Gate (`#180`)

- **Issue:** [#180](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/180) (`#149`, `#150`, `#151`, `#153`).
- **Human operator:** Li Botao (`lbotao399-stack`).
- **AI author:** Google Antigravity (`Gemini`).
- **Separate reviewer:** Distinct internal AI review subagent (`independent_review.md`).

## Contents (First Deliverable of `#180`)

1. [single_step_and_two_cutoff_closure.md](single_step_and_two_cutoff_closure.md) —
   - **Section 1:** One-page single-step closure dependency table on one fixed Wilson–Majorana regulator, thermal boundary prescription, physical normalization, and inductive domain $\mathcal{D}_k$, strictly classifying every link as `已证 (Proved)` / `有限证书 (Finite Cert Only)` / `未证 (Open)`.
   - **Section 2:** First exact endpoint-normalized adjacent-cutoff comparison formula $S_{N+1}(f) - S_N(f) = \Delta_N^{\mathrm{tune}}(f) + \Delta_N^{\mathrm{bulk}}(f) + \Delta_N^{\mathrm{src/contact}}(f)$ for a continuum-normalized gauge-invariant smooth smeared two-point function (extracting scalar source cumulants via a fixed bounded projection and applying the endpoint-frozen linear functional $\mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}$ to raw unnormalized increments so intermediate hybrid denominators are never divided by, yielding exact $c_p^{-3}$ physical-endpoint sensitivity in $\Delta_N^{\mathrm{tune}}/\Delta_N^{\mathrm{bulk}}$ vs $c_p^{-2}$ in $\Delta_N^{\mathrm{src/contact}}$ for $c_p := \min(1,\inf_{N\ge N_0}|Z_{\mathrm{red},N}^{(0)}|) \in (0,1]$), naming the **exact first missing cutoff-uniform estimate** (`#142` + `#138` $\to$ `#149` localized conditional-measure fermion gap & misaligned-polymer bound, plus `#121`/`#153` uniform signed level-$0$ denominator floor $c_p > 0$).
   - **Section 3:** Machine-checkable numerical budget-gate & stopping-rule specification.
2. [verify_closure_and_budget_gate.py](verify_closure_and_budget_gate.py) — Zero-float (`Fraction`, standard library only) verifier checking source pins, `NC1` ($2\times 2$ cross-feedback non-contraction), `NC2` (decaying signed denominator divergence despite $3^{-k}$ numerator/denominator convergence), `NC3` (rejection of invalid/diagnostic budget receipts), and `--check-budget <receipt.json>`.
3. [budget_gate_example.json](budget_gate_example.json) — Validated example receipt for the `N=36` weak-coupling reference certificate (demonstrating why precision refinement halts at `N=36`).
4. [exact_certificate.json](exact_certificate.json) & [source_registry.json](source_registry.json) & [independent_review.md](independent_review.md).

```sh
python3 -I -B n1/research/closure_gate_20261128/verify_closure_and_budget_gate.py --check
python3 -I -B n1/research/closure_gate_20261128/verify_closure_and_budget_gate.py --check-budget n1/research/closure_gate_20261128/budget_gate_example.json
```
