# Independent Mathematical and Scope Review of Closure Dependency Table, Two-Cutoff Comparison, and Budget Gate (`Issue #180`)

- **Date:** 28 November 2026 (`America/Los_Angeles`).
- **Task / Issue:** `closure-and-budget-gate`, [Issue #180](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/180) / [PR #182](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/182) (interfacing `#149`, `#150`, `#151`, `#153`).
- **Route:** `wilson_majorana` (`main` base `1393f147044ca7e3357b55e805cbdd4beca172c6`).
- **Human operator:** Li Botao (`lbotao399-stack`).
- **Reviewed author:** Google Antigravity (`Gemini`, main research agent).
- **Reviewer:** Separate internal AI review subagent (Google Antigravity `Gemini`, read-only adversarial mathematical and scope audit subagent). **Explicit disclosure:** This is a distinct-context internal AI mathematical and scope review, **not** external human refereeing and **not** formal Lean proof verification.
- **Reviewed scientific commit:** `48695b5ee2cbacdcc940c4002a62db18c333cbe2` (following Round-1 adversarial `REVISE` on `171eb38f9083784f1c9eac2771b43b2aaa4435ba`, Round-2 audit on `43e17f6da4495fdb2dfa1904a00677b6307eeefc`, and Round-3 refinement incorporating the external hybrid-denominator & Berezin-differential observations recorded on `shaoyang-w2-collar-review` `c0b48817`).
- **Decision:** **`ACCEPT`** at the stated scope (`score_change_requested = false`, zero milestone credit awarded).

---

## 1. Frozen Reviewed Artifacts

All paths below are relative to `n1/research/closure_gate_20261128/` at commit `48695b5ee2cbacdcc940c4002a62db18c333cbe2`:

| File | Bytes | Git Blob SHA-1 | SHA-256 |
|---|---:|---|---|
| [single_step_and_two_cutoff_closure.md](single_step_and_two_cutoff_closure.md) | 23,895 | `068ea569932e0dc09eac7ce286308516d3bfde05` | `f9257c0a2b522c74da1a89bc2947803edb167500a03fd383b543dac8863e32ef` |
| [verify_closure_and_budget_gate.py](verify_closure_and_budget_gate.py) | 18,601 | `0b4bc068efe5c799a13d82fbc60caf2a4d5357f5` | `beba31e9e4e9509781a928d06a800b26cd6093e440e5e0ccc7241bcc1aacd1f8` |
| [budget_gate_example.json](budget_gate_example.json) | 1,157 | `c9df5999d43dc6122de2e34898f6f6fd5eedf480` | `ac5ea339bd240dcd3f31c6e7ff1555b9d425b355940d10694a65b1e8b2fd857c` |
| [exact_certificate.json](exact_certificate.json) | 1,750 | `720f549b58acc6f060643fae31a9562fc6d79118` | `444c9676c7e29f0a922b76818eaf9585b2d6bfaccf616c9614dbb301442e14f6` |
| [source_registry.json](source_registry.json) | 2,038 | `3f60ecea9313ec7d396382835e6c42a679cc10e0` | `0f37583694b4dbcb89279b5beebce3385fbaec3205e3f0c5bc23f20ec738db74` |
| [README.md](README.md) | 2,960 | `002d7ee2bff148cfd812af92bd5b5fb740194f76` | `35070876fd644203e82226ac417860ce8519154782331611debfe4534b5602ee` |

All 5 upstream source pins in [source_registry.json](source_registry.json) (including [catalog.md](../../milestones/catalog.md) at `d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886`) were independently verified against repository history.

---

## 2. Three-Round Adversarial Audit Trail

1. **Round 1 (`REVISE` on `171eb38f9083784f1c9eac2771b43b2aaa4435ba`):** Identified four algebraic/scaling fixes: (i) cubic $c_p^{-3}$ denominator sensitivity in connected two-point differences when $Z$ varies (`\Delta_N^{\mathrm{tune}}`, `\Delta_N^{\mathrm{bulk}}`) vs quadratic $c_p^{-2}$ when $Z$ is fixed (`\Delta_N^{\mathrm{src/contact}}`), with capped $c_p \in (0,1]$; (ii) extraction of $(U,\psi)$-independent scalar source cumulants $s_1 c_{N,1} + s_2 c_{N,2} + s_1 s_2 c_{N,12}$ to prevent $O(3^{4N}/\beta_N)$ one-point UV divergence, plus $\beta_N Z_{F^2}(\beta_N)$ observable normalization (`D01` / `D06-Observables` §3); (iii) exact distinction between the single-step Picard matrix $T = \bigl(\begin{smallmatrix}0 & -\frac{1}{2}c_{12}\\ c_{21} & \frac{3}{4}\end{smallmatrix}\bigr)$ ($\rho(T) \ge 1 \iff -c_{12}c_{21} \ge \frac{1}{2}$ or $c_{12}c_{21} \ge 2$) and the multistep positive majorant $\widehat{T}_+ = \bigl(\begin{smallmatrix}1/2 & \frac{1}{2}|c_{12}|\\ |c_{21}| & 3/4\end{smallmatrix}\bigr)$ ($\det(I - \widehat{T}_+) \le 0 \iff |c_{12}c_{21}| \ge \frac{1}{4}$); and (iv) renaming `"nc2_near_zero_denominator_tenth_step_jump"` ($k=10$) and enforcing `denominator_lower_bound > 0` for all non-diagnostic receipts (`NC3d`).
2. **Round 2 (`43e17f6da4495fdb2dfa1904a00677b6307eeefc`) & Round 3 (`48695b5ee2cbacdcc940c4002a62db18c333cbe2`):** Round 3 further resolved two sharp subtleties noted externally (`shaoyang-w2-collar-review` `c0b48817`): (v) replacing normalized intermediate ratio telescoping by raw quadruple telescoping $\mathcal{R}_{N+1} - \mathcal{R}_N = \Delta\mathcal{R}_N^{\mathrm{tune}} + \Delta\mathcal{R}_N^{\mathrm{bulk}} + \Delta\mathcal{R}_N^{\mathrm{src}}$ composed with the single endpoint-frozen linear functional $\mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}$ so hybrid intermediate denominators are never divided by, plus fixing a canonical bounded linear scalar-extraction projection for $\Delta c_{N,12}(f)$; and (vi) stating the exact `W5` reciprocal Berezin differential convention $\mathrm{d}\chi = (\det\sqrt{3}I)^{-1}\mathrm{d}\chi' = 3^{-6|\Lambda_{k-1}|}\,\mathrm{d}\chi'$ compensating the $3^{+6|\Lambda_{k-1}|}$ top-monomial scaling of $F(\sqrt{3}\chi')$.

All six items are completely and accurately resolved in `48695b5ee2cbacdcc940c4002a62db18c333cbe2`.

---

## 3. Independent Mathematical Verification

### 3.1 Section 1: Single-Step Table `S1`–`S8`, Berezin Scaling, and `NC1-CrossFeedback`
- **Common regulator, Berezin differential & domain discipline:** Rows `S1`–`S8` operate on one fixed compact $\mathrm{SU}(2)$ Wilson–Majorana model on $\Lambda_{N,p} = (\mathbb{Z}/L_p 3^N\mathbb{Z})^4$ with antiperiodic temporal seam, normalized October gauge kernel $K^{\mathrm{g}}_{\beta_k}$, ratio-$3$ centred Majorana kernel $K^{\mathrm{f}}$, and candidate domain $\mathcal{D}_k$. Under $\chi = \sqrt{3}\,\chi'$ on $12|\Lambda_{k-1}|$ generators, substituting $F(\sqrt{3}\chi')$ scales the top Grassmann monomial by $(\sqrt{3})^{12|\Lambda_{k-1}|} = 3^{+6|\Lambda_{k-1}|}$, which is compensated by $\mathrm{d}\chi = 3^{-6|\Lambda_{k-1}|}\,\mathrm{d}\chi'$ (`W5` `odd_ratio_and_complex_tube.md:41–58`; verified across 15 exact rational controls), with the single net step scalar recorded once in $\mathrm{e}^{\mathrm{vac}_{k-1}|\Lambda_{k-1}|}$. Proved results (`S1` conditional on `S3`/`S5`; `S2` on admitted histories), finite-lattice certificates (`#160`, `N=36,42` intervals in `#166`), and open obligations (`S3`–`S8`) are strictly separated.
- **Exact cross-feedback algebra:**
  1. For $T = \bigl(\begin{smallmatrix}0 & -\frac{1}{2}c_{12}\\ c_{21} & \frac{3}{4}\end{smallmatrix}\bigr)$, $P(\lambda) = \lambda^2 - \frac{3}{4}\lambda + \frac{1}{2}c_{12}c_{21}$ satisfies $\rho(T) \ge 1$ over $\mathbb{R}$ iff $-c_{12}c_{21} \ge \frac{1}{2}$ or $c_{12}c_{21} \ge 2$. At $c_{12} = -1, c_{21} = 1$, $P(1) = -\frac{1}{4} < 0 < P(\frac{5}{4}) = +\frac{1}{8}$, certifying $\lambda_+ = \frac{3+\sqrt{41}}{8} \in (1, \frac{5}{4})$ and $T^8(1,1)^{\mathsf T} = (\frac{69023}{32768}, \frac{324421}{65536})^{\mathsf T}$.
  2. For the multistep Perron–Frobenius majorant $\widehat{T}_+ = \bigl(\begin{smallmatrix}1/2 & \frac{1}{2}|c_{12}|\\ |c_{21}| & 3/4\end{smallmatrix}\bigr)$, $\det(I - \widehat{T}_+) = \frac{1}{8} - \frac{1}{2}|c_{12}c_{21}| \le 0 \iff |c_{12}c_{21}| \ge \frac{1}{4}$, evaluating to $-\frac{3}{8} < 0$ at $c_{12} = c_{21} = 1$.

### 3.2 Section 2: Endpoint-Normalized Two-Cutoff Decomposition `(TC-1)`–`(TC-4)` and First Missing Estimates
- **Scalar-cumulant extraction & even-Grassmann core integrals `(TC-2)`:** Extracting $\mathrm{vac}_{N,0}|\Lambda_0| + s_1 c_{N,1}(f_1) + s_2 c_{N,2}(f_2) + s_1 s_2 c_{N,12}(f) + O(s^3)$ via a fixed canonical bounded linear scalar projection ensures that $\mathrm{vac}_{N,0}|\Lambda_0| + s_1 c_{N,1} + s_2 c_{N,2}$ drops out identically under $\frac{\partial^2}{\partial s_1\partial s_2}\big|_{s=0}\log Z_{N,p}$, while $\mathrm{e}^{\mathrm{vac}_{N,0}|\Lambda_0|}$ cancels in every ratio. Because $\mathcal{O}_N(f_r;U)$ is gauge-invariant and bosonic, $\widetilde{\mathcal{J}}_{N,0}^{(1)}(f_1), \widetilde{\mathcal{J}}_{N,0}^{(2)}(f_2) \in \mathcal{G}^{\mathrm{even}}(\chi_0)$ commute without permutation sign ambiguity.
- **Endpoint-frozen linear functional `(TC-4)` & elimination of hybrid denominators:** On signed measures, physical-endpoint nonvanishing ($w_0\cdot r_0 = w_1\cdot r_1 = 1$ for $w_0=(1,-1), w_1=(2,-1), r_0=(2,1), r_1=(1,1)$) permits a vanishing hybrid partition ($w_0\cdot r_1 = 0$). For fixed physical endpoints $\mathcal{R}_N = (z,n_1,n_2,n_{12})$ and $\mathcal{R}_{N+1} = (Z,N_1,N_2,N_{12})$ ($z \ne 0, Z \ne 0$), direct algebraic expansion of
  \[
  \mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}(\Delta Z, \Delta N_1, \Delta N_2, \Delta N_{12})
  := \frac{\Delta N_{12}}{Z} - \frac{N_2}{Z^2}\Delta N_1 - \frac{n_1}{z Z}\Delta N_2
  + \left(-\frac{n_{12}}{z Z} + \frac{n_1 N_2}{z Z^2} + \frac{n_1 n_2}{z^2 Z}\right)\Delta Z
  \]
  at $\Delta\mathcal{R} = \mathcal{R}_{N+1} - \mathcal{R}_N$ cancels all six cross terms ($\pm\frac{n_{12}}{Z}, \pm\frac{n_1 N_2}{Z^2}, \pm\frac{n_1 N_2}{z Z}, \pm\frac{n_1 n_2}{z Z}$) identically, recovering $\bigl(\frac{N_{12}}{Z} - \frac{N_1 N_2}{Z^2}\bigr) - \bigl(\frac{n_{12}}{z} - \frac{n_1 n_2}{z^2}\bigr)$. Because $\mathcal{L}_{\mathcal{R}_N,\mathcal{R}_{N+1}}$ is strictly linear on $\mathbb{C}^4$ with denominators involving **only** $(z, Z)$, telescoping the raw quadruple $\mathcal{R}_{N+1} - \mathcal{R}_N = \Delta\mathcal{R}_N^{\mathrm{tune}} + \Delta\mathcal{R}_N^{\mathrm{bulk}} + \Delta\mathcal{R}_N^{\mathrm{src}}$ through $\mathcal{R}_N^\sharp$ and $\mathcal{R}_N^\flat$ yields `(TC-3)` with zero hybrid division even when $Z(\mathcal{R}_N^\sharp) = 0$ (verified across 16 exact rational zero-hybrid controls).
- **Exact $c_p^{-3}$ vs $c_p^{-2}$ endpoint exponents & `NC2-NearZeroDenominator`:** With $c_p := \min(1, \inf_{N\ge N_0}|Z_{\mathrm{red},N}^{(0)}|) \in (0,1]$, legs $\Delta_N^{\mathrm{tune}}$ and $\Delta_N^{\mathrm{bulk}}$ have $\Delta Z \ne 0$ and scale as **$c_p^{-3}$** on $(z,Z)$ (witness $c_p = \frac{1}{10}, \varepsilon = \frac{1}{1000}$ gives $(S'-S)/\varepsilon = \frac{20100000}{10201} \to \frac{2}{c_p^3} = 2000$), whereas $\Delta\mathcal{R}_N^{\mathrm{src}} = \mathcal{R}_N^\flat - \mathcal{R}_N$ integrates over the identical unmarked measure $\mathrm{d}\mu_{N,0}^{\mathrm{red}}$, so **$\Delta Z_N^{\mathrm{src}} = 0$ identically** and $\Delta_N^{\mathrm{src/contact}}$ scales as **$c_p^{-2}$** plus $|c_{N+1,12}(f) - c_{N,12}(f)|$. `NC2-NearZeroDenominator` ($N_k = 3^{-k}, Z_k = 4^{-k}$) reaches $\frac{4^{10}}{3^{11}} = \frac{1048576}{177147} > 5$ at $k = 10$, justifying `Gap G1` (`#142` + `#138` $\to$ `#149`) and companion `Gap G2` (`#121`/`#153`).

### 3.3 Section 3: Budget-Gate Validator & Negative Controls `NC3a`–`NC3d`
`validate_budget_receipt` in [verify_closure_and_budget_gate.py](verify_closure_and_budget_gate.py) enforces exact non-negative `Fraction` parsing across all four error channels, `denominator_lower_bound > 0` for all non-diagnostic receipts, `proved_margin > total_uncontrolled_error` for threshold closure, and zero `uncovered_domain_error` / `scale_mismatch_error` (plus absence of `"fixed period"` restrictions across `integration_domain`, `external_field_class`, and `common_units`) for cutoff-uniform continuum claims. All 4 invalid negative-control receipts (`NC3a`–`NC3d`) are rejected.

---

## 4. Independent Exact Replay

Executed read-only with bytecode generation disabled:

```sh
python3 -I -B n1/research/closure_gate_20261128/verify_closure_and_budget_gate.py --check
python3 -I -B n1/research/closure_gate_20261128/verify_closure_and_budget_gate.py --check-budget n1/research/closure_gate_20261128/budget_gate_example.json
```

Outputs (both exit code `0`, zero files modified):

```json
{"status": "PASS", "sources_verified": 5, "nc1_coupled_eigenvalue_interval": ["1", "5/4"], "nc2_tenth_step_jump": "1048576/177147", "nc3_rejected": 4}
```

```json
{
  "valid": true,
  "total_uncontrolled_error": "1/500000000",
  "safety_ratio_margin_over_error": "10000",
  "recommend_halt_precision_refinement": true
}
```

---

## 5. Scope Boundary

This packet delivers the architectural dependency table, exact endpoint-normalized adjacent-cutoff connected two-point decomposition `(TC-1)`–`(TC-4)`, first missing cutoff-uniform estimate specification (`Gap G1` + `Gap G2`), and machine-checked numerical budget gate required by `Issue #180`. It proves no open analytic bound in `S3`–`S8` (`#120`, `#121`, `#138`–`#153`), completes no milestone criterion (`B08`, `B09`, `C14`–`C18`, `D01`), and requests zero score change (`score_change_requested = false`).

**Signed:** Separate internal AI review subagent (`Gemini` read-only mathematical & scope reviewer), operating under Li Botao (`lbotao399-stack`), 28 November 2026.
