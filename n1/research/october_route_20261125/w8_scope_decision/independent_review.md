# Independent Scope and Mathematical Review of `W8` (`Issue #122`, Frontier `E2`)

- **Date:** 28 November 2026 (`America/Los_Angeles`).
- **Work package / Issue:** `W8`, [Issue #122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/122) (umbrella `#85`; Frontier overlay obligation `E2`).
- **Route:** `wilson_majorana` (`Route W-Oct`).
- **Human operator:** Li Botao (`lbotao399-stack`).
- **Reviewed author:** Google Antigravity (`Gemini`, main research agent; non-Claude model family distinct from `Route W-Oct` author Claude Code).
- **Reviewer:** Separate internal AI review subagent (Google Antigravity `Gemini`, read-only adversarial mathematical and scope audit subagent). **Explicit disclosure:** This is a distinct-context internal AI mathematical and scope review, **not** external human refereeing and **not** formal Lean proof verification.
- **Reviewed scientific commit:** `3496101ce6d43c94e33ecd979065b779660e6339` (following Round-1 adversarial `REVISE` on `ac076df84e62985f8427a895bd6907e8bc90ccb9`).
- **Decision:** **`ACCEPT`** at the stated scope (`acceptance_text_modified = false`, `score_change_requested = false`, zero milestone credit awarded).

---

## 1. Frozen Reviewed Artifacts

All paths below are relative to `n1/research/october_route_20261125/w8_scope_decision/` at commit `3496101ce6d43c94e33ecd979065b779660e6339`:

| File | Bytes | Git Blob SHA-1 | SHA-256 |
|---|---:|---|---|
| [scope_decision.md](scope_decision.md) | 24,057 | `f76cc847a3242a6a1a835c12e94fb758035b093b` | `e14838186ae11e2bf13d9a8464567c5e656e68616f8501fb94ffec9677210a28` |
| [verify_w8_scope_decision.py](verify_w8_scope_decision.py) | 16,174 | `b8b81ba608f859d1ce3609c251b9a4de2aa074f4` | `94833671ab506d489b2c7d201eb2742302e8e1728b8204bf77f8dc6df86f7b82` |
| [exact_certificate.json](exact_certificate.json) | 1,589 | `79e01d22e228c0907f7d58fe0eaed087c359021f` | `5057ac2b5dcf69c74706a901f60fc6a849a045049035fc4512c2668ac608da9a` |
| [source_registry.json](source_registry.json) | 3,983 | `472e604b9efad51309e4c2a728d60f42e25638f0` | `7b4c0a274fd115970ee8244f49d1ee65621d7d1101eb920493e391b75dee0de7` |
| [README.md](README.md) | 2,946 | `d6b8b90a62b27fb0b9a89fce177bfc230c543a97` | `19f84e7f5157df2309e63c50fd0609df5da0ef27507ebc87afc889d9f2a32df3` |

All 10 upstream source pins in [source_registry.json](source_registry.json) were independently verified against the Git object database, including byte-identity of [catalog.md](../../../milestones/catalog.md) (`d2a6927ba4f102cfe3b3c1ca5ecd786b27b08886`) between `82be13a88f2fc0b8f30fa39f2201da0fc538b63f` and `main` (`1393f147044ca7e3357b55e805cbdd4beca172c6`), and `n1/research/october_recovery_20261125/ROUTE.md` (`afa5de471f474bf3beb66b2f3694ff5f44965bc6` at `cfdabc5d342474f46eaf425c24367afaa7c2d2e3`).

---

## 2. Two-Round Adversarial Audit Trail

In Round 1 (on `ac076df84e62985f8427a895bd6907e8bc90ccb9`), I issued a `REVISE` decision identifying three concrete defects:
1. **Unrescaled counterterm obstruction in `NC2`:** Under the bare scalar family $M(\delta m) = D_{0,1}(\mathbf{1}) + \delta m\,\mathbf{1}_8$ ($a := 1 + \delta m$), exact 8-generator Berezin integration yields $Z(\delta m,\lambda_4) = (a^2+1)^2 + 2\lambda_4 a^2 + \lambda_4^2$ and
   \[
   \operatorname{tr}\Bigl[\Gamma_5\bigl(\Gamma_5 S_{\mathrm{prop}}(\delta m,\lambda_4) + S_{\mathrm{prop}}(\delta m,\lambda_4)\Gamma_5 - \Gamma_5\bigr)\Bigr]
   = -\frac{8\bigl([\lambda_4 + (1+\delta m)\delta m]^2 + \delta m^2\bigr)}{(a^2+1)^2 + 2\lambda_4 a^2 + \lambda_4^2} < 0
   \]
   for all $\delta m \in \mathbb{R}$ and $\lambda_4 \in \mathbb{R}\setminus\{0\}$, because $D_{0,1}(\pm\pi/2) = \mathbf{1}_4 \pm \mathrm{i}\gamma_0$ sits at the rightmost tangent point $(\alpha,\beta)=(1,1)$ of the Ginsparg–Wilson circle $(\alpha-1)^2 + \beta^2 = 1$ while $W_0$ induces wavefunction renormalization $z_{\mathrm{eff}} > 1$. Hence the unrescaled GW trace vanishes along the Ginsparg–Wilson mass family $D_{\mathrm{GW}}(\mu_{\mathrm{GW}}) = (1 - \frac{1}{2}\mu_{\mathrm{GW}})D_{0,1}(\mathbf{1}) + \mu_{\mathrm{GW}}\mathbf{1}_8$, whereas along $M(\delta m)$ it is the wavefunction-normalized scalar mass shift $a\bigl(1 + \frac{\lambda_4}{a^2+1}\bigr) - 1$ that crosses zero.
2. **Linear-in-$\mu_0$ symbol of $D_{\mu_0,1}(\mathbf{1})$:** From `[W4]` Eq. (4) at precision $a = 1$ and $z_0 = 1$, $\sum_{n\in\mathbb{Z}} \frac{2}{(\pi/2 + 2\pi n)^4} = \frac{1}{3}$ gives $D_{\mu_0,1}(\pm\pi/2,0,0,0)^{-1} = (\frac{1}{2}+\frac{1}{3}\mu_0)\mathbf{1}_4 \mp \frac{\mathrm{i}}{2}\gamma_0 + O(\mu_0^2)$, whose inverse is $\mathbf{1}_4 \pm \mathrm{i}(1 - \frac{2}{3}\mu_0)\gamma_0 + O(\mu_0^2)$, i.e. $D_{\mu_0,1}(\mathbf{1}) = \mathbf{1}_8 + (1 - \frac{2}{3}\mu_0)A_{\mathrm{hop}}\otimes\gamma_0 + O(\mu_0^2)$.
3. **Cross-file wording & `B09.2` scope boundary:** Stale 4-generator / `$-\lambda_4$` / `23 clauses` descriptions in summary strings and the deferred Phase II `D07` status of the whole-space $L_p \to \infty$ limit in `B09` Clause 2.

Commit `3496101ce6d43c94e33ecd979065b779660e6339` resolves all three items cleanly without residual flaws.

---

## 3. Independent Verification of Clauses and Mathematics

### 3.1 Audit of All 24 Frozen Clauses (`B08`, `B09`, `B10`, `C14`–`C18`)
I checked all 24 numbered acceptance clauses across `B08.1–3`, `B09.1–3`, `B10.1–3`, `C14.1–3`, `C15.1–3`, `C16.1–3`, `C17.1–3`, and `C18.1–3` in [catalog.md](../../../milestones/catalog.md) against Section 3 of [scope_decision.md](scope_decision.md) and `Theorem T` of `ROUTE.md`:
- **(a) October lattice family $\ell_{N,p} = L_p \prod_{k<N} 3^{j_k}$ ($j_k \ge 1$):** Admitted; $3 \mid \ell_{N,p}$ holds for every $N \ge 1$, and none of the 8 milestones requires a dyadic $2^N$ schedule.
- **(b) October gauge kernel $K_\beta^{\mathrm{g}}(U,V)$:** Admitted under `B10` Clause 3 (`\int K_\beta^{\mathrm{g}}(U,V)\,\mathrm{d}V = 1`), subject to `Condition W8-1` forbidding silent import of untagged 81-path marginal bounds into tagged `StepData`.
- **(c) Retained Grassmann coarse Majorana representation (`Proposition P`):** Conditionally admitted—`C14` and `C18` require `W7` (`Theorem T (T6)`) to establish $N$-uniform signed denominator lower bounds $|Z_{\mathrm{red},N,p}^{(0)}| \ge c_p > 0$ and normalized physical source bounds after terminal $\int\mathrm{d}V_0\int\mathrm{d}\chi_0$ integration on the antiperiodic thermal spin structure (`Condition W8-2`), while `C15.1` and `C17.2–3` require carrying source activities and summable scale remainders through every RG step.
- **(d) Reference-scale condition $\mu(0) = 0$ for `B08` and `B09`:** Correctly ruled insufficient as an unanchored quadratic split; `Condition W8-3` requires gauge-invariant extraction (`B08.1`), inclusion of induced higher-fermion/gauge shifts (`B08.3`, `NC2`), and a Ward soft-mass bridge (`B09.1`, Option D1 or Option D2), while `B09.2` properly records that `Theorem T` fixes period $p$ and defers the whole-space $L_p \to \infty$ limit to Phase II `D07`.

### 3.2 Independent Derivation of `NC1` and `NC2`
1. **`NC1` (1-site, 12 Majorana generators, `a = 1`):**
   - Periodic torus ($p_0 = 0$): $D_{0,1}(0) = 0$, and $W_0 = w\chi_{1,1}\chi_{1,2}\chi_{1,3}\chi_{1,4}$ has Grassmann degree $4 < 12$, so $Z_{\mathrm{per}}^{(0)} = 0$ identically even for $\rho_0 > 0$ and arbitrarily small $\|W_0\|_h$.
   - Antiperiodic seam ($p_0 = \pi$, precision $a = 1$): `[W4]` Eq. (4) gives $D_{0,1}(\pi,0,0,0)^{-1} = \frac{1}{2}\mathbf{1}_4$ by oddness of $(2n_0+1)^{-3}$, hence $D_{0,1}(\pi,0,0,0) = 2\mathbf{1}_4$. With $\operatorname{Pf}(C_{12}) = (\operatorname{Pf} C_4)^3 = (-1)^3 = -1$ and $\langle\chi_{1,1..4}\rangle_{2\mathbf{1}} = \operatorname{Pf}(-C_4/2) = -1/4$, the oriented level-$0$ partition ratio is $Z_{\mathrm{antiper}}^{(0)} / (\rho_0 \operatorname{Pf} C_{12}) = 64(1 + w/4) = \frac{336}{5} > 0$ at $w = \frac{1}{5}$.
2. **`NC2` (2-site antiperiodic lattice $\Lambda_0 = \{0,1\}$, 8 Majorana generators, `a = 1`):**
   - Using $\sum_{n\in\mathbb{Z}}(x+2\pi n)^{-3}\big|_{x=\pi/2} = \frac{1}{4}$, `[W4]` Eq. (4) at $a = 1, \mu_0 = 0, z_0 = 1$ evaluates to $D_{0,1}(\pm\pi/2,0,0,0)^{-1} = \frac{1}{2}(\mathbf{1}_4 \mp \mathrm{i}\gamma_0)$, so $D_{0,1}(\mathbf{1}) = \mathbf{1}_8 + A_{\mathrm{hop}}\otimes\gamma_0$ exactly.
   - Direct matrix algebra confirms $B_8 D_{0,1} = D_{0,1} B_8$, $(C_8 D_{0,1})^{\mathsf T} = -C_8 D_{0,1}$, $D_{0,1}\Gamma_5 + \Gamma_5 D_{0,1} = D_{0,1}\Gamma_5 D_{0,1} = 2\Gamma_5$, and $\mathcal{J}(W_0) = W_0$ since $\det B_4 = +1$.
   - Because $(C_8 M)^{-1} C_8 = (M^{-1} C_8^{-1}) C_8 = +M^{-1}$, $S_{\mathrm{prop}} := \langle\chi\chi^{\mathsf T}\rangle C_8 = +M_{\mathrm{eff}}^{-1}$ has the exact sign. At $\mu_{\mathrm{GW}} = 0$: $Z_{\mathrm{free}} = 4$; for $\lambda_4 = \frac{1}{5}$, $Z(0,\frac{1}{5}) = 4 + \frac{2}{5} + \frac{1}{25} = \frac{111}{25}$, $S_{\mathrm{prop}}(0,\frac{1}{5}) = \frac{55}{111}\mathbf{1}_8 - \frac{50}{111}A_{\mathrm{hop}}\otimes\gamma_0$, the GW defect trace is $8(2\cdot\frac{55}{111} - 1) = -\frac{8}{111} < 0$, and $M_{\mathrm{eff}}(0,\frac{1}{5}) = S_{\mathrm{prop}}(0,\frac{1}{5})^{-1} = \frac{222}{221}\bigl[(1 + \frac{1}{10})\mathbf{1}_8 + A_{\mathrm{hop}}\otimes\gamma_0\bigr]$ exhibits the exact normalized scalar mass shift $+\frac{1}{2}\lambda_4 = +\frac{1}{10} \ne 0$.
   - Along $D_{\mathrm{GW}}(\mu_{\mathrm{GW}})$ at $\mu_{\mathrm{GW}} = \frac{1}{5}, \lambda_4 = \frac{1}{5}$, $Z = \frac{11511}{2500} > 0$ and the GW defect trace equals $+\frac{5592}{11511} = +\frac{1864}{3837} > 0$ (reduced `Fraction` form in [exact_certificate.json](exact_certificate.json)), bracketing a unique root $\mu_{\mathrm{GW}}^* \in (0, \frac{1}{5})$. Along $M(\delta m) = D_{0,1}(\mathbf{1}) + \delta m\,\mathbf{1}_8$, the normalized scalar mass shift $(1+\delta m)\bigl(1 + \frac{\lambda_4}{(1+\delta m)^2 + 1}\bigr) - 1$ evaluates to $-\frac{1}{1810} < 0$ at $\delta m = -\frac{1}{10}$ and $+\frac{1}{10} > 0$ at $\delta m = 0$, bracketing a unique root $\delta m_* \in (-\frac{1}{10}, 0)$.

---

## 4. Independent Exact Replay

Executed read-only with bytecode generation disabled:

```sh
python3 -I -B n1/research/october_route_20261125/w8_scope_decision/verify_w8_scope_decision.py --check
```

Output (exit code `0`, zero files modified):

```json
{"status": "PASS", "clauses_verified": 24, "nc1_periodic_Z": "0", "nc2_free_gw_defect": "0", "nc2_quartic_gw_defect": "-8/111"}
```

---

## 5. Scope Boundary

This packet settles the `W8` (`#122`, Frontier `E2`) admissibility and scope audit for `Route W-Oct` without altering any text of [catalog.md](../../../milestones/catalog.md). It does **not** prove the open analytic estimates (`W2`–`W7`, `#120`, `#121`, `#138`–`#153`), completes no milestone (`B08`, `B09`, `C14`–`C18` remain uncredited here), and requests zero score change (`score_change_requested = false`).

**Signed:** Separate internal AI review subagent (`Gemini` read-only mathematical & scope reviewer), operating under Li Botao (`lbotao399-stack`), 28 November 2026.
