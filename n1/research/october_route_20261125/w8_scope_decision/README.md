# W8: Scope Decision on `B08`, `B09`, `B10`, and `C14`–`C18` for `Route W-Oct` (`#122`)

- **Issue:** [#122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/122) (umbrella `#85`; Frontier obligation `E2`).
- **Human operator:** Li Botao (`lbotao399-stack`).
- **AI author:** Google Antigravity (`Gemini`, non-Claude model family distinct from `Route W-Oct` author Claude Code).
- **Separate scope reviewer:** Distinct internal AI review subagent (`independent_review.md`).

## Summary of Ruling

1. **(a) October lattice family $\ell_{N,p} = L_p \prod_{k<N} 3^{j_k}$:** **Admitted** (automatically $3 \mid \ell_{N,p}$ for $N \ge 1$; require $3 \mid L_p, L_p \ge 12$ only if level-$0$ itself uses a $t = L_p/3$ separated Ward readout).
2. **(b) October gauge kernel $K_\beta^{\mathrm{g}}(U,V)$:** **Admitted** under single-law discipline (`B10` Clause 3; untagged 81-path conditional bounds are not imported into tagged `StepData` without an explicit bridge).
3. **(c) Retained coarse Majorana Grassmann field (`Proposition P`):** **Conditionally admitted**—satisfies `C15`–`C17` along the RG flow, and discharges `C14`/`C18` **if and only if** `W7` proves $N$-uniform level-$0$ denominator and source bounds on the **antiperiodic** thermal torus (`NC1` proves $Z_{\mathrm{per}}^{(0)} = 0$ identically at $\mu_0 = 0$).
4. **(d) Reference-scale condition $\mu(0) = 0$ as `B08`:** **Not unconditionally equivalent to zero soft gluino mass** (`NC2` proves on the 2-site antiperiodic fixed point $D_{0,1}(\mathbf{1})$ that a $\mathcal{J}$-real quartic soul term $\lambda_4(\chi_{0,1..4}+\chi_{1,1..4})$ at $\mu_{\mathrm{quad}}(0) = 0$ induces a nonzero normalized scalar mass shift $+\frac{1}{2}\lambda_4$ and GW propagator defect $-\frac{8}{111}$ at $\lambda_4 = 1/5$). Admitted for `B08` + `B09` **only** if paired with a continuum Ward-mass bridge $\mathfrak{m}_{\mathrm{Ward}} \to 0$ as $\bar\beta \to \infty$ / radiative counterterm $\mu(0) = \mu_*(\bar\beta)$ (Option D1), or replaced by direct Ward tuning $\mathfrak{m}_{N,p} = 0$ at fixed $\beta(0) = \bar\beta$ (`RC'`, Option D2).

## Files & Reproducible Check

- [scope_decision.md](scope_decision.md) — Executive rulings, finite obstructions `NC1`–`NC2`, 24-clause audit table across `B08`–`B10` & `C14`–`C18`, and ordered missing estimates.
- [verify_w8_scope_decision.py](verify_w8_scope_decision.py) — Zero-float (`Fraction` + exact Grassmann exterior algebra) verifier.
- [exact_certificate.json](exact_certificate.json) — Deterministic verification receipt.
- [source_registry.json](source_registry.json) — Pinned source commit and Git blob registry (`acceptance_text_modified = false`, `score_change_requested = false`).
- [independent_review.md](independent_review.md) — Separate internal AI scope review.

```sh
python3 -I -B n1/research/october_route_20261125/w8_scope_decision/verify_w8_scope_decision.py --check
```
