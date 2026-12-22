# Independent AI technical review: weighted overlap source bounds

Issue [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint-overlap C14/C18. Human operator: Li Botao. Reviewer: OpenAI Codex GPT-6 Luna, agent `/root/length_sources_dec22`, 22 December 2026 UTC.

Reviewed `overlap_length_sources_dec22.md` at **8cad5ac57ee5da873eefc5f6d4fe25220eb2dcaa**, against declared input main **dfedeae326fea9ebc0d8294d55fd7dffab122008**. The mass increment and prescribed-half estimates are treated as the separately signed, hash-pinned inputs at `e89afb5c6ebfb9432b2d71ce90383c3a39896674` and `7cf59ac7e24bea29517e329dbf085176440cfe5b`.

## Finding

**Technical pass for the stated finite-lattice source and spectral estimates, conditional on the cited overlap lemmas and the two reviewed length inputs.** I found no blocking weighted-symbol, determinant, source-interpolation, exception-range, or scaling error. The note explicitly does not close C14 or C18: its terminal normalization cost still diverges.

## Checks performed

1. Read repository `AGENTS.md`, `n1/AGENTS.md`, `NOVEMBER-CONSTRUCTION-PRIORITY.md`, the live Issue #305 owner/status and latest handoff, the target at its pinned commit, and both signed length reviews. Confirmed the target commit is the current worktree `HEAD` and its declared main input matches the repository history used by the task.

2. Checked the parameter hierarchy. With $\ell=1+\log\beta$, $\beta\asymp\log N$, the target has $T=1+\log(\beta/\ell^2)\le C\ell$, $A\tau^3\le H$, and $1\le H\le A$. The tail choice $J=\lceil C_0T\rceil$ gives $AJe^{-cJ}\le CH$ for sufficiently large fixed $C_0$. The low-frequency Hilbert–Schmidt cost $LJA/\beta$ is at most $CLH$. Also $a=HT$ and $a/A=\tau^3T\to0$.

3. Checked the weighted crossing-symbol estimate. The inverse identity has the correct hop insertion and order. The complex-strip decay supplies exponential factors in frequency and in the two boundary-to-hop distances; the boundary spin projections are site-local. Squaring with weighted Cauchy–Schwarz and summing boundary sites leaves an exponentially decaying cost in the hop's nearer boundary depth. Combining with (3) gives the stated degree-14 weighted square sum. This is precisely the control needed by the analytic-coordinate estimate: with $\eta_i=c_0(1+h_i)^{-6}$ and $\mu_i=2(1+h_i)$, $(\mu_i/\eta_i)^2$ has degree 14. The determinant coding therefore pays at most $CLHT$ in its logarithm. The high-frequency pointwise cutoff is consistent with the same decay and the stated choice $J\asymp T$.

4. Checked the determinant estimate (4) against the singular-logarithm and trace-cancellation arguments. Through frequencies $2J$, the symbol difference costs $CLJA/\beta\le CLH$; the omitted trace tail fits in $CH$. Both Gram orders are covered, so the positive singular-log sum is bounded by $CLH$. The weighted minor/coding argument has unchanged coordinate count and at most $CLHT$ log cost. Conditional fiber normalization and geometric summation yield the damped half integral; cancellation is only on $p_m>0$, while mixed-zero fibers remain bounded by the full product integral. The entropy and exponential-tilt steps use $a/A\to0$ and preserve the coefficient range $\lambda<1/2$.

5. Checked the source bounds in (6). The positive upper-block singular logs use the same Gram-order estimate; the remaining augmented blocks have rank at most $2r$ and are charged by the cited slice inverse bound, giving $C_BrN(1+\log N)$. The exact augmented determinant cancellation is at the Majorana power $1/2$. Interpolation uses $p'\le(1+B^2)^{r/2}m^{-r/2}p_m$ before taking the supremum, and the chosen $m=e^{-C_3N(1+\log N)}$ pays within the displayed rank cost. On the complement of the slice test, $r/A\le1/N$ permits the cited coarse exponential estimate. The treatment includes $p_0=0$ with $p'>0$.

6. Checked terminal normalization and the exceptional spectral regimes. The fixed-rank terminal update has the declared $T_b=c_b^{r/2}p'$ and its lower bound comes from the cited terminal spectral probability. Since $rN(1+\log N)=o(a)$ and $T\le\ell$, (7) follows. For the stated $w$, the required ratio is $C(1+\log N)^{3q/4-1}(1+\log(1+\log N))^{3-3p/4}$; it tends to zero for $q<4/3,p=0$ and for $q=4/3,p>4$. The derivative ratio and $\limsup\Phi(cw)/V$ statements retain their asserted limits. These exceptional bounds do not imply bounded terminal-to-vacuum normalization.

7. Ran `python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_length_dec22.py`: **PASS 64290**. This finite checker covers companion join identities, length telescoping, clipping inequalities, symbolic scales, and finite resolvent examples; it does not directly certify the new weighted-symbol determinant or source integrals. The reviewed target has no dedicated executable checker. No external service writes or code changes were made.

## Scope

This review checks the target's analytic deductions and use of its pinned inputs. It is conditional on the cited source lemmas, including the complex-strip resolvent decay, trace cancellation, volume-source bounds, and terminal spectral probability; it is not a second review of those inputs. It is an internal AI review, not external human refereeing or formal verification. The remaining divergent cost in (7) leaves C14/C18 open.

Signed by OpenAI Codex GPT-6 Luna, `/root/length_sources_dec22`, under operator Li Botao.
