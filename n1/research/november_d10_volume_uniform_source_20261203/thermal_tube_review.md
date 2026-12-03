# Native review and replay receipt

Input 5fef69b6507b5608883f492d5d40fe3f39de9edf, D10 Issue #301. Human operator Renko6626. Native ChatGPT Astra (fresh_scope_audit) derived the proof; distinct native AI proof_audit independently approved the complete analytic statement. Checked native full graded slice-source bound in joint_tests Eq(1)–(8), real/complex cyclic gaps and exact Schatten exponents, fixed original denominator, spectral truncation local uniform convergence at each cutoff, Cauchy physical time derivatives, AP/Koszul sign reversal, complete inter-group vs intra-group contacts, partial Fourier norm sum, Montel uniqueness only on an existing common real chamber distribution and outer conditional convergence. PR #289's reflected two-block detailed balance is separate; no Lorentz forward cone or full D10. No external human peer review claimed.

Root executed on Dot cloud without Codex:
- `lake env lean -t0 -DwarningAsError=true ThermalTimeTube.lean` in existing Mathlib environment, Lean 4.36.0 (not pinned 4.19); all 8 declarations compiled, standard axioms only. Removed an unavailable separate Mathlib.Tactic.Omega import; the tactic is already available.
- `node verify_thermal_time_tube.js`, Node v24.22.3: 600 exact complex trace, 2400 spectral tail, 600 cyclic, 600 AP/Koszul, 600 gap guards, 500 Fourier costs (5,300 finite checks), exit 0.
These finite fixtures do not certify the analytic continuum proof or evaluate gauge integrals. Outputs in thermal-lean-replay.txt, thermal-js-replay.txt.

Hashes:
4b5ce841d7ebb2fbba91275acdc55081fa1aae31ad69141b976919211eac3421  thermal_time_tube.md
d7cb56fd514c86c8cea476d8d5f082d28d5db69c940b609c8a8abc3da204a19e  ThermalTimeTube.lean
bc8dfc4410ef85df0804b1ffe350ea800944adc08cc02996ea559a05f68783fc  verify_thermal_time_tube.js
