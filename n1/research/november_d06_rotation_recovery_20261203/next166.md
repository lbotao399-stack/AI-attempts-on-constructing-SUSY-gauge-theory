# R167 handoff: avoid the false second-step uniform gap, use actual singleton updates

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626.
Frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2.
Native only, no Codex unless explicitly told; D05/D10 archived locally.
No score, ownership, route or G change.

1. Actual first H4 task unchanged: retained centered \(q_{\rm poly}\)
   or \(W_b(-\mathcal A_t+\mathcal I_0)\). Keep \(\beta=4\log N\),
   \(a\asymp N^{-1/2}\), \(K=a^{1/5}\beta^{-1/30-\eta}\), dense
   \(\delta=a^{4/3}\), full \(t\asymp a^{-41/30}\beta^{-2}\).
   R160 moving-condition and contact changes already paid. Compare
   only unmarked heat between \(\mu_*\) and \(\mu_c\); do not carry a
   hard projector or differentiated operator across.
2. [True first-mask singleton dynamics](true_singleton_tensorization166.md)
   has continuous heat-bath gap \(1-O((1+\log\beta)^3/\beta)\) at
   rate one per link, from true overlapping block decomposition
   while the whole first exterior is strong. Single-link clocks
   therefore furnish a physically acceptable *alternative exact
   sequence of marginals* (the entire mask update is only
   \(N^{-A}\)-operator-close in \(C_A\log N\) sweep time). Use the
   original exact mask draw on weak exteriors. The new loss is
   dominated by the old form, so the R165 co-adapted martingale
   comparison still works at one terminal measurement with these
   actual replacements, provided they are the exact actual marginal
   transition kernels of the pairing. Construct a source-preserving
   coupling of the singleton draws or bound the genuine signed
   angular residual. Terminal \(\varepsilon=o(a^{1/5})\) remains
   unpaid. Do not equate matched clocks with matched source.
3. [Flat geometry](two_color_diffusive_schur166.md) gives sharp
   \(r^2\), not \(r^4\), soft dispersion on the second editable link
   block after exact linear minimization of the first; one soft
   branch per Lie component, rank \(C(V\eta^2+1)\), monotone trimming.
   Use only the flat Schur comparator, not an abstract two-mask
   Maxwell heat on the ambient curl space with a frozen kernel.
   A candidate follow-up for a source comparison: on the nonkernel
   part, let \(J\) be the curl of the field obtained by lifting second
   coordinates with the first minimizer and \(Q=J^*J\).
   \(J Q^{-1/2}\) is an isometry into exact curl, so it preserves the
   R162 one-slot norm of the flat Wick kernel. A normalized retained
   Gaussian Langevin comparator with drift \(Q\) might then
   have second-chaos source CDF \(O(\operatorname{poly}\beta(\eta^2+V^{-1}))\);
   a matching physical transition and actual source form are not supplied.
4. [True nonlinear retained comparison/counterexample](actual_retained_schur166.md)
   limits any attempt to iterate the R154 strong criterion unchanged.
   Even genuine first staples ≥2 throughout the varied link sphere
   permit a \(\mu_*\) retained one-link diffusion gap at most constant,
   and an explicit other exterior gives negative retained Hessian
   rather than a positive covariant curl Schur. No contradiction to
   flat dispersion, uniform first-mask singleton estimate, typical
   second-color claims, or to D06 itself. The curvature-weighted
   Schur comparison is deterministic; the \(O(\beta^{-1/2})\)
   annealed form error applies only to fixed tangent norms, not to
   arbitrary low-mode tests selecting bad regions. To recover a
   local second gap use a stronger coherence class, e.g. the
   unreviewed local cone/Lyapunov idea in the R167 private note,
   then account for its failures in the actual source norm, not a
   whole-volume union admitted for free.
5. Main 64c71169bc8e64d511c79e6a0814c296cbf57b78 and canonical
   assessment aa5b8fc57f325dc4f009430b01e7e792143f7bec unchanged
   (Wilson70.08, overlap70.40; D06 same). Donor PR #268
   257969de6f6c691dbe721b14bd6e66e50d3bd2d5 unchanged.

