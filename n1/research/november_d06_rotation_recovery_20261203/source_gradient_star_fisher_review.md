# Native independent review and exact replay — R83

Human operator Renko6626. Original Wilson–Majorana D06 Issue #300 / PR #303, input `f122de3ea19f22cd5e34aefe38c4cacdad933dcb`, live main `1617836c3360bdd26a4ec40f516f9c2bcb6b3332`, donor #268 `83628961411c146e459690af23026e5b9b6cb555`. No Codex, external human referee, or complete proof-kernel formalization.

- Native Astra `fresh_scope_audit` derived the actual deterministic-profile source gradient estimate using native inverse fourth moment, covariant divergence identity, and center-flipped native-good negative Hessian with probability lower bound. It independently verified the root's fermionic force suppression argument (nearest-neighbor trace-norm pinching and local regularized Green comparison) and new donor scope. Native Astra `astra_measure` derived the actual oriented-star Fisher Gram, gauge-charge selection, deterministic spatial white-force limitation, and exterior gauge-null structure. Root integrated and checked all analytic arguments, improving the fixed star Hessian remainder from O(logβ) to O(1) by the existing native uniform B2 endpoint blocks, and derived the guarded fermionic response bound. Prior weaker clean-field nonconvexity is explicitly distinguished.
- Distinct native review `proof_audit` checked original exact document SHA256 `8fe5d030bf66f036768c4842efa51457e91e5b685b80dfb034c3df5ca5c3ba04` with a one-sentence clarification requested: the native bad mass exp(−cβ²) follows from pointwise compressed weight domination by native comass, not the weaker exp(−cβlogβ) TV estimate alone. After correction, independently verified final exact proof SHA256 `a8d379b25793b667d0e3acf93247ed6ceb93402076f0247a7020993249d11426`, PASS. Audit includes mixed source jet/HS algebra and inverse moment, shifted block pinching and B4 error, exact star normalization and oriented gauge null, single-link Haar, center flip and pivot independence/probability scope. No other corrections.
- Native Astra `astra_exact` implemented finite helpers and exact controls; root independently ran both and appended separate true fundamental center-pivot conditional tests. Original Lean SHA256 `c863e744ac5eb4d392880a9ffdcc51cb13080403372cd304cb286990b920468d`. Original checker prefix SHA256 `207a3f332622ef8f8ceb654a3f8e2c52339e56cb53c195428a8d18db9ed79921`, final `566b2439df2b6646d478323e176278166d9ecd588bb7df6ff29c517cd8eb8985`.

Commands actually run with Lean 4.36.0 + Mathlib audit environment, not a repository-pin 4.19 replay:

```sh
ROOT="$PWD"
cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/d06_r83/StarGramAlgebra.lean"
cd "$ROOT"
python3 -I -B d06_r83/verify_star_gram.py
```

Lean exit 0, nine declarations print only propext, Classical.choice and Quot.sound, no warnings, sorryAx or custom axioms; finite star decomposition/actions, weighted squared pairing, matrix cyclic trace and generator sign identities. These do not certify the analytic field theory.

Exact native Python: 64 graph entries, 8 eigenvectors, 300 Rayleigh tests, 288 oriented plaquette fixtures, 864 mixed derivative, 1,728 diagonal derivative, 2,592 cross color, 1,728 physical inverse orientation, 160 complex HS and 160 weighted pairing, 5,772 periodic star incidence checks = 13,664 counted. Root extra exact fundamental N=4 center pivot tests: 2 pivot roster, 1,024 center weights, 1,024 eligibility energy bounds, 1,024 flip likelihood ratios, 4 partition products = 3,078; all exit 0. Combined **16,742 counted finite controls**. These check the finite orientation and sign algebra, not statistical or physical decay.

Actual (1)/(2)/(3) source/force prices are in the true compressed original positive representative. No inverse conditional energy bound, physical rotation recovery, center-quotient Hessian obstruction, or new G criterion is inferred from the raw star Fisher or center-flip event. Scientific score unchanged.

