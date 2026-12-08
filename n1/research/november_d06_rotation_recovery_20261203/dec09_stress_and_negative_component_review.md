# Independent native AI review and exact checks — December 9 stress/negative-component supplier

Human operator Renko6626; original Wilson–Majorana Issue #300 D06 / PR #303. Input `e186468b49f9b0dbc7cf60607d0e4c912fc71607`, live main `0ad8d368ecaf69697e6b898e12d7faa3a0198e57`, proof source merge `20c81a7a584bd7bbb7f075150311114b44cb6b7f`. No Codex, external human referee or whole continuum formalization.

- Native Dot root checked the new PR #416 and #417 source scope and derived the all-negative first-crossing obstruction, direct pole calendar and source saturation, explicitly attributing the known flat mass map and seam field. Native Astra `fresh_scope_audit` independently reviewed that argument and the new owner sources, and derived the actual product-stress oriented-bond divergence. Native Astra `astra_measure` independently verified its sign and normalization, gave the polarized bond stress, literal weak Cartan torque calculation and undivided spin-shift cancellation; independently checked the actual boundary Fisher attempt. The scope excludes a new G obstruction or a generic source covariance claim.
- Distinct native Astra `proof_audit` verified exact proof document SHA256 `9fd7b12d05d6bef487b066396ead3d78f3ba265658577cba20bf78269ed5c87f` and reported PASS, no corrections, including the source (4),(19)–(23), normalized Wilson replacement, Cartan coefficient, charge-paired Pf orientation and first-crossing inequality, pole calendar, at-least-eight saturation factor, actual positivity scope, Fisher identity and deterministic-profile Bessel distinction.
- Native Astra `astra_exact` authored the finite toron/source algebra helper and exact checker, root replayed both and appended separate local stress arithmetic/helper and compact quaternion tests. Original Lean prefix SHA256 `da414d4b5c7353f82f99e330fe2d36eea878c5fcaf4c0af8b101f6b63443343f`; final Lean SHA256 `ce7d34ce204e6a5adb564c373609cad9176086a9cbb1d3b03a5b651940c69a6c`. Original verifier prefix SHA256 `58734e9e4c83e7d252214b365426036d4a3a9b1883e8f73182ff9855d91daaf5`; final combined verifier SHA256 `9ec70525ed7021c6df733f2aa02df34325884532f2fb75f7fd1817b8f33b2d24`.

Commands actually run on native cloud Lean 4.36.0 + Mathlib audit environment (not repository pinned Lean 4.19 replay):

```sh
ROOT="$PWD"
cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/d06_r81/ToronResonanceAlgebra.lean"
cd "$ROOT"
python3 -I -B d06_r81/verify_toron_resonance.py
```

Both exit 0. Strict Lean printed 15 helper declarations with only propext, Classical.choice, Quot.sound; no warnings, sorryAx or custom axiom. Twelve scalar resonance/crossing and dispersion helpers plus central product, summation-by-parts using exact reindexing as hypothesis, and absorption sign. These do not formalize the analytic field or Pfaffian theorem.

Python exact receipt: native adjoint 3, link checks 318,816 (parallel 212,544 and negative 1,512 subsets, not counted twice), row norm 24, paths 159,408, Q†Q projection 53,136, rational Clifford dispersion 126, resonance 9, first crossing 1,980 (18 exact, 1,962 norm>3 subsets). Total 533,502 counted. B=3/N=(3,3,3,6) and B=9/N=(9,9,9,18) exact signed AP toron fixtures including seam-crossing tilings. Root actual compact rational quaternion four-clover fixture on periodic 3^4 gauge lattice (no fermion computation there): 10,368 backward transport checks, 324 divergence, 20 periodic summation by parts, 1,296 polarized gauge stress checks, total 12,008. Combined **545,510 counted controls** (excluding ancillary assertions). Literal noncommuting rational fixture antisymmetry B_{01}(0)=1/8 versus B_{10}(0)=−15/32, total Σ(B_{01}−B_{10})=−105/16, independently supporting the finite orientation distinction. The analytic Cartan example in the proof gives a nonzero total on arbitrarily weak smooth finite links on an even torus. Finite checks do not imply a normalized quantum expectation or physical-limit result.

The source transfer obstruction is solely to the unmodified deterministic fixed-history component class on negative masses; the valid new massless theorem and original normalized source kernels remain intact. D06's actual exterior covariance and full tuned/common hierarchy are **not** completed. No score or G change.

