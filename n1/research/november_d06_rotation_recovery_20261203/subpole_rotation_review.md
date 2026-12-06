# Independent native review: strict-subpole angular suppliers

Input f444955a09a074469102413dd786262c0eb5e346, D06 original Wilson–Majorana route. Human operator Renko6626. This is native ChatGPT Astra research, not a Codex dispatch.

- `astra_measure` derived the actual bare scalar constant-kernel and arbitrary-angle estimate. Distinct native AI reviewer `counterexample` audited all-field lift (PR53 at 548321c0...), shared G and signed denominator, curvature transfer, weighted inverse/heat estimates, singular-value count, dilation resolvent, distinct square sorting, fixed-tiling translation average, complete Wick marks including rare bad comass, collision counting, and limits. PASS for the stated bare source price; no physical a^-3 source claim.
- `astra_exact` derived the four-normal contact average, exact physical bilocal source identity including periodic parity closure, true marked seam comparison and O(a²) local expansion. Distinct native AI reviewer `proof_audit` checked the same source pins, root trace factors, bound on Q kernel and exceptional comass, shortest tie lifts, normal symmetry and quadrature. PASS with guard: use centered-cell Taylor or iterated 1D order-four quadrature to pay the divergent diagonal coefficient, not direct borderline four-dimensional Poisson summation. No full Hessian covariance, volume-reference subtraction, or tuned trajectory.

Root independently re-ran the finite programs on the Dot cloud; commands (from this directory with the existing mathlib environment selected):

- `lake env lean -t0 -DwarningAsError=true SubpoleBareRotation.lean`
- `lake env lean -t0 -DwarningAsError=true FourNormalScalarContact.lean`
- `node verify_subpole_bare_rotation.js`
- `python3 -I -B verify_four_normal_scalar_contact.py`

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, existing Mathlib; not the packet's pinned 4.19 compiler. All 16 Lean declarations passed and use only standard axioms as printed. Exact JS replay 5,556 finite fixtures. Python exact free Wilson marked Pf derivatives 648, one-AP anisotropy controls 3, ordinary/parity closure 54, Taylor 15, moved-seam inverse identities 9. These checks support finite identities, not formal certification of Haar/continuum analysis. Independent reviews are AI reviews, not external human refereeing. No new D06 credit.

Proof and executable hashes:
50a16ba7861d6371c5d594061145637f698949cfcd6e91aca7f74811c2705379  subpole_bare_scalar_angles.md
f06f1bfa1c519ef50b2e1fce8b25cb079a54904941b593e6e93cbb72cb38e3ac  subpole_average_contact.md
fb31f8c13d69d8ba3b28cb088aedf2c7aae743a41f56373cecc4a8e32f358e9f  SubpoleBareRotation.lean
315e44a65a506508c1e87ab2b2eb4205a05a3fcba2ddd4fcc37bae46a791dde0  FourNormalScalarContact.lean
71d495b8a0f69d51a166f5f81965d5964c356e224daaf8c6812edc102385c628  verify_subpole_bare_rotation.js
f08e75c9e8bc118b0502fb8052713404013383694eb1dddd183baf0bc750dfa6  verify_four_normal_scalar_contact.py

Root runtime versions: Node v24.22.3, Python 3.12.16, SymPy 1.14.0.
