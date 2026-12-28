# Actual admitted spectral half-overlap and finite original source integrability

This packet completes the finite-regulator obligation U01, independently of U02, by linking the previously published [actual finite source input](../mass_gap_u01_finite_input_20261228/) to the literal original nonzero gauge-weight support and spectral overlap sign. No new regulator, selected ensemble or source-dependent vacuum denominator is introduced. The original physical gauge action, equal-sided all-four-axis AP spin convention, massless tuning, ordered Majorana orientation and microscopic source rows are unchanged.

## Actual admissible-support theorem

For any gauge configuration whose original positive-type collar times Wilson density is nonzero, the fundamental plaquette chord is strictly below 1/120. The real actual adjoint chord is at most three times the fundamental one, hence below 1/40. All four signed AP shift commutators are bounded in the actual finite spin-color-site operator norm by 1/40. The Wilson matrix H obeys

\[
H^*=H,\qquad H^2=1+P+E,\quad P\ge0,\quad\|P\|\le48,\quad\|E\|\le3/4.
\]

Therefore each real eigenvalue satisfies 1/4 ≤ λ² ≤ 199/4, and the exact original slack 1−H²/256 has norm ≤1023/1024. The literal donor binomial coefficients are nonnegative and at most one, so the matrix series is norm summable. The scalar antidiagonal convolution gives bin(r)²=(1−r)^−1 with bin(r)≥0. The finite actual Hermitian eigenbasis carries the HasSum into the matrix series, proving the original `r.actualD U` is precisely the massless spectral half-overlap `(1+Γ sign(H))/2` on the actual nonzero support.

## Original source integrability

The smooth original gauge collar and finite Wilson product are continuous. A proof-only radial clipping of slack away from the nonzero support gives a globally continuous uniform geometric series, equal to the literal original on its nonzero support. The complete original weighted ordered Berezin coefficient equals its continuous extension at every gauge configuration: off-support the weight is zero. Thus the original vacuum integrand and finite ordered source numerator are integrable with respect to the canonical original product Haar whenever each row is continuous or agrees with a continuous representative on that actual nonzero support. This includes constant smeared gluino rows, actual four-leaf clover, supercurrent/gamma-trace rows, and the original physical equation row via its support-exact representative. Mixed rowwise finite choices are included. All share the original denominator.

## Scope and independent review

The author froze 14 exact modules with 83 individually printed axiom reports and passed the strict original Lean 4.19 replay. The independent final narrow source/math review in `REVIEW.md` accepted these exact original body hashes under the unchanged finite U01 criterion. The public packet adds only 105 fully qualified `#print axioms` reports for public helper theorems, making 188 new distinct reports. `PINNED_AUDIT.json` records both author and audit-added Git blobs, exact names and counts, allowing verification that no proof body has changed. The verifier reproduces the 5 prior source modules (39 prints) and 14 new modules (188 prints) with a clean temporary overlay, the pinned Mathlib, trust zero, and only the standard mathematical axioms. The underlying donor/source hashes are recorded in the earlier packet and the review; these are not new numerical or physical assumptions.

Run from the checkout, with the pinned Mathlib built:

```sh
python3 -I -B -W error -u n1/research/mass_gap_u01_admitted_spectral_20261228/verify.py --sources-only
python3 -I -B -W error -u n1/research/mass_gap_u01_admitted_spectral_20261228/verify.py
```

Expected roster: 19 modules, 227 public audit reports (39 prior + 188 new). The verifier's per-module timeout is configurable with `LEAN_REPLAY_TIMEOUT`.

U02 remains separate: nonzero and positive original vacuum denominator, Pfaffian phase/sector and all-rank contact/flag handling are not inferred merely from integrability; arbitrary nonrepresentative row functions are not claimed integrable. Selected RG trajectory, continuum source normalization/limits, H1 and the final unconditional lattice-to-gap theorem are open. U01 completion if separately accepted under the frozen diagnostic rubric does not itself change the official Xu or Overlap score.

## Independent root replay receipt

Root independently compiled every one of the 14 exact author source bodies with Lean 4.19.0 `-j1 --trust=0` in the original source dependency order (the first 12 together, then the final two). All 83 original reports passed, including the actual admitted spectral half-overlap and physical-row integrability. A separate aggregate module imported those independently built objects and printed **all 188** public reports, including every previously unprinted helper: exact roster match, no nonstandard axiom. The complete report is `ROOT_AUDIT.txt`, SHA-256 `ab8d1b4ae37f1d51cd747fc29118d2d16278adef9e4a8c91c7d485a1e69f1ecf`. The prior five-module input packet's 39 public reports had already passed the independent clean replay recorded in #1176. Together these checks cover 227 public theorem reports; the full one-command cold replay is provided rather than claimed to have been separately rerun in a second complete process.

The source-only verifier independently matched all 19 exact source bodies/pins, including the audit-only modifications. Independent final scientific review is recorded in `REVIEW.md`; the frozen U01 atom is eligible for a separate reviewed diagnostic transition. No official Xu-gap or Overlap score change in this evidence packet.
