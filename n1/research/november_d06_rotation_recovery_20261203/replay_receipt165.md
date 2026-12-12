# R165 native independent reviews and executed finite replays

D06 Issue #300, PR #303, Renko6626, original Wilson–Majorana.
Input a7fdc36992c1fecc66373aba8f17b01ee90f36a5, frozen
496b64b7c802cf87e13431a8b22630ea45a352a2. Verified 313 actual
locally materialized source and index blobs against the immutable input;
the project index renderer workspace is separate and contains the
exact path roster and title-equivalent stubs, not proof inputs.

Executed successfully (isolated Python, exact arithmetic):
    python3 -I -B check_additive_divergence_marginal165.py
    python3 -I -B verify_endpoint_martingale165.py
    python3 -I -B verify_retained_fermion_hessian165.py

These performed 405 correlated normalized marginal/paired-block
Gaussian algebra fixtures, 150 exact co-adapted endpoint martingale
fixtures, and 625 nonlinear normalized joint/mass/radial jet fixtures.
The native Lean 4.36/mathlib strict command for each file, from the
toolchain workspace, was:
    lake env lean -t0 -DwarningAsError=true <absolute-packet-path>

Exit zero for AdditiveFiber165.lean (4), VerifyEndpointMartingale165.lean
(5), RetainedFermionHessian165.lean (6), RetainedGaugeSchur165.lean (2).
The retained derivative file initially had an unused tactic; reran
the corrected exact file. Standard propext, Classical.choice, Quot.sound
only; no sorryAx. These 17 declarations check finite algebra, not
the nonlinear normalization analysis, probabilistic bounds or the
full continuum proof.

Separate internal native AI scope reviews (not human referee reports):
- [True block divergence and far rough tests](additive_fiber_audit165.md),
  final proof additionally states the necessary gauge-equivariance
  of any held-dependent partition, as pointed out by the audit.
- [Terminal martingale](endpoint_martingale_audit165.md).
- [Retained fermion Hessian and classical gauge Schur](retained_fermion_hessian_audit165.md).

Index regenerate and check ran from its renderer workspace. No score,
G, owner, or route edit. Actual terminal source mismatch and first
physical angular band remain open.

