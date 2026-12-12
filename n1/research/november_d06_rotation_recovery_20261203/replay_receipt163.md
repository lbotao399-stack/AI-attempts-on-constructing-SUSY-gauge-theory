# R163 native reproducibility receipt

D06 Issue #300, evidence PR #303, operator Renko6626. Original Wilson–Majorana
only. Input head 3fc82f91f059173cc1fcc51cd60450feedb2cc88, base tree
b6d44aff990b3cc2100abd50f7938e6f85dc390b, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Native Dot GPT-6 Astra root and
separately attributed native agents; no Codex process. Input science is
read from real pinned files; 279 local input blobs (including the index)
were hash-checked against the immutable parent, not against title stubs.

## Exact executed checks

From the packet directory, the following three commands exited zero
with no network or write dependence:

    python3 -I -B verify_exact_exterior163.py
    python3 -I -B verify_stationary_coupling163.py
    python3 -I -B verify_strong_fiber_quartic163.py

They checked respectively 33,888 periodic faces with protected bridge
trees and mixed Gram entries plus rational product bounds/cross-differences;
the rational stationary, nonreversible four-state witness, 81 increment
pairs and physical power arithmetic; and 18 Gaussian radial moments,
3 geometric coefficients, 81 quartic and 648 differentiated quadratic
cancellations. The terminal replay used the exact packet bytes. Different
model results or actual large-volume conditional laws are not inferred
from these fixtures.

With Lean 4.36/mathlib, invoke each final Lean path from the toolchain
project via:

    lake env lean -t0 -DwarningAsError=true <absolute-packet-path>

Strict exit 0 on ExactExterior163.lean (4 declarations),
StationaryCoupling163.lean (8), StrongFiberQuartic163.lean (6).
Only propext, Classical.choice, and/or Quot.sound reported; no sorryAx.
Initial local imports Mathlib/Mathlib.Data.Real.Basic lacked cached
objects and one exact constant needed explicit rational type; replaced
with cached rational imports/type and reran the final bytes. There is
no mechanized proof here of the analytic conditional probability laws,
spectral calculus, Gaussian comparison, or continuum statement.

The project index was regenerated and checked with
    python3 -I -B docs/maintenance/research_index.py
    python3 -I -B docs/maintenance/research_index.py --check
in a renderer workspace with the exact repository path inventory and
title-equivalent heading files for unedited research entries. It is not
a scientific source or Lean input workspace.

## Independent internal AI review and scope

- [Stationary comparison](stationary_heat_coupling_audit163.md):
  midpoint innovation identity, dyadic summation and source invoice.
- [Exact exterior transport](exact_exterior_transport_audit163.md):
  reviewed preliminary proof and exact checks; final wording preserves
  Gaussian curl randomness explicitly.
- [Fixed-coordinate jets](one_link_jets_audit163.md):
  cutoff, Fourier and trace jets; final proof spells out the two signed
  resolvent-shift cycles separately as requested.
- [Quartic fiber](fiber_quartic_audit163.md) and
  [mass tangent](fiber_quartic_source_audit163.md): genuine conditional
  expansion and normalized source differentiation; final quartic note
  states the separate probability of strong-exterior failure.
- [Smooth-representative heat](smooth_representative_heat_audit163.md):
  exact path comparison and new high-tail price. No marked derivative
  transfer or projector equality.

These are independent AI audits for analytic scope, not third-party
human refereeing. The real centered \(q_{\rm poly}\) slow/angle covariance,
the corresponding source mismatch in a stationary comparison, and all
full D06 requirements remain open. No G, score, ownership or route edit.

