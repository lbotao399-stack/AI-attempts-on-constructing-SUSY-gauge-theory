# R166 native exact replay and analytic scope receipt

D06 Issue #300 / PR #303, Renko6626, original Wilson–Majorana.
Parent 1556255a724f3fecfb8132915f79cfef0457a1c2, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Independently attributed
native internal mathematical reviews; no Codex or human referee
claim. Verified 329 local immutable scientific and index inputs
against the exact parent.

Executed with isolated Python and exact arithmetic on final files:
    python3 -I -B verify_true_singleton_tensorization166.py
    python3 -I -B check_overlap_tensorization_geometry166.py
    python3 -I -B verify_two_color_schur.py
    python3 -I -B audit_two_color166.py
    python3 -I -B verify_actual_center166.py
    python3 -I -B verify_covariant_quaternion166.py

All passed. The tensor fixtures include 3,712 translated arc splits
and the separate 19,193 proper-arc cuts/6 cyclic covers/41 projection
angles. The geometry fixtures cover all six F4 pairs, 24 lifted
graphs, six modular ranks, 486 exact Bloch fixtures, and separate
12 flat-kernel and 96 endpoint certificates. The true-center roster
is checked on the infinite stencil and even tori N=4,6,8,10; the
covariant trace jet is independently exercised on 1,296 exact
rational oriented quaternion cases.

Actual Lean 4.36/mathlib:
    lake env lean -t0 -DwarningAsError=true <absolute-packet-path>

Final bytes exit zero for TrueSingletonTensorization166.lean (4),
TwoColorSchur166.lean (4), and ActualCenter166.lean (5).
Only standard propext, Classical.choice and Quot.sound axioms;
no sorryAx. This checks finite algebra, not the entire analytic
conditioning, spectral or continuum theorems.

Separate analytic [tensorization](strong_mask_tensorization_audit166.md),
[flat Schur](two_color_diffusive_schur_audit166.md), and
[true retained counterexample](actual_retained_schur_audit166.md)
reviews passed. The last final proof only clarifies which first-color
edge has the five other plaquettes. The sharp gap failure is a
one-link retained diffusion statement under the former first strong
condition, not a whole route or typical-exterior obstruction.
The science index was regenerated and checked using the actual path
roster with title-equivalent stubs, separated from exact science inputs.
No first-band closure, new G entry, ownership or score change.

