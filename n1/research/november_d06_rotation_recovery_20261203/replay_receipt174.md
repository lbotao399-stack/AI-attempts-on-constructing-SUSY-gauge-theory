# R174 exact and strict Lean replay

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana,
input 916dea17d4d69fc5301e27347208a7e4b4c6fd45. Native ChatGPT Astra.

Executed isolated Python / SymPy 1.14.0:
    python3 -I -B verify_orbit_capacity174.py

Passed 143 exact Cayley degree tests, 12 actual SU(2) rebase/transport
and one-axis projection tests, 4,950 exact dyadic capacity cells,
and 1,023 finite sign splice fixtures.
The auxiliary one-dimensional dyadic test has energy 3/(2k) per
positive side, not a measured Wilson gap.

Executed actual installed Lean 4.36/mathlib:
    lake env lean -t0 -DwarningAsError=true <absolute file>/OrbitCapacity174.lean

Six named declarations passed, including the degree bound for
cleared modes, scalar Cayley identity, dyadic capacity cell, two-sign
variance, finite gap test and sign splice adjacency. No sorryAx, placeholders or custom
axioms; reported dependencies are only propext, Classical.choice,
and Quot.sound. This does not mechanize the infinite-family
analytic coarea, Haar or signed-orientation statements.
