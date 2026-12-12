# R173 exact and Lean replay receipt

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana,
native ChatGPT Astra. Exact input 77191d4414e52623f41af7b62be738d2ff8e2772,
frozen D06 criterion 496b64b7c802cf87e13431a8b22630ea45a352a2.

Actually executed using SymPy 1.14.0:
    python3 -I -B verify_oriented_coarea173.py

Passed 48 actual Wilson two-site Laurent rank profiles (both seam
signs, fixed color-plane ranges, adjoint Wilson spin projectors),
15 finite-rank affine characteristic degrees, 360 exact resonant
spin/color zeros, and 250 finite adaptive paired-rank bounds.
Additional independent exact replays are recorded in the review.
These fixtures are not an annealed lattice estimate.

Executed Lean 4.36/mathlib strictly:
    lake env lean -t0 -DwarningAsError=true <absolute file>/OrientedCoarea173.lean

Six named declarations passed without sorryAx or custom axioms.
The finite parts include the fully quantified geometric rank-tax
bound used in the adaptive argument, the real signed-source
normalization interval scalar, link scaling, and selected
finite-matrix scalar/color cancellations. Printed dependencies
were only propext, Classical.choice and Quot.sound. The analytic
spectral, BV, cutoff flow and Haar integration proofs are
separately audited, not fully mechanized.
