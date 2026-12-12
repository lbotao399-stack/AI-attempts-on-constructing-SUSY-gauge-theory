# R171 exact and Lean replay receipt

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana,
native ChatGPT Astra. Immutable input abbd3db4a9f845e80dd41d786eb95eb55d5513ac.
Frozen D06 criterion 496b64b7c802cf87e13431a8b22630ea45a352a2.

Isolated command, executed successfully on the complete final script:
    python3 -I -B verify_centered_seam171.py

It passed 8,125 symmetric hinge identities, 729 exact rational SO(3)
tensor hopping-rank cases, 1,700 rational score tail tests, 7,199
closed no-winding seam signs, 162 flat Wilson momenta, 729 zero-sum
angular projection cases, and 3,276 bounded low-product examples.
The sharp flat AP/P and all-AP paired counts are exactly 12 and 0 at
N=3 and v²=2. The rational fixtures do not test an interacting measure.
Separate supporting exact checks are listed in the independent review.

Strict Lean 4.36/mathlib command actually run:
    lake env lean -t0 -DwarningAsError=true <absolute file>/CenteredSeam171.lean

Seven declarations passed. Includes the actual finite-dimensional
rank-intersection step supporting the singular rank comparison, the
paired arithmetic, the symmetric hinge scalar identity, finite-sum
angular cancellation, Poisson scalar normalization, strict flat
comparison and low-smoothing product recurrence. Only standard
axioms (propext, Classical.choice, Quot.sound), no sorryAx or
placeholders. A draft unused-binding linter and a script newline
encoding error were corrected before the final isolated replay.
This is not a mechanization of spectral tails, Wilson Gibbs forms,
the continuum or the independent analytic proofs.
