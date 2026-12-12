# R172 exact and strict Lean replay

D06 Issue #300 / PR #303, operator Renko6626, original Wilson–Majorana.
Exact input 819da2414083d24bdc9bfaa2db5f4513d02b82bc; frozen
criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Native ChatGPT Astra.

The completed isolated standard-library replay command was
    python3 -I -B verify_oriented_soft172.py

It passed 8,748 exact skew derivative/relative trace fixtures,
including 2,940 singular ones, 11,664 exact rational upper bounds
for the paired weighted response, and 1,194 exact count and
rank-two zero-fixture budgets. The finite tests use scaled
derivatives to avoid dividing by zero or by irrational
normalization factors. It also checks 31 exact thermal holonomy
mode counts and the two-phase normalized angular difference 3/16.
Rational comparisons for the S_2 tests
majorize the smooth spectral factor; they do not integrate a
Wilson gauge law.

Separately executed with SymPy 1.14.0:
    python3 -I -B verify_weak_curvature_mass172.py

24 exact original AP/P noncommuting Wilson eigenvectors and
unit mass tangents passed, including zero and both nonzero
signs of the soft eigenparameter, with exact AP phase cancellation.
The configurations are actual finite-field stencil examples, not
annealed sampling.

Actual strict Lean 4.36 + mathlib:
    lake env lean -t0 -DwarningAsError=true <absolute file>/OrientedSoft172.lean

Nine named declarations passed without sorryAx or custom axioms:
the exact scalar spectral difference, two geometric count
bounds, weighted Hilbert–Schmidt scalar inequality, the
rank-two zero price, and general finite matrix cyclic
commutator/relative anticommutator identities, the flat twisted
mass floor and the normalized held sign response. A draft strict
unused-tactic linter was fixed. Printed
dependencies are only propext, Classical.choice and Quot.sound.
The proof scripts do not mechanize the actual Wilson stochastic
measure or a source limit. Analytic and scope review is separate.
