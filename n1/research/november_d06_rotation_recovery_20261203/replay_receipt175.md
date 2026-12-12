# R175 exact and strict Lean replay

D06 Issue #300 / PR #303, Renko6626, original Wilson–Majorana.
Exact parent 842b9f9b999fb70c20a69a83a2cc2091f3a39ec4,
frozen catalogue 496b64b7c802cf87e13431a8b22630ea45a352a2.
Native ChatGPT Astra.

Actually executed with SymPy 1.14.0:
    python3 -I -B verify_gauge_fejer175.py

Passed 1,728 exact Fejér polynomial bounds, 72 matrix incidence
intertwiners, 1,024 actually based rational SU(2) four-leaf Wilson
clover site checks, 48 noncommuting static-block anti-commutation
fixtures, the compensated static spin split, and 36 exact oriented
paired inertia fixtures with the physical charge and antiunitary.
These replay the indicated finite tests, not thermal probabilities.

Strict Lean 4.36/mathlib:
    lake env lean -t0 -DwarningAsError=true <absolute file>/GaugeFejer175.lean

Six named declarations checked: ordered Chebyshev endpoint jet
recurrence, scalar Fejér defect, rectangular matrix intertwining,
horizontal norm scalar identity, constant-axis contraction, and
anticommuting matrix square. No sorryAx in the final run; only
standard axioms. The initial local Chebyshev library module had
no prebuilt object, so we replaced the import by the explicit
endpoint recurrence and corrected a strict tactic lint before
the final replay. No full spectral/measure analytic claim was
mechanized.
