# Exact v4.32 verified matrix, row and seam suppliers

Same exact compiler/mathlib pin and isolated LEAN_PATH as REPLAY-RECEIPT.md. Commands used `timeout 60 ... lean -j1 --trust=0 -DwarningAsError=true -o UV20Seam.olean UV20Seam.lean > seam-replay.log 2>&1`, and `timeout 90` with corresponding names `UV20MatrixGaussian`/`matrix-gaussian-replay.log` and `UV20Row`/`row-replay.log`. Each final command returned STATUS=0, no warnings/errors. Printed axioms are subsets of propext, Classical.choice, Quot.sound, no sorryAx; seam sign^12 proof axiom free. Exact source/log/olean hashes in VERIFIED-ADDENDUM-SHA256.txt.

These prove:
- AP seam relocation pointwise per cyclic coordinate for any period and cut; scalar determinant factor on 12 components per site equals one. Not yet full native H,D conjugacy.
- Positive noise joint precision exact determinant-one shear and rectangular coarse/fine read maps, without any inverse of M (physical overlap matrix). Not yet native Paper.Grassmann source equality or normalized partial noise integration.
- Exact orthogonal block row coisometry on a generic cell/digit chart, literal 81 digits with weight1/9, and spin/charge rectangular transport identity for any sitewise spin matrix. Actual UV20 orthogonal path matrices are a direct mathematical instantiation; native ZMod reindex and Paper corner transport formal adapter remain pending.

Other candidate files UV20ZModCoordinates, UV20PaperTransport, UV20Gaussian, UV20GeneralPushdown, UV20RectangularAverage, UV20OrientationNormalization are not included as verified proofs. Isolated author Grassmann exact source timeout150s; targeted-import variant with same proof bodies timeout120s. UV20ZModCoordinates timeout90s. Shared official author build alive under D01; no duplicate heavy builds or false proof claims.
