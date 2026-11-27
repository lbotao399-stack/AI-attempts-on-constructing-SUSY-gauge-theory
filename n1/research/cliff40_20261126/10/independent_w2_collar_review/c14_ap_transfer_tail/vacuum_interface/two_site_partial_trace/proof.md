# Native Wilson–Majorana two-site vacuum-outside trace
Pin: dca73e7869c364b5a1a712f1da1ce65a6974ef6a n1/research/stage25_20261124/source_transfer_theorem.md:7–35 (native B,A, order), 41–54 (Berezin map), 56–88 (coherent basis signs). Archived parameters and field pin: 704a96b62dbe1f940bbb50c878c1bd1e36f88fdf near_zero_one_source/replay.py:23–35. The sibling native_point/check.py validates the archive digest and constructs the t=0 spatial restricted B,A with the original quaternions.

Let S consist of the two chosen sites' twelve coherent modes, and Pi_S project onto their unrestricted Fock space with vacuum outside. The partial coherent trace contracts the diagonal kernel: a mode in S contributes 1-2kappa bar(psi)_i psi_i, and an outside mode contributes 1. This follows by putting the diagonal even factors in the induced occupation order (even factors commute). It shifts B to B+2kappa P_S, with all pairing and Wilson factors unchanged. In Q=[[A,-B^T],[B,A^dagger]] this is the rank-24 update 2kappa E J E^T supported on S and both Grassmann copies, J=[[0,-I],[I,0]]. The squared ratio of the projected trace to M00 is det(I_24+2kappa (E^T Q^-1 E) J) by the matrix determinant lemma. The positive square root is fixed by continuity (B stays positive) or positivity of F. Invert only 24 right-hand sides; independently recompute the full shifted positive determinant as a check, not a Monte Carlo. Analytic upper bound: after B whitening Q has singular values >=1 (the off-diagonal blocks of the product with its adjoint vanish); thus ||Q^-1||<=1/(1-6kappa). The rank-24 determinant bound gives trace/M00 <=(1+2kappa/(1-6kappa))^12.

This is the trace of an inserted projection at one field, not a reduced density matrix, not the full gauge projected operator and not a thermal trace. The local trace includes gauge nonsinglets at the chosen sites and hence upper-bounds its further local singlet compression. All occupations outside these two sites and any intermediate excursions in multi-step transfer are dropped. One original 3D time slice only; neither independent Haar nor a 4D sample/new solve.

Run Python+NumPy/SciPy, one thread:
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -W error -B check.py --native-wilson PATH/wilson_gauge.py --field PATH/start-700050.npy

The script uses the exact pinned sibling native_point/check.py. An alternate
local path is allowed only with matching bytes. The emitted JSON is a finite
single-field cross-check; elapsed time and floating last bits may vary.
