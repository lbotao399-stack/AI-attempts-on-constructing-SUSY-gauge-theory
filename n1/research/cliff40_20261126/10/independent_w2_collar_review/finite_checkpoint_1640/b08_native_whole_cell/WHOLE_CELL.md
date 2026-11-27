# Original N6 whole mass cells, fieldwise only
Fixed eps=1/64 rational SU2 field and original #53 source (9862aa2a5fe6493ebf35960501100dab6570dc5f); no simulation. The four saved approximate complement solves are exact dyadic input: exact stencil residual is checked. See FINITE.md in the sibling /tmp/ward-finite-corank2.71KKBE for global QDQ gap, including nonzero Bloch sectors, and fixed-field orientation. This is not an inferred Gibbs denominator.

All four actual native origins 0,21,111,126 are present separately for all 18 observables. Compare COFACTOR_AT_ROOT.md: its singular-only expression is exact at a Pf zero, but is not enough for a whole cell. On a cell use the exact identity
```
P_f D^-1 = c(m) [ L S gamma5 L* Gamma5 + eps^2 f Q (QDQ)^-1 Q ],
P_f = eps^2 f c(m), c(m)=eps^2 sqrt(det(QDQ)) > 0,
```
with QDQ and its determinant on the complement only. The square root is real positive by Gamma5-Hermiticity and accretivity on the fixed Q subspace (the latter rules out a zero; continue to large positive m); orientation is pinned by P_f and f positive at m=0. Charge matrix is included as the right source factor exactly as in the native contraction. The bracket identity extends across f=0 polynomially after multiplying by c. The singular term on N6 is obtained from the period-two Bloch-zero embedding, with the AP factors checked by the root-only certificate. For the regular term, compute the exact original coefficient Frobenius norm independently for each N6 origin and label, then use 12 charge columns with orthonormal source directions: ||Q C^-1 Q|| on those columns in Frobenius norm <=sqrt(12)/gap < 4/gap. This includes ALL sectors. Outward raw boxes are factored by c, which itself lies in [eps^2 gap^7774, eps^2 9^7774] from complement determinant singular values. Multiplying by that common positive interval gives numerically coarse absolute bounds without changing strict signs. D and B form only after averaging the four raw rows, so their factor is c^2.
   
Replay on Mac:
```sh
cd /tmp/ward-finite-cofactor-marks.kOFjNo
OPENBLAS_NUM_THREADS=1 "$HOME/miniconda3/bin/python" -W error -B certify_whole_cell.py \
  /tmp/susy-near-zero-archive.FvCEaK \
  --anchors /tmp/ward-finite-corank2.71KKBE/finite_solutions.npy
```
