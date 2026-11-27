# Replaying the sufficient temporal-sector Wilson gap check

From a directory containing the pinned files, run:
```sh
python replay_exact_holonomy.py expanded_with_two_rows.json frontier-700007-128.npy frontier-700050-32.npy
```
Python 3.10 / NumPy 2.2 suffices. The CLI accepts paths, checks the SHA-256
of every input against constants, and emits JSON only. It does not update
files, simulate a field, or run a Ward/Pf solver. The calculations underlying
the companion receipt were run with the prior local harness on 2026-11-27
at 02:51:24 UTC.

## Mathematical scope

For each temporal line let a be the absolute scalar part of its normalized
SU(2) holonomy. Over 216 lines take the minimum a. The time direction is
antiperiodic for fermions, length 6, and acts by adjoint SU(2). Its smallest
allowed absolute phase is (pi-2 arccos(a))/6 = arcsin(a)/3; the other Wilson
Laplacian directions are positive semidefinite. Thus
Re D(m) >= (m+1-cos(arcsin(a)/3))I. At m=-1/n the temporal lower bound is
strictly positive exactly when a^2 > 1-[4(1-1/n)^3-3(1-1/n)]^2 for
n=2592 or 5184: cos of triple angle and monotonicity on the relevant range.
This iff concerns the **temporal sufficient test** only. It is not an iff
for invertibility, accretivity, or positivity of the full Wilson operator:
spatial terms may rescue fields that fail the test. The strict test gives no
Pf sign crossing on the path to positive mass, with conventional inherited
orientation. It does not transfer to another operator, a physical tuned
window, a target ensemble, or a Ward sign of a nonlinear mean.

Matching sources: raw Wilson seam/forward-backward projectors in ward_sample.py
L23–43, scalar mass in L46–63 and 117, of local pinned archive source SHA
888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d.
Array indexing matches wilson_gauge.py L20–26, SHA
fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e.

## Provenance and denominators

The pinned geometry input is the existing finite numerical reconstruction
from archive ward-a8-first.rows.gz (SHA
d9eabbd0014c470155659e30e36ffc57965a48836cda7ce9549795441a8ae806,
Git blob 84517fb0f2bbee85448c02a056afdde503800a7b). Its 1,472 rows identify
accepted/residence positions on 46 reconstructed checkpoint blocks,
512 at beta 4 (16 blocks) and 960 at beta 8 (30 blocks). Excludes all
initial conditions and unrecovered archive rows. The script tests each saved
binary64 scalar without epsilon using strict squared rational comparison.
At beta 8, 56 of 960 pass at m=-1/2592 (previous more conservative temporal
screen: 14); 101 of 960 pass at m=-1/5184. At beta 4, 0 of 512 pass either.
These are numerical-screen counts, not 56 exact field identities or 56
pointwise weight receipts.

For the two separately persisted archive batch endpoints (seed 700007,
step 128; seed 700050, step 32), exact arithmetic on binary64 link dyadics
checks all 216 temporal holonomies after normalization. The normalization
of positive link lengths cancels in a^2 for each product. Both satisfy the
strict negative-edge cutoff (and already passed the previous screen).
Exact applies to the persisted replay field, not custody of original arrays.
These same seed/step endpoints are valid keys for native endpoint/base
absolute weights, but no endpoint weights are imputed onto interior rows.
