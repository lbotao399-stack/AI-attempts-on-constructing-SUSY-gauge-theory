# Independent finite checks

Run from this directory. The recorded run used Python 3.12.14,
NumPy 2.3.5 and SciPy 1.17.0.

```sh
set -e
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
for part in interface mass chiral response half
do
    python3 -I -B -W error -u "check_$part.py"
done
```

All five passed. These are finite checks of formulas and code
paths, separate from [the proof replay](replay.md).

* [Wilson stencil](check_interface.py). Test the antiperiodic
  signs, sitewise gauge and reflection laws in all four axes on
  tori of side 2, 4 and 40. The minimum observed change when
  removing antiperiodicity in the winding test was 0.892. On
  the large torus a perturbation away from both interface
  strips changed an interior trace while preserving the tested
  interface traces. Side two checks seam bookkeeping only.
* [Relative source bounds](check_mass.py). Eight-slot
  charge-compatible matrices on the overlap circle.
  The run checked 21,840 source cases, including five singular
  matrices and 45 tests of triangular reduction. These matrices
  test the algebra, independently of the gauge distribution.
* [One site](check_chiral.py). Construct the sharp overlap
  matrix from links on a $2^4$ torus, averaging over sites
  and a reflected pair of fields. At masses 0.01, 0.08, 0.19
  and 0.25 check the vacuum chord and normalization of the
  chiral trace. The test includes direct oriented minors at
  mass 0.19 and detects omission of the contact subtraction.
* [Response](check_response.py). Use flat commuting
  holonomies on sides 4 and 12 with a scalar probe and fixed
  discrete weights. Compare direct differences of normalized
  endpoints, integrated covariances and the grouped harmonic
  expression. The ten paths reached an absolute response of
  0.1483. Seven truncation depths check the coefficient bounds,
  including zero. This checks the sign of the sufficient test.
  It cannot measure the interacting large-volume deficit.
* [Moving plane](check_half.py). Exact rational arithmetic on
  noncommuting ordered factors checks the product identity
  and differences of orders 1 through 14. With the prescribed
  cubic loss in the toy sum, the half-step errors were
  approximately 2.7, $2.7\cdot10^{-8}$, $6.5\cdot10^{-16}$
  and $1.7\cdot10^{-24}$ for 8, 16, 32 and 64 sites.
  A cutoff-dependent alternating profile has an exact
  two-step period while its one-step error stays at two.
  Smooth fixed tests are essential to the gain argument.

None of these checks estimates a continuum rate for the
physical gauge ensemble.
