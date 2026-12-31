# Independent calculations

Run from this directory with Python 3.12 and NumPy. The scripts
raise on failure even with optimized Python. They never write to
the Lean tree and supply no premises for the kernel replay.

```sh
set -e
for name in ap source rows limits scales
do
  python3 -I -B -W error -u "check_$name.py"
done
```

## Constant SU(2) links

[check_ap.py](check_ap.py) constructs the twelve-component Wilson
blocks in momentum space on a $4^4$ lattice with four AP seams.
The four cases are the identity, a flat Cartan holonomy and two
noncommuting perturbations. The plaquette admission check uses
the factor $240^2$. The Cartan case has eight numerical zero modes.
The positive-mass singular-value floor, the overlap circle,
skewness with momentum reversal, phase of the determinant and
the volume barrier are tested on 3,072 modes per case.

For each $m=1/8,1/32,1/128$ and $t=m/3,m$, three short times
test the operator error and three longer times also test a
subtracted bilinear with the common vacuum at $m$. There were
72 comparisons of each kind. The largest short-time norm was
0.2682. The largest longer-time bilinear difference divided by
the reference vacuum was $2.928\times10^{-13}$. The small
long-time numbers are close to floating point resolution.
This calculation samples the spectrum and checks the scale of
the comparison. It neither determines the Pfaffian sign from
a square root alone nor evaluates the gauge integral.

## Exact sources and paired forms

[check_source.py](check_source.py) computes with four modes,
rational rotations and rational heat eigenvalues. It evaluates
the active Fock insertion and a separate ordered Pfaffian
expansion, including repeated letters and multiple contractions.
The three rotations, three pairs of heat eigenvalues, four
source factors and 341 words of lengths zero through four give
12,276 exact equalities. Dropping the contact corrections,
omitting the active scaling and scaling after ordering fail
756, 804 and 804 comparisons respectively.

[check_rows.py](check_rows.py) uses small Gaussian integers in
exactly representable ranges. Of 1,920 cases, 640 were forced
singular and 1,271 had a nonreal quadratic value. Omitting
conjugation failed 1,262 cases. A separate rank-one matrix
gives equal first rows but answers 1 and 2. This isolates the
need for both row evaluations without assuming any symmetry.

## Sign and scales

[check_limits.py](check_limits.py) integrates 15 finite tilted
sums with Gauss–Legendre quadrature. The direct endpoint change
and the weighted connected responses agree within
$5.27\times10^{-16}$. Adding a constant to the observable
changes the response by at most $2.22\times10^{-16}$.
Dropping the derivative of the denominator produces an error
up to 0.7212. The budget in this check is fitted to the finite
sample. The missing uniform physical estimate cannot be inferred
from it. Separate controls exercise fixed-family thresholds and
disjoint sets of frequent heat slopes.

[check_scales.py](check_scales.py) uses exact dyadic arithmetic
for $a=2^{-2r}$ and $m=a^{3/2}$. It checks 2,715 strict
lower bounds on the logarithmic vacuum ratio, 780 choices of
coefficient cost and slope with matching insufficient-slope
controls, and six large depths for the fractional area gain.
The scale extrapolations in [the proof](CommonScale.lean) do
not rely on extrapolating these finite samples.
