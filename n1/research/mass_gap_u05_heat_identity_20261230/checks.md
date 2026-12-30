# Independent finite calculations

Run from this directory with Python, NumPy and SciPy. I used
CPython 3.12.14, NumPy 2.3.5 and SciPy 1.17.0.

```sh
set -e
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
for part in heat minors local path
do
  python3 -I -B -W error -u check_$part.py
done
```

The deterministic runs on 30 December 2026 UTC gave the following
results. Rounding can depend on the numerical libraries.

* [Eight modes](check_heat.py). Direct exponentials on the
  256-dimensional occupation space and a separate Berezin
  calculation agreed for all 256 increasing words in 144 cases
  with both raw and ordered readings. That is 73,728 coefficient
  comparisons. The maximum absolute error after division by
  the top coefficient was $3.55\times10^{-15}$. There were 11
  cases with zero vacuum to numerical precision. The normalized
  top coefficient was one there. Omitting the scalar, dropping
  the degree factor, dropping contacts, reversing the contact
  sign, exchanging the mass and heat exponentials or transposing
  the kernel each gave a maximum error of at least 0.703.
  These are self-dual model matrices and include negative masses.
* [Minors](check_minors.py). 51,832 word comparisons in dimensions
  one through ten, including singular matrices, close pairs,
  reversed words and repeated slots. Fifteen phase perturbations
  recovered the remaining pair count to within $10^{-8}$.
* [Wilson cells](check_local.py). The $4^4$ torus has 3,072 spin
  and colour modes. The plaquette witness
  $240^2(2-\operatorname{tr}P)$ was at most 0.1755 to displayed
  precision. The flat holonomy Fourier check through degree 16
  had maximum error $6.66\times10^{-15}$. Using periodic spin
  instead gave 6.27. The gauge check on noncommuting links gave
  $4.88\times10^{-15}$. A distant perturbation changed none of
  the first three modes at the origin and changed a higher mode
  by $5.6\times10^{-5}$. For 66,625 scalar samples the largest
  error divided by the theoretical bound was one.
* [Path response](check_path.py). On an atomic ensemble of 23
  flat holonomies compare a normalized complex observable made
  from a loop and the vacuum mass derivative per site. In 20
  cases, 128-point Gauss–Legendre integration of the connected
  response and the direct endpoint difference agreed to within
  $6.34\times10^{-15}$. Dropping the response or the starting
  residual gave differences as large as 0.2 and 0.178 respectively.
  This test uses discrete weights. It does not sample the Haar
  integral.

None of these scripts supplies a premise to the Lean proof or a
continuum extrapolation.
