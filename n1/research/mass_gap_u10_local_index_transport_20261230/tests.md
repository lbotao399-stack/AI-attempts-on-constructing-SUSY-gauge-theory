# Independent numerical and exact checks

Run in this directory. The first three scripts use only
the Python standard library. I used Python 3.12.14,
NumPy 2.3.5 and one BLAS thread.

```bash
python3 -I -B -W error check_exact.py
python3 -I -B -W error check_sectors.py
python3 -I -B -W error check_strata.py
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -I -B -W error check_links.py
python3 -I -B -W error check_flux.py
python3 -I -B -W error check_spatial.py
```

All six passed. Counts are scalar checks, including
individual array entries in the floating point tests.
They do not count independent physical samples.

| Script | Checks | What is varied |
|---|---:|---|
| [Exact](check_exact.py) | 44,732 rational | Tapers, transported matrices, mean and covariance, frozen boundaries, compulsory labels, activation and normalization |
| [Sectors](check_sectors.py) | 12,891 rational | Asymmetric finite laws, mixed factors, signs, radii, all cut positions |
| [Strata](check_strata.py) | 2,294 rational | Increasing ratios, changes of units, noncommuting matrix products, nullities, heights and projection to three observed values |
| [Links](check_links.py) | 278,770 floating point and discrete | Noncommuting quaternions, gauge changes, a central defect, selector failures and a localized projection |
| [Flux](check_flux.py) | 621,943 floating point and discrete | Embedded diagonal flux, nonzero Chern sums, refinement and seams |
| [Spatial](check_spatial.py) | 268,118 floating point and discrete | Fourier averages, positive asymmetric laws, actual polynomial derivatives in a doubled finite model, spectral filters |

## Failure cases checked explicitly

* At precision matrix $((2,1),(1,2))$ the first
  marginal variance is $2/3$. Inverting only the first
  restricted entry gives $1/2$. The larger tests check
  the true covariance of all read columns and include
  examples with a nonzero localized cross term.
* At $\gamma=15/16$ and spectral allowance $61/60$,
  the product including the conjugate Hölder exponent
  is $61/62$ for $p=32$. With $p=16$ or $4$ it exceeds
  one. Thus the normal-square integral is not
  justified at the same margin by those lower powers. The separate
  [fourth moment](fourth.md) choice passes, including
  the strict inequality in the center count. The test uses
  alternating rational bounds for Machin's formula for
  $\pi$ and checks equality at the forbidden endpoint
  $p=27/7$.
* Keeping the sum of two real coefficients fixed
  allows them to grow in opposite directions if one
  of the two probe rays is removed. Two positive
  factors $1+x^2$ give probability $m^4/(1+m^2)^2$
  of index eight at unit probe. The fourth power in
  (44) cannot be increased in this general finite class.
* The height examples include sectors with additional
  pairs in **both** chiralities. Their pure weights
  vanish. Finite joint masses are also calculated by
  collecting powers of the two-mass polynomial
  independently of the probability array. The
  measured variation error and the factor eight
  in (57) are tested with these values.

## Geometry

In [Links](check_links.py) the maximum discrepancy in
the first-order staple formula on side five, at four
successive halvings of the input amplitude, is
$0.0036304,0.000906668,0.00022958,0.0000577554$.
The three ratios are $4.00411,3.94925,3.97503$.
Changing one link to $-1$ in a flat array gives six
central plaquette defects invisible to the skew part.
The chord cost remains nonzero. For the finite selector
tests the counts are

| Side | Large | Deleted weak | Kept |
|---|---:|---:|---:|
| 7 | 12 | 14,394 | 0 |
| 11 | 18 | 21,396 | 66,432 |

A retained secondary row in the latter case actually
reads a large input. The tests also form the full
quaternionic kernel on a finite sample, check the
triangle bound, the paired eigenvalues, the spectral
gap and the polar comparison as radius varies.

In [Flux](check_flux.py) the two conjugate diagonal
lines give second Chern number $-c_1^2$. The script
forms local transport projections, uses the polar
overlaps on the grid and sums all six oriented
first Chern numbers. It checks exceptional wrapping
links in the threefold refinement.

| Side | Flux in order 12, 13, 14, 23, 24, 34 | Second Chern number |
|---|---|---:|
| 30 | 1, 0, 0, 0, 0, 1 | −2 |
| 90 | 1, 0, 0, 0, 0, 1 | −2 |
| 30 | 1, 1, −1, 1, 1, −1 | 6 |
| 30 | 0, 0, 0, 0, 0, 0 | 0 |

The examples are finite tests of formulas and
conventions. They neither diagonalize a full
four-dimensional Wilson kernel nor estimate a
nonperturbative gauge probability. They cannot
certify the compactness, filling or component
arguments. See [formal scope](formal.md) for the
separate Lean results.

## Positive spatial tests

[Spatial](check_spatial.py) works on a finite
Ginsparg–Wilson model with two identical real blocks.
Each block uses a skew off-diagonal operator $A$ between
two chiral spaces, $D=1-(1+A)^{-1}$ there and
$D=1$ on inactive slots. The rectangular dimensions
give indices $0,4,-4$ after doubling. The determinant
on one block is the analytic oriented square root for
the pair at real positive mass, extended from the
origin in the two added sources. The program extracts
its first and second derivatives by complex circular
interpolation with more samples than the degree.

The biased mixtures have nonzero first derivatives
and spatial variances. The log identity (59) passes
and replacing the log derivative by the undivided
second derivative fails. The tests separately check
the commutator identity, three smooth filter widths
and the lower weight after frequency averaging. These
models test the finite algebra. They do not supply the
$SU(2)$ gauge-field estimates in (63).
