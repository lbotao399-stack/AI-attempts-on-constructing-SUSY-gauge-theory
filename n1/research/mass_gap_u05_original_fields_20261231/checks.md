# Five checks of the delicate steps

Run each script in this directory with Python 3.12. The ordinary
Gaussian probe also uses NumPy and the pinned Git tree of the
time-form proof. Each script stops with a nonzero status if a
check fails.

```sh
set -e
for n in centers span tails ordinary interfaces
do
  python3 -I -B -W error "check_${n}.py"
done
```

## Observed on 31 December 2026 UTC

* [Centering](check_centers.py) checked 1,936 matrix words,
  including 1,680 with repeated marks, and 16 full Gram forms.
  Omitting order reversal changed 1,512 cases. Omitting complex
  conjugation of the shifts changed 1,891. These are small
  noncommuting Gaussian-integer matrices in a vector state.
* [Two-sided span](check_span.py) reconstructed 5,488 pairs on
  98 words, including 4,480 non-Hermitian inputs. Omitting left
  conjugation changed 4,492 results. The final two-by-two
  example has equal columns but unequal rows, a nonnegative
  leading diagonal entry and a negative second one.
* [Thresholds](check_tails.py) checked 3,072 generated letters,
  18,432 reflection relations, 555 finite families and 1,665
  cutoff examples. The finite model has signed permutations on
  odd letters and ordinary flips on even letters. There were 37
  failures each for a uniform alphabet threshold and a diagonal
  cutoff, plus 1,369 exact rational chord tests.
* [Ordinary fields](check_ordinary.py) used the verified bytes
  of the [SU(2) Wilson symbols](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a036a5481beaa2db2dd07c7e01931efbf548f18/n1/research/mass_gap_u05_time_forms_20261231/check_seam.py) on four
  four-dimensional backgrounds with four antiperiodic directions.
  It reconstructed the ordinary position kernel by inverse FFT,
  tested its extension against direct Fourier summation and
  evaluated Wick pairings with the one-point subtraction for each
  background. All 576 swaps agreed, with maximum absolute
  error $1.33$ times $10^{-15}$. There were 96 independent
  cross-contraction tests. The subtraction changed 334 outputs
  and an incorrect order changed 54.
* [Sector signatures](check_interfaces.py) compared ten premise
  types and one conclusion against both pinned records in
  [the sector comparison](sectors.md). The 20 single-field
  deletions all changed the matched signature. This is a text
  check. The full Lean type test is in [verify.py](verify.py).

The first three scripts test algebra and quantifiers on finite
models. The fourth includes open color components and fixed
backgrounds to expose signs and contractions. It does not perform
a gauge average or certify reflection positivity. None of the
scripts estimates the unknown interacting terms.

## Why the negative controls matter

* With Gram vector $(1,N)$ the left coefficient error
  $(0,-2/N)$ tends to zero. The value against the first basis
  vector changes from $1$ to $-1$. A bound on the entries is
  necessary when making this inference by continuity.
* Consider diagonal values $a(i,N,m)$ equal to
  $1-3i^2/N$ for $m$ at most $i$, and $-1-3i^2/N$ for later
  labels. Every fixed finite family works eventually. Label
  $i+1$ fails at each period, and the diagonal $N=i$ fails
  even on the first label.
* On an even mesh the values $j(J-j)/J^2$ vanish at the
  endpoints, have chord defect $2/J^2$ and have midpoint
  $1/4$. Merely tending to zero along a moving mesh fails
  to control the accumulated defect.
