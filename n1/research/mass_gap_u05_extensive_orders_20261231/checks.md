# Independent controls

From this directory run the following commands. My versions were
Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0 and mpmath 1.3.0.

```sh
set -e
for check in flat haar links table paths
do
  python3 -I -B -W error -u "check_$check.py"
done
```

* [Flat shifts](check_flat.py) tests the telescoping inverse on
  32 even cycles, periodic and odd controls, and the four-dimensional
  AP momentum spectrum on nine boxes through $64^4$. At $n=64$,
  $n\sigma_{\min}$ is about $3.1441$.
* [Haar geometry](check_haar.py) checks 1,755 pairs of rational
  points and 121 radii down to $10^{-30}$ using the independent
  spherical cap formula $(\theta-\sin\theta\cos\theta)/\pi$.
  Antipodes give a negative control for dropping the cap condition.
* [Actual AP fields](check_links.py) constructs five sets of SU(2)
  links at $n=2$ and builds the dense spin and color matrices. It
  checks the perturbation estimates and compares 20 direct
  recurrences with spectral evaluation via the regularized beta
  function. All 30 cuts also test the tail and Pfaffian. A commuting
  holonomy has eight zero modes. The periodic identity has twelve.
* [Ordinary moments](check_table.py) uses two commuting sectors,
  three mixtures and seven depths. For a momentum and color with
  Wilson scalar $w$, squared sine sum $q$, energy $E=\sqrt{w^2+q}$
  and finite sign magnitude $h$, the oriented quadratic factor is
  $(t+(1+h w/E)/2)^2+h^2 q/(4E^2)$. The ordinary source is $tI$.
  The calculation integrates the two polynomials before dividing,
  and tests all 97 orders. At depth 32,000 even a largest relative
  error below $10^{-45}$ can coexist with an absolute error above
  one. It also tests the formal scalar budget on 45 examples.
* [Order quantifiers](check_paths.py) tests caps, diagonal filling
  and 64 synthetic spikes. Take $n=2^k$ and
  $Z(m)=1+n^{n^2}m^n$. The ordinary polynomial is
  $(1+t)^p+n^{n^2}t^n(1+t)^{p-n}$. Every fixed order eventually
  lies below the spike and has coefficient at most $n^{7j}$.
  Every extensive order eventually lies above $n^2$ and has
  coefficient at most $n^{9j}$. But order $n$ violates every
  fixed exponent as $k$ grows, and the nearest zero has modulus
  $n^{-n}$. This example uses positivity, evenness and the
  contact transformation alone.

The synthetic polynomial is a test of a proposed inference. It
does not describe an SU(2) gauge measure. The matrix and mixture
calculations do not evaluate the full Haar integral. None of these
computations is a hypothesis of the [Lean proof](Result.lean).
The [verification record](replay.md) documents the kernel replay
and the separate mutation tests for the retained-build audit.
