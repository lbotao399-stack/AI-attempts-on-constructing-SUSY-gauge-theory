# Replacing the overlap by a finite polynomial

Use $s=1/a$, $V=n^4$, $p=6V$ and the mass-one ratio
$R=|Z(1)|/|Z(0)|$. To approximate normalized observables one must
pay for the perturbed denominator as well as the numerator. The
estimates below are eventual at each fixed physical period. The
cutoff threshold is independent of the desired power $\ell\ge0$.

## Perturbing the kernel

The [volume bound](volume.md) gives $p R\le s^{19V}$ since
$p\le2^p$. A perturbation of size $\eta$ in operator norm on
the gauge support has drift $p\eta$ in the
[previous minor comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/README.md) at mass one.
The partition error divided by $|Z(0)|$ is at most
$R\,p\eta\exp(p\eta)$ under the stated integrability hypotheses.

* With $\eta=a^{19V+\ell+1}$ this error is at most $a^\ell$.
  The spare power of $a$ absorbs the exponential by
  [`tiny_loss`](TinyLoss.lean). For $\ell=1$ the perturbed
  denominator cannot vanish. In particular [`tiny_disk`](TinyDisk.lean)
  gives a complex zero-free disk of radius $a^{19V+2}$ for the
  physical mass polynomial.
* For [normalized expectations](Normalized.lean) use
  $\eta=a^{38V+\ell+2}$. The [second charge](DoubleCost.lean)
  for changing the denominator gives a total bound
  $6 R^2\,p\eta\exp(p\eta) B\le a^\ell B$ when the weighted
  observable norm at mass one is at most $B$. The denominator
  is bounded away from zero relative to the original, and
  [the margin](ExtraMargin.lean) absorbs both powers of $R$.

## Choosing a depth

Put $Z_H=1-H^2/256$. Use [the polynomial](FiniteSign.lean)

$$
 D_d=\tfrac12\left(1+\gamma_5 \frac{H}{16}
       \sum_{r=0}^{d-1}4^{-r}\binom{2r}r Z_H^r\right).
$$

The [tail](SeriesTail.lean) gives
$\|D_d-D\|\le256(1023/1024)^d$ on the support.
[`depth_enough`](Depth.lean) bounds this by $\eta$ for
$d\ge\lceil1024\log(256/\eta)\rceil$. The [continuity proof](IntegrableCut.lean)
discharges integrability for these finite kernels.
[`all_lengths`](CutAccuracy.lean) therefore compares every
slot word to absolute error $a^\ell$ at the second margin.

For the ordinary powers $Q^j$ take a further [budget](PowerMargin.lean)
of $60V$ in the exponent. Eventually $12V\le s^5$, and
$(12V)^{2j}\le s^{60V}$ for $j\le6V$.
Thus [`finite_moments`](FiniteMoments.lean) needs just one depth

$$
 d\ge\left\lceil1024\left(\log256+
          (98V+\ell+2)\log s\right)\right\rceil
$$

for **absolute error at most $a^\ell$ simultaneously for all
$j\le p$**, including the factorial growth of the raw moments.
The perturbed partition is nonzero. Each table uses its own
integrated denominator. No inverse of a massless field is taken.

Set $\ell=0$. The error of at most one per entry can be
[absorbed](UnitError.lean) in either direction by increasing
the exponent of the path test by one, since $s\ge2$ eventually
and the tested orders are positive. [`FiniteTest`](FiniteTest.lean)
therefore suffices and is necessary for the [same conclusions](orders.md).
The positive-measure link integral remains. The zero-free radius
proved above is much smaller than the fixed-power radius that
would solve the test.
