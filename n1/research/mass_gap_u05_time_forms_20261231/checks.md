# Independent finite checks

The five scripts require Python 3.12 and NumPy. They are separate
checks of identities, signs and hypotheses. They supply no inputs
to the formal proofs.

```sh
set -e
for name in trace seam chords motion adjoint
do
  python3 -I -B -W error -u "check_$name.py"
done
```

* [Twisted trace](check_trace.py) evaluates the top exterior
  coefficient with random integral skew couplings at even ranks
  2 through 10. This checked 66,429 partitions and 127,412
  repeated-generator products, plus mixed linear combinations.
  Removing the twist changed 16,206 answers. An odd-rank
  example also failed the inapplicable identity.
* [Half-period swap](check_seam.py) uses the Fourier construction
  of [the massive tests](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/73ba7284cbb80b0428348da9557c168db78d3c1d/n1/research/mass_gap_u05_massive_reflection_20261231/check_ap.py). It computes the
  position-space skew kernel at four constant SU(2) backgrounds
  on a $4^4$ torus, including noncommuting links. Two samples use
  mass zero and two use $0.04$, including the flat Cartan
  holonomy at positive mass. For contractions with and without
  the on-site subtraction, all 336 swaps agreed to a maximum
  absolute error of $1.09\times10^{-15}$. Changing the block order
  produced 45 discrepancies above $10^{-8}$ on odd pairs.
  This tests specific configurations and does not estimate a
  Haar integral or the interacting face response.
* [Thermal chords](check_chords.py) checks 2,510 exact rational
  chords, 90 reversed endpoints and 13,400 entries with finite
  convexity defects. A parabolic sequence demonstrates why the
  error can grow quadratically in the chain length. A rising
  affine sequence requires the other endpoint.
* [Real shifts and bumps](check_motion.py) tests 1,024 rational
  shifts with 1,008 failures of the unpermuted axis convention.
  A purely imaginary test kernel on three points is probed
  on 30,375 samples with shrinking supports, starting from a
  tuple with two equal times. The final normalized defect was
  $5.25\times10^{-6}$. Each radius controls its own defect.
  Monotonicity across radii is unnecessary.
* [Quotient adjoints](check_adjoint.py) uses noncommuting
  transfer matrices and an invisible coordinate. The two
  adjoints have different squares on 45 tested labels but
  give the same matrices on 18 words. The check includes
  positivity, Hermiticity, null labels in arbitrary slots,
  2,916 translated pairs and a deliberately incorrect adjoint.

The proof and all finite checks use the same reversal convention.
The finite models illustrate the role of each assumption. They
cannot determine the continuum existence question.
