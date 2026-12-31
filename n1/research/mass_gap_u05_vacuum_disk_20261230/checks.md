# Independent finite checks

The five scripts run from this directory. I used Python 3.12.14
and NumPy 2.3.5. They are independent of [Lean replay](replay.md).

```sh
set -e
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
for part in contacts positive disk links volume
do
    python3 -I -B -W error -u check_$part.py
done
```

## Exact arithmetic

[Contacts](check_contacts.py) evaluates oriented complementary
Pfaffians on integer kernels with two through eight slots,
including eight fixtures forced to be singular. A direct word
recursion subtracts contractions even between different bilinears.
It enumerates repeated slots, prefixes of both parities and
products past saturation. The independent coefficient and prefix
checks made 2,016 comparisons. Ordering pairs separately gave
62 differences, detecting the change in convention.

[Positive polynomials](check_positive.py) tests 713 rational
spectral profiles and six mixtures. Zero and unit factors are
included exactly. It checks degree selection, fourth powers,
the two-step lower bound, the binomial lift, pressure and the
lower-tail transform. Three controls exhibit limitations of
inferences from imaginary roots, the missing first coefficient
and fixed-order estimates.

## Complex roots and finite links

[Disk](check_disk.py) uses 66 synthetic mixtures with positive
coefficients and 6,072 complex evaluations. The first root was
tested against the positive reference and the root product
bound. Relative polynomial residuals were required below
$2\cdot10^{-10}$. Of the mixtures, 65 showed a root with real
part of magnitude above $10^{-5}$. The exact counterexample
in the preceding script uses $1+4z^4$ and $(1+i)/2$.
The synthetic examples carry no SU(2) realizability assertion.

[Links](check_links.py) builds five fields on an actual $2^4$
lattice using the [spin and color conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/check_interface.py)
and the [original charge orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/check_chiral.py).
The cases include the identity, a commuting toron with exactly
shifted AP momenta, a perturbation of that toron and two small
noncommuting fields. The strict plaquette test at the identity
lies inside the positive collar. The script diagonalizes the
Wilson kernel, checks skewness and the Ginsparg–Wilson circle,
and compares direct Pfaffians to multiplication of the
observed spectral quartets. It observed nullities
$0,8,0,0,0$ with rank tolerance $10^{-11}$. The periodic-seam
control at the identity is singular.

All 45 pencil evaluations, 20 pressure evaluations and 90
perturbation inequalities passed. The pencil tolerance was
$3\cdot10^{-11}$ times the larger of one and the target magnitude.
This is an absolute tolerance on small values. The rank checks
also use the exact momentum description of the toron to classify
its zero modes. These finite tests cannot detect every small
relative error of a tiny Pfaffian.

[Volume](check_volume.py) treats commuting AP fields directly
in momentum space. A convolution in log space computes the
retained share, with exact unit probabilities handled separately.
All 42 laws on $4^4,6^4,8^4,10^4,12^4$ boxes passed the
count, partition, monotonicity and truncation tests. The largest
tested cutoff order was 79 and the largest finite log share was
approximately $-30.64446$. At $n=2$ the script checks that the
eight-neighbor trace changes. None of the link checks samples an
interacting gauge ensemble or establishes a limiting estimate.
