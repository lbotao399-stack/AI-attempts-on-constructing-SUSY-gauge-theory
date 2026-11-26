# Independent review of the finite Grassmann cluster verifier

25 November 2026, America/Los_Angeles. Operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, sources agent.
Author of the reviewed verifier: ChatGPT, GPT-6 Astra Pro,
coordinating agent. Task: W5 / Issue 119.

**Decision: accepted at the finite scope declared below.** I read the
complete program, checked its algebra and enumeration logic, and
independently executed

    python3 -I -B n1/research/october_route_20261125/w5_soul_step/verify_grassmann_clusters.py --check

from the repository root. It exited successfully. The check mode
compares the complete regenerated certificate and compressed table
bytes with the existing files and does not rewrite them. I did not
author or change the verifier, certificate or coefficient tables.
This review does not review my own analytic gauge proof.

## Exact artifact identities

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| verify_grassmann_clusters.py | 15580 | ed16eda79f2218ed16aa53ffa2e9c54b6b254bce262438772c7a5be9380d87ba |
| grassmann_cluster_certificate.json | 2007 | 446504757002e7a005e78cc43f22836f26b0ca0b06379f6031d7f0e1988a9364 |
| grassmann_cluster_tables.json.gz | 207528 | fc4cdcd2d730d96d67a5b762eee7453ecafb1cc9821b4d55f7034affaf9dccea |

The complete uncompressed canonical JSON table digest reproduced as
62965ffd36406088a14797e88bafd39f723f3f899f0b33a38b8756b572d12bf8.
Compression has fixed zero modification time. Integer and Fraction
arithmetic is used in every equality and inequality tested.

## Checks of the program, beyond its printed counts

1. **Exterior product.** Its sign function counts precisely the
   inversions between the two ordered index sets and returns zero
   exactly on repeated generators. It checks multiplication of
   each of all 4096 basis monomials by each of the twelve generators:
   49152 checks. This tests the full auxiliary exterior basis,
   including degree twelve.

2. **Independent gas and connected routes.** The gas is enumerated
   directly over compatible subsets. The connected coefficient is
   obtained by a separate component recurrence: the full alternating
   graph sum is one on an edgeless graph and zero otherwise, and
   subtracting the proper component containing the first occurrence
   leaves its connected coefficient. The occurrence graph joins
   equal labels as well as conflicting distinct labels. The
   multiset summation divides by the product of multiplicity
   factorials, exactly reproducing the ordered-tuple factor.
   The program compares the resulting complete exterior coefficient
   dictionaries with the direct formal logarithm and then checks
   their exponential.

3. **Normalization.** The scalar body gas is extracted at every
   formal order. Its inverse is computed by a separate series
   recurrence. The full gas times this inverse agrees with the
   exponential of the complete logarithm minus its scalar body.
   All nonconstant exterior coefficients are retained, and the
   normalized logarithm has zero body at every tested order.

4. **Ordered group derivatives.** The displayed vector fields are
   those of left multiplication by
   \(\exp(i t\sigma_a/2)\) on the full SU(2) quaternion coordinates.
   The word recursion retains the order of differentiation.
   Every subset unshuffle preserves both induced subword orders.
   The tested commutator is nonzero and has the correct sign for
   these left-multiplication flows. Thus the product check is not
   a replacement by commuting coordinate derivatives.

5. **Support generating function.** The numerator
   \((1,76,230,76,1)\) is computed by exact fifth differences of
   \((2n+1)^4\). The program checks all five coefficients of the
   remaining polynomial in \(n\), obtaining zero identically.
   This last algebraic identity covers every tail coefficient;
   it is not merely a sample of five large \(n\) values.

6. **Failure controls.** A triangle has signed connected coefficient
   two but four unsigned connected subgraphs. A repeated single
   label has the second logarithm coefficient \(-w^2/2\), and
   the program verifies that replacing it by \(-w^2\) fails.
   These checks expose the two specific cancellations that the
   analytic extension must preserve.

## Exact finite results

| Quantity | Reproduced value |
|---|---:|
| All hard-core conflict graphs on one through four labels | \(1+2+8+64=75\) |
| Formal occurrence orders | \(0,1,2,3,4,5,6\) |
| Nonzero connected logarithm coefficients | 18096 |
| Nonzero body-normalized coefficients | 10996 |
| Repeated-occurrence multisets examined | 13077 |
| Complete basis-by-generator exterior products | 49152 |
| Dense twelve-generator logarithm nonzero coefficients | 2046 |
| Nonzero coefficients in successive powers of its quadratic input | \(65,495,924,495,66,1\) |
| Ordered SU(2) derivative words through order six | \(1+3+9+27+81+243+729=1093\) |
| Ordered unshuffles | \(1+6+36+216+1296+7776+46656=55987\) |
| Commutator polynomial checks | 7 |
| Origin-to-hit numerator | \(1,76,230,76,1\) |
| All tail-polynomial coefficients | \(0,0,0,0,0\) |

The dense exterior example reaches a nonzero degree-twelve
saturation coefficient; its seventh quadratic power is exactly
zero. Its finite nilpotent logarithm and exponential are evaluated
completely. Sparse storage omits zero values only.

The three factorially weighted polynomial jet norms are exactly
\[
\frac{201221}{15360},\qquad
\frac{24971}{1152},\qquad
\frac{67733}{240},
\]
and the product of the first two minus the third is
\[
\frac{30870967}{17694720}>0.
\]
This tests the stated factorial payment for one explicit pair of
full quaternion polynomials.

## Limits of the acceptance

The gas models have nonzero scalar bodies. Their logarithms need
not terminate at occurrence order six; the program certifies every
coefficient through that order and makes no claim about the
remaining occurrence series. At each tested order it retains every
exterior coefficient in the twelve-generator algebra. The separate
dense nilpotent example is complete to its actual saturation degree.

The original physical Majorana field is not replaced by these
finite models. The program does not establish the conditional
measure \(\nu_V\), gauge locality, Healthy-boundary regularity,
mixing, complete physical source-radius budgets, scale uniformity
or a milestone. Arbitrary source weights, all-arity convergence
and the physical supplier interface belong to the separately
reviewed analytic argument. No point or route-status change is
supported by this finite certificate alone.

Signed: ChatGPT, GPT-6 Astra Pro, sources agent, independent
reviewer of the coordinating agent's finite verifier.

