# Absolute bounds for the signed lattice numerator

[Guide](README.md) · [Positive mass](MASS.md) · [Exponential loss](PRESSURE.md) · [Fine-link reduction](REDUCTION.md) · [Two-point matrices](PLAQUETTES.md) · [Audit](VERIFY.md)

At a fixed background take $A=CD_m$, where $C$ is the spin charge
conjugation matrix on all components and $D_m$ is the article's
massive overlap. Write $\kappa_N$ for `Paper.massIntegral N`, the
nonzero reference orientation, and put

\[
 I_A(X)=\frac{1}{\kappa_N}\int d\lambda\,
             e^{\lambda^T A\lambda/2}X(\lambda).
\]

For **every** alternating contraction $A$ on this space and arbitrary
complex coefficient vectors $v_1,\ldots,v_k$ the following estimate
holds in the given order.

\[
 \left| I_A\left(\prod_{j=1}^k v_j^T\lambda\right)\right|
 \le \prod_{j=1}^k \|v_j\|_2 .
\]

[`Minor.physical`](ChargeLimit/MinorPhysical.lean) places the actual
$CD_m$ in this class at every regular gauge field, for every seam
choice and real $|m|\le1$. There is no inverse of $D_m$ or lower
bound on its singular values in this assertion. In particular the
estimate applies at zero modes. [`Minor.hadamard`](ChargeLimit/MinorHadamard.lean)
and `Minor.products` cover every length, including zero.

## Proof in the article's Grassmann algebra

1. Every complex alternating matrix on an even-dimensional space is
   $R^T J R$ for the [article pairing](ChargeLimit/SkewPairing.lean).
   In the gluino basis $J=C$. Substitution transforms both the
   Berezin integral and the permutation definition of the Pfaffian
   by $\det R$. Thus $I_A(1)=\operatorname{Pf}A/\operatorname{Pf}C$
   and $I_A(1)^2=\det A/\det C$ for any alternating $A$, including
   singular and non-normal ones. We have $|\det C|=1$. See
   [`Minor.compare`](ChargeLimit/MinorVacuum.lean) and
   [`Minor.det_bound`](ChargeLimit/MinorDet.lean).
2. In an ordered coordinate word remove the first two labels $p,q$.
   Zero both corresponding rows and columns of $A$, then add
   $E_{pq}-E_{qp}$. Its exponential factor is
   $1+\lambda_p\lambda_q$. The constant contribution integrates
   to zero when $p$ is absent from the remaining word. The second
   contribution gives the original integral, with its sign.
   [`Minor.insert`](ChargeLimit/MinorInsert.lean) proves this identity.
   In [`replace_bound`](ChargeLimit/MinorReplacement.lean) the two
   squared coordinate norms removed on the input side exactly pay
   for the added unitary block.
3. [`fill`](ChargeLimit/MinorFill.lean) iterates the replacement.
   Repeats and a final singleton give zero. The resulting full-size
   matrix gives the [exact Pfaffian ratio](ChargeLimit/MinorWords.lean)
   and stays a contraction. This proves the unit bound for coordinate
   words without choosing an ordering of a complementary minor.
4. A [unitary substitution](ChargeLimit/MinorChange.lean) preserves
   the absolute value and the contraction estimate. Apply
   [Gram–Schmidt](ChargeLimit/MinorTriangular.lean) to the insertion
   vectors. Earlier basis directions disappear from the product by
   anticommutation. Each remaining coefficient has absolute value at
   most the norm of that vector. If the length exceeds the dimension
   all terms vanish.

## From the polynomial to a normalized joint test

On the Wilson support use the following single-letter bounds.

| Input label $m$ | $b(m)$ | Proof |
|---|---:|---|
| Either subtracted chiral bilinear | $12$ | [Six from the quadratic part and six from the constant](ChargeLimit/MinorBilinear.lean) |
| $F_{ij}\lambda_\alpha$ for $i\ne j$ | $10^{-3}$ | [Euclidean norm of the full color vector](ChargeLimit/MinorStrength.lean) |
| $F_{ii}\lambda_\alpha$ | $0$ | [Exact alternation](ChargeLimit/PlaquetteReverse.lean) |

With the original mixing matrix $Z$ and output labels $\ell$ put

\[
 B(Z,\ell)=\prod_j \sum_m |Z_{\ell_jm}|\, b(m),\qquad
 R=\frac{\int w(U)\,dU}{\int w(U)(\operatorname{Pf}(CD)/\operatorname{Pf} C)(U)\,dU}.
\]

Here $w$ is the full fine Wilson weight including the cutoff. The
denominator is the oriented vacuum mass. The gauge density is real
nonnegative, $R$ is finite and $R\ge1$ by
[`Minor.comparison`](ChargeLimit/MinorPartition.lean).
At arbitrary sites $x$ the
[pointwise bound](ChargeLimit/MinorLetters.lean) for the absolute
value of $I_{CD}$ is $B(Z,\ell)$. The original normalized
[expectation](ChargeLimit/MinorIntegral.lean) has bound $RB(Z,\ell)$.
No index restriction or separation of sites enters this proof.

For $0<a\le1$ let $d=4k+1$ and $K$ bound
$(1+\|x\|)^d |f(x)|$ on the joint test space. The actual smeared
correlation has [bound](ChargeLimit/MinorSmear.lean)

\[
 3^d K \left(\int (1+\|x\|)^{-d}\,dx\right) R B(Z,\ell).
\]

In particular it vanishes in the strong dual when $RB(Z,\ell)\to0$
along a scaling path. See [`Minor.uniform` and `vanishes`](ChargeLimit/MinorStrong.lean).
The elementary absolute bound keeps the partition ratio explicit.
It supplies neither a uniform normalization estimate nor the nonzero
ordered limits required for the physical construction.

The [action restriction](ACTION.md) makes the discarded part of the
normalized bound exponentially small, using the [bulk pressure](BULK.md).
The retained expectation still needs control.

The [scalar moment theorem](SCALAR.md) also gives an absolute
bound after division by the massless vacuum using only finitely
many signed massless observables.
