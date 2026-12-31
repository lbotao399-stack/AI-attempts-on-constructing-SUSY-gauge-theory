# From a scalar disk to operator perturbations

Let $Z$ be the [physical mass polynomial](contacts.md). At each
fixed physical period the following statements are equivalent.

1. For some integer $k$, eventually $Z(z)\ne0$ for every complex
   $|z|\le a^k$.
2. There is a positive reference mass $M$ with $0<M\le1$ eventually
   such that $M^{-1}$ and $Z(M)/Z(0)$ grow at most as fixed powers
   of $1/a$.
3. For every integer $\ell\ge0$, for all sufficiently large integers
   $k$, eventually in the cutoff, all admissible perturbations of
   size at most $a^k$ satisfy
   $|Z[S]-Z(0)|\le a^\ell Z(0)$.
4. For some integer $k$, eventually $Z[S]\ne0$ for all admissible
   perturbations of size at most $a^k$.

Here the [perturbation class](Estimate.lean) consists of arbitrary
complex slot matrices $S(U)$ with
$\|S(U)-D(U)\|_{\rm op}\le r$ on the active links and integrable
weighted vacuum reading. The matrices may depend on the field.
$Z[S]$ integrates that reading of $CS(U)$ with the original
ordering and gauge weight. The Berezin reading only sees the
skew part. The small radius exponent in point 3 may depend on
the requested accuracy. The cutoff after which the bound holds
may depend on both exponents. Neither depends on the choice of $S$.

## From roots to mass

If the closed disk of radius $r>0$ is free of roots, the
[factorization](Factors.lean) over $\mathbb C$ and the ordinary
triangle inequality give

$$
 |Z(z)|\le |Z(0)|\prod_{\xi:Z(\xi)=0}
                  \left(1+\frac{|z|}{|\xi|}\right)
         \le |Z(0)|\exp(p|z|/r).
$$

The [estimate](Growth.lean) counts multiplicity and allows
constant polynomials. At fixed period $p=6(L/a)^4$ is polynomial
in $1/a$. Set $r=a^k$, then choose $M=a^{k+b}$ with $pa^b\le1$
eventually. [Exclusion](Exclusion.lean) gets a partition ratio at
most $e$ and a positive inverse-power mass.

## A relative estimate at positive mass

Set $t=pr/M$. On every active configuration, the
[frame from the massive overlap operator](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/relative.md)
transforms the kernel at zero mass into a contraction. The
perturbation in that frame has norm at most $r/M$. A telescoping
bound on a minor with $s$ original letters has at most $p$
pair positions and each remaining factor costs at most $1+r/M$.
After returning to the original rows, the
[difference for that word](Drift.lean) is bounded by

$$
 |\operatorname{Pf}_{\rm ord}(CD_M)|\,M^{-s/2}\,t e^t .
$$

This treats the singular case of $D$ directly.
[Linearity](Perturbation.lean) gives the analogous polynomial
estimate with the weighted absolute coefficient sum. Multiplying
by the gauge density and [integrating](Estimate.lean) gives for
the empty word

$$
 |Z[S]-Z(0)|\le Z(M)\,t e^t .
$$

With a reference as above, [choosing the power](SmallBall.lean)
of $r=a^k$ controls $t$ and then the entire right side relative
to $Z(0)$. This proves [point 3](Uniform.lean). Taking $\ell=1$
gives point 4 since $a<1$ eventually.

Finally $S(U)=D(U)+z(1-D(U))$ belongs to the class for $|z|\le r$
because $1-D$ is contractive on active links and
[the weighted pencil](Physical.lean) is integrable. This proves
[point 1](Equivalent.lean). In combination with the
[sparse test](sparse.md) the same power-scale question can be
asked entirely of the zero-mass ensemble.

## Application to U05

The [one-site equivalence](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/chiral.md) uses the original
positive mass $m=a^{b+2}$ and the real part of the contact-ordered
chiral insertion. [Reflection](Reflection.lean) replaces this test
by the equivalent sparse condition. The other estimate is the
[signed boundary response](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/boundary.md), taken along the
prescribed path of gauge weights for strict ordered families.
The conclusion is `ReflectionPositiveO (exactNotes D)` with
covariance, the specified axis action and the ordered conventions.
Control of the vacuum disk alone leaves the response unproved.
