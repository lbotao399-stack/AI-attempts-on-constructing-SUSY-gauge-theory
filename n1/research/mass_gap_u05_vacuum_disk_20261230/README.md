# A zero-free disk from sparse massless moments

[Adjoint overlap #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [XuGap #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
H1, U1.U05 · [Task and scope](task.md) · [Replay](replay.md).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.

For the original SU(2) lattice, control of **all** normalized massless
fermion words is equivalent to upper bounds on the moments of **one**
bilinear at the orders $2,4,8,\ldots$ capped at the number of pairs.
The number of tests at a given cutoff grows logarithmically with the
volume. The bounds must hold with the same exponent at that period.
This equivalence is unconditional. Establishing the bounds themselves
remains an interacting estimate.

## What to test

Fix a physical period $L$. Write $a$ for the spacing, $n=L/a$,
$p=6n^4$ and $Q=\tfrac12\sum_{ij}C_{ij}\psi_i\psi_j$ for the full
Majorana bilinear. Use the original zero-mass expectation including
gauge integration. For some integer $b\ge0$, at every sufficiently
fine cutoff test

$$
 \Re\langle Q^d\rangle_0 \le d!\,a^{-bd},
 \qquad d=\min(p,2^{k+1}),\qquad 0\le k\le\lfloor\log_2 p\rfloor .
$$

These are ordinary products. The [proof of sufficiency](sparse.md)
uses the different, globally contact-ordered products to recover the
physical mass coefficients. The same test controls all slot words,
even after taking absolute values before the link integral.
It is also equivalent to a complex [zero-free disk](disk.md) of
radius at least some power of $a$ and to the
[one-site chiral bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/chiral.md) from the boundary comparison.

## What is already forced

* The [first mass derivative](rank.md) comes exactly from active
  configurations on which the original overlap matrix has a
  two-dimensional kernel. A single such configuration suffices
  for strict positivity of the real massless chiral one-point
  function at that size and at every coupling. Its existence
  is a separate question.
* The [Wilson stencil](volume.md) forces a lower bound on each
  successive coefficient of the same parity in an initial volume
  window. In particular the second globally ordered moment is at
  least $12n^4/199$ for every even $n\ge4$.
* For $m=a\rho$ with $\rho^2\ge a$ and $m\le1$, the total share of
  orders up to $n^4m^2/100$ is at most $\exp(-n^4m^2/100)$.
  This [loss of low orders](occupation.md) holds on the actual
  gauge ensemble, including singular massless configurations.

## Proof guide

| Entry | Mathematical content |
|---|---|
| [Result](Result.lean) and [tests](Tests.lean) | Joint statement and precise quantifiers |
| [Pencils](contacts.md) | Arbitrary prefix, saturation, ordering across a product and signs |
| [Parity](rank.md) | Positive coefficients, nullity, support and one-point test |
| [Sparse family](sparse.md) | Binomial domination and a common power for every word |
| [Disk](disk.md) | Roots, link-dependent perturbations and the auxiliary mass |
| [Volume bounds](volume.md) | An ultraviolet cost independent of coupling |
| [Occupation](occupation.md) | Exact pressure, monotonicity and truncation |
| [Finite checks](checks.md) | Exact examples, dense AP operators and momentum-space controls |

[Sparse transfer](Reflection.lean) applies to ordered reflection
with exact centering. It still assumes the displayed tests, the
signed response near both interfaces, covariance, the stated
reflection rule and conventions. No conclusion about a physical
mass gap or a change of grade is drawn.
