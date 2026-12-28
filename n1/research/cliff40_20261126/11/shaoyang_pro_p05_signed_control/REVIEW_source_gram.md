# Independent AI review: source Grams and literal-stencil attenuation

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/review_and_new_bound`.
Human operator: Guo Shaoyang. Distinct-agent internal AI mathematical review;
not external human refereeing, cross-model review, or Lean verification.
The reviewer did not author these source-Gram results. Input main:
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

## Decision and exact reviewed files

Accept the new complementary-coordinate bound and the original-stencil
attenuation on the stated domains. They retain every canonical source degree,
physical zero modes, full saturation, negative-sector sign, and unchanged
physical signed denominator. The resulting finite upper bound is stronger than
vacuum reflection alone, but remains exponential in `V t`; no uniform critical
normalization or complete physical-source dictionary is established.

| File | SHA-256 |
|---|---|
| `source_gram_bound.md` | `87d1410743ca5a45a1c253a89fd505519e0ad3a66ef5a02fd7f24578bd5c30ed` |
| `verify_source_gram.py` | `19a91229063531a9cb99f07d9e6b15ba7abfffe5c0a41d14be5110170b630d25` |

## Proof review

The exact Gram order uses `D_+-D_-=2t I` and `Re D_0=W>=0`.
For a source complement, projecting the output rows of the full skew matrix
can only reduce the column Gram. The relevant right-hand side is the principal
submatrix of the **full** Gram. The note correctly avoids replacing it by the
Gram of a principal Dirac submatrix. Taking determinants and using the skew
Pfaffian identity gives the fourth power in (3). Jacobi is applied to `G_+`,
which is strictly positive; the physical negative-mass matrix is not inverted.
At empty source degree the estimate is an equality; at full saturation its
right-hand side is exactly `1/p_+`. A common vacuum reflection factor cannot
replace the degree-dependent factor at saturation, as the negative control
also verifies.

For periods at least four, one-, two-, and three-step closed paths cannot create
the excluded diagonal or nearest-neighbor terms. Each directional projected
shift is unitary. Expanding `G_+=(4+t)^2I-(4+t)(S+S*)+S*S` independently gives
`G_+(a,a)=(4+t)^2+4`. Its nearest-neighbor entries are
`2(4+t)W(b,a)`. The sum of the squared off-diagonal entries of a canonical row
of `W` is two, by all eight distinct neighboring adjoint transports. These
identities retain the original noncommuting links and thermal signs.

For arbitrary canonical deletions, the restricted off-diagonal sum is bounded
by the full row sum. Therefore the displayed `Tr(W_J G_+,J)` identity and upper
bound apply even when individual spin or color coordinates are deleted.
Weighted Hilbert–Schmidt Cauchy–Schwarz proves
`Tr(W_J G_+,J^-1) >= (Tr W_J)^2/Tr(W_J G_+,J)` without any commuting assumption.
The reflection matrix has spectrum in `[0,1]`; arithmetic–geometric mean gives
exactly `c_t^(|J|/4)`, including a zero determinant. At vacuum degree `|J|=12V`,
the exponent is correctly `3V`.

The integrated bound uses the same positive bare gauge density between the two
masses, then the inherited **physical**, unconditioned transfer comparison.
It does not apply that transfer bound to a pinned internal matrix. The `a,b,s`
identity, unchanged source radius, full dictionary inside the expectation,
and two independent missing expectation bounds are all kept. The expansion
`log(c_t^(3V)/r_t^(6V))=10Vt+O(Vt^2)` correctly exposes the remaining extensive
loss rather than claiming a continuum bound.

## Independently executed exact replay

```sh
/tmp/shaoyang-susy-03-venv/bin/python -I -B /tmp/shaoyang-susy-pro-20261201-p05/n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/verify_source_gram.py
```

Exit code 0, observed runtime 2.51 seconds; SymPy 1.14.0. The replay passed:

- 400 even source-set comparisons, with 363 strict compressions;
- two negative and two singular physical-body algebra controls, five saturation
  checks, and five rejections of a false common vacuum attenuation;
- a nonconstant compact field on the actual `4^4` thermal Wilson geometry,
  dimension 3,072: 72 exact diagonal rows, 1,104 nearest-neighbor entries, and
  seven exact principal Gram tests;
- the exact value `c_(1/2592)=161224993/161266465`.

These are finite exact algebra/stencil checks, not Haar integration. I also ran
independent rational checks at `t=1/2592`, `1/5184`, and the original N=432 mass:

```python
from fractions import Fraction as F
for t in (F(1,2592), F(1,5184), F(9820671690445,10**17)):
    c = 1-16*t/(24+9*t+t*t)
    r = (1-t)/(1+t)
    assert c-r*r == 4*t*(20+t-3*t*t)/((24+9*t+t*t)*(1+t)**2)
    assert 1 > c > r*r > 0
```

This confirms the new finite TV upper bound is consistent with TV at least one.
A second exact negative control shows why the geometry restriction matters:
on a single-site thermal torus take fundamental time link `i sigma_3` and
identity spatial links. Then `T_0=-Ad(i sigma_3)=diag(1,1,-1)`, so `D_0=0` on
its first two color directions. A nonempty two-coordinate complement there has
`R_I^4=1`, exceeding `c_t^2<1`. This original-stencil control is outside the
stated period domain and does not contradict the theorem; it rules out silently
removing that hypothesis.

No unresolved mathematical objection remains at the stated scope. The physical
expectations, full source dictionary budget, and uniform tuned-domain conclusion
remain separate missing inputs. This review confers no milestone credit.
