# Independent AI review: the signed thermal energy-ordering term

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, distinct from the author
`/root/b08_fixed_rate`. This is an internal AI mathematical and execution
review, not external human refereeing or formal verification.

## Decision

Accept the exact actual-model spectral rearrangement and the stated
auxiliary counterexample to the proposed positivity implication.
The example does not represent the compact Wilson gauge theory and
does not establish either sign or a zero of its physical determinant.
The original B08 determinant and interacting trajectory remain open.

## Independently checked argument

1. Starting from the full two-step transfer strips, pairing the ordered
   transition and its reverse gives the coefficient of `sinh(hE)` as
   the difference of the two matrix elements, and the coefficient of
   `cosh(hE)` as their sum. The global reflection identities remove
   the opposite parity parts of the complete sums. No sign is assigned
   to an individual actual Wilson matrix element. Equal-energy even
   terms remain.
2. Direct hyperbolic addition gives both lines of equation(9), including
   the minus sign in its energy-difference coefficient. Under the
   stronger proportional-alignment assumptions of equation(10),
   subtracting and adding the full odd-even product gives precisely
   equation(11). Its second line retains the unconstrained ordering of
   the electric fraction times `sinh(E)`.
3. The auxiliary state contains all 4096 occupations of twelve complex
   modes. The full four-spinor source matrices have both creation and
   annihilation rows in every color. Summing the three color coefficients
   `(1,1,-2)` cancels the unwanted spinor cross block without deleting
   a color or spinor direction. Both spectral matrices are strictly
   positive; their smaller eigenvalue is `6 A_j^2`.
4. The full two-step marks reduce exactly to the displayed thermal trace.
   Its forward and backward images both appear. The complete spinor
   reflection equation implies the original six amplitude parities and
   the midpoint zero. The source functional of this finite Gaussian
   thermal system is defined with its full joint insertions, not by
   replacing coincident marks with separately normalized products.
5. At every prescribed period at least twelve, the coefficient multiplying
   `2 cosh(12 log(2)/N)` in equation(25) is positive. Its maximum at
   `N=12` still leaves a strictly negative bracket by equation(27).
   This proves the all-period negative auxiliary example analytically.
6. The determinant is affine in the second electric fraction. Substitution
   of the exact rational value in equation(30) into equation(31) gives
   zero. This fraction lies strictly between `1/100` and `3/4`, while
   the full electric contact in equation(32) remains strictly positive.
   Thus even nonvanishing does not follow from the listed positivity
   properties alone.

## Execution and scope

The reviewer executed

```text
python3 -I -B b08-relative-20261126/determinant/verify_thermal_alignment_obstruction.py --check
```

Observed result: **PASS**, 2894 exact checks, all 4096 states, all complete
spinor/current matrices, both images, the exact zero case, and six
immutable source blobs. The symbolic paired-transition identity and
the all-period rational sign coefficients also passed. The checker
uses rational arithmetic and symbolic matrix algebra, not floating-point
sign tests.

The existing full compact Wilson spectral formula is the actual-model
input; the finite system supplies only a counterexample to an inference
from positivity and reflection. No Wilson clover realization, actual
gauge-action Ward identity for the auxiliary source marks, or output
coupling map is assumed. This distinction is explicit in the proof and
must remain in any summary. No score or acceptance change is supported.

A LaTeX spacing typo in equation(10) was corrected during review; no
mathematical formula or verifier result changed. The review receipt
records the exact final proof and program hashes.
