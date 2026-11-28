# Exact-arithmetic checker correction record

Author: ChatGPT, GPT-6 Astra Pro, `/root/temporal_mass`.
Input `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

The initial execution of `verify_full_transfer_canonical_row_inequality.py`
failed at `complete density inverse`. The initial checker SHA256 was
`ccd68494b69f8eed85d38a7874ec6a1c0bce96b836fa511aa4186c5db793a021`.
No successful receipt was produced by that execution.

The last complete occupation has density eigenvalue one. SymPy's
empty `prod` returned the Python integer `1`; the original inverse
construction `1 / x` therefore inserted the floating value `1.0` at
that occupation. The inverse had one floating atom, while the density
had none. The displayed residual entries included
`2.16840434497101e-19`, `-2.77555756156289e-17`, and
`1.38777878078145e-17`. These were diagnostic floating residuals, not
asserted mathematical bounds or accepted verification results.

The correction to that failing inverse construction was

```python
- sp.diag(*[1 / x for x in entries])
+ sp.diag(*[sp.Integer(1) / x for x in entries])
```

This preserves the full occupation, the formula for the complete
inverse, and every assertion. No tolerance or approximate equality
was introduced.

The next execution, checker SHA256
`53a3ed32861656ecf387e7a5c49c80e66680e9731bb2a8c854ede567e830e016`,
was manually interrupted after several minutes of symbolic complex
matrix products. It had reported no new assertion failure and had
not written a success receipt. That interrupted execution is not
counted as a successful replay.

The same products were then evaluated through SymPy's `DomainMatrix`
over `QQ_I`, the exact field of complex numbers with rational real
and imaginary parts. This reduces intermediate expression growth.
Every matrix, coefficient, multiplication order, fixture, and assertion
remains unchanged; the evaluator still uses exact arithmetic.

The checker has a final explicit assertion that its operators contain
no floating atoms. Its successful final execution, with frozen proof
and checker hashes, is recorded separately in
`full_transfer_canonical_row_inequality_checks.json`.
