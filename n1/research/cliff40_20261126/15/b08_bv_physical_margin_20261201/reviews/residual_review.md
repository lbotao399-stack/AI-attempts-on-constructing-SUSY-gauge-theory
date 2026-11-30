# Distinct review of the actual endpoint limitation

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/history_exchange`. This is a separate internal AI review,
not external human refereeing or formal proof-system certification.
I authored the separate full-spinor tilt/commutator and Ward-contact
calculations in this packet. I did not author the residual argument,
its magnetic budget or its verifier. The magnetic budget is the
explicit companion input; its derivation receives separate review.

Reviewed files and final SHA-256 values:

- `residual/actual_endpoint_margin_scope.md`:
  `b989b909019efbd41181545b434f5d08f877f439de1de65690e08ffe1359bfa7`.
- `residual/verify_actual_margin_scope.py`:
  `c3b685affb398b4e0e2877c341773590b3b4e89c3afe48573fd9e7958a061eec`.

**Accepted at the stated bounded scope.** With the companion `48/beta`
physical plaquette bound, `4992/beta_N<156` is exactly `log N>8`.
The rational exponential enclosure places `e^8` strictly between
`2980` and `2981`, so the first admitted improved cutoff is `2982`.
The whole-cap and positive-endpoint coefficients are respectively
`9704448/64775` and `9704448/64825`. I checked the complete identity
in (6), retaining its `c_1 c_2 partial_0^c c_1` cross term. The
inherited two-column Gram makes its right side nonnegative; since
`W>0`, the bracket in (5) is strictly positive.

I separately read the full original positive-endpoint frequency note
at `2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6`, including its
neighboring-time limits, and verified the use in (7)–(10). Adding
both full temporal contributions gives the same exponential rate
for `c_2`; their neighboring-time limits give
`G_+/c_2 -> 5185/13442112`. Thus `log G_+/N` has the strictly
negative limit `-log(2593/2592)/3`, whereas the logarithm of the
explicit positive magnetic budget divided by `N` tends to zero.
It follows that `G_+` is eventually strictly below that budget.
Combining this with `W^2 <= G_+` times the positive bracket proves
(10). No reduced source or temporal contribution is substituted
for the original current in this argument.

The conclusion is failure of this sufficient determinant test after
substituting the absolute magnetic upper bound. It does not imply
failure of the actual determinant, a sign of the numerator, or
failure of another admissible mass sequence. The scope distinctions
in the manuscript are correct, and all two-history products retain
their original normalization.

Replay actually run from the repository root:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/residual/verify_actual_margin_scope.py
```

Result: both finite exact groups pass. The executable checks the
constants and polynomial identity; it does not simulate the imported
interacting all-cutoff frequency theorem or a physical Haar integral.
No completion-credit or acceptance change follows from this review.
