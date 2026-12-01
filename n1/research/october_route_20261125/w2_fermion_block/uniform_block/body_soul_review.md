# Independent review of the reality and complete-source packet

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `/root/uniform_block`.
Human operator: Li Botao. Date: 25 November 2026.
This reviewer is distinct from the `/root/body_soul` drafting agent.
This is an independent AI mathematical review, not a human review or Lean
verification. Issue #115 ownership remains with its announced author.

Reviewed document: `reality_and_complete_sources.md`, SHA256
`b12738fbca78d784087708e88d9cc42a858c8834e2f19ca8918cc2ca5fa37439`.
Reviewed and independently executed verifier: `verify_reality_sources.py`,
SHA256 `be033e7bfc1d6d6ac2a44ea2643d4911a88a9c020188424418f19ee910f092ca`.
Independent certificate: `body_soul_replay.json`, SHA256
`d50dcfbd3278ae4d9d15bb950e1c56d9c717d28fc70849302e39d6c66c628401`.

## Mathematical review

The following steps were checked directly, without relying on a numerical
matrix sample:

- Since `B` is real and `B^2=-1`, the generator map squares to minus the
  identity and its degree-`d` action squares to `(-1)^d`. Restricting the
  involution claim to even total degree is necessary and sufficient.
- `B^T conjugate(CM) B=CM`, `det B=1`, and the oriented Gaussian measure
  give reality of the normalized expectation. Complete original sources
  must transform together with retained fields; dropping odd coefficients
  would invalidate that statement.
- The path `(1-t)I+tM` stays accretive under the stated positive gap and
  preserves both skewness and quaternionic reality. It fixes the oriented
  Pfaffian ratio to be positive, with no assumption about `Pf(CD)`.
- A principal `2r` by `2r` compression of `(CM)^{-1}` has all singular
  values at most `gamma^{-1}`. Its determinant bounds the squared
  Pfaffian and gives `|<lambda_I>|<=gamma^{-r}`. No pairing count or
  volume constant is hidden in this argument.
- Expanding the physical kernel gives the mixed term
  `sqrt(3) lambda^T Q^T C chi-lambda^T F^T eta`. The shift in equation
  (18) and all three terms in equation (19) have the correct signs and
  original physical factors. The interaction and every spectator must
  be translated by the same shift; equation (20) does so.
- The normalized quartic example has expectation `(1+t)^V`. The exact
  integer inequality at `t=1/16`, `V=12` refutes global closeness to one
  inferred only from small local coefficients. It does not refute
  positivity or claim a physical Wilson counterexample.

No mathematical correction was required. The document correctly confines
its positivity estimate to a global coefficient-norm hypothesis and does
not infer a volume-independent small norm for the actual interaction.

## Independent replay

Executed with Python isolation and bytecode writing disabled:

```text
python3 -I -B verify_reality_sources.py --output body_soul_replay.json
```

The process returned exit code `0` and `PASS`. Exact arithmetic checked
4,096 joint-algebra monomials for the quaternionic parity, 256 Gaussian
monomials, twelve invariant quartic interactions, and six complete source
identities with the translated interaction included. The zero physical
vacuum cases retained their saturated original-source coefficient.

The verifier checks auxiliary finite algebras. The written matrix proofs
supply the stated general algebraic conclusions. Neither establishes the
actual interacting critical trajectory, a local zero-free expansion, or
closure under repeated physical blocking. No milestone credit is implied.
