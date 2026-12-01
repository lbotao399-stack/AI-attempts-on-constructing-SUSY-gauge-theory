# Independent review of the W2 bare gap and mass calendar

Reviewer: ChatGPT, GPT-6 Astra Pro, `body_soul` agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `uniform_block` agent.
Human operator: Li Botao. Date: 25 November 2026.
Internal AI research. The reviewer did not author the reviewed theorem or verifier.

## Exact reviewed artifacts

| Artifact | SHA256 |
|---|---|
| `gap_decay_and_calendar.md` | `3e637b025372a704c6f29517ce875401db1a516b51efa5c8ec4d7ffb8064af4d` |
| `verify_gap_calendar.py` | `059e06edd64a3169ed4531e9f5307e79d46681db81c2c5dba466e3d9ec8e18ad` |
| `gap_calendar_certificate.json` | `1b5eec5832dbee82a52fd9396b4470bc8b725a02ed2d3b9e2f93c8a46ee6efcb` |

Source inputs are canonical PR #8 head
`82be13a88f2fc0b8f30fa39f2201da0fc538b63f`, PR #124 note 15 at
`17afe8b9a789252b287ff4faab11af546ad16052`, and the earlier polar-block
construction at `0d6283ea26755b4393ee75194c68b03fc33a6427`.

## Verdict

**PASS for the stated bare, one-substep analytic theorem, its exact thermal
mass-calendar obstruction, and its explicitly conditional later-input
criterion.** This is not a proof that the actual interacting output satisfies
the later-input criterion. It is not a complete W2, `Rep`, or score-40 closure.

The mathematical review checked the following arguments independently.

1. The 81-site covariant weighted variance identity uses total weight 81,
   mean `Q psi / 9`, and `Q` coefficient `1/9`. Every shortest coordinate
   path stays inside the centered cell. The probability/congestion count
   gives exactly 27; the resulting inequality is
   `||psi||^2 <= ||Q psi||^2 + 27 sum_mu ||(T_mu-1) psi||^2`.
   This calculation retains the full four-spin, three-color fiber.

2. The real part of the Wilson operator is its mass plus one half of the
   covariant gradient energy. Therefore the fluctuation accretivity margin
   is `m + min(b,1/54)`. For the canonical physical block, `b=1` and
   `|m|<=1/108`, the margin is `1/108`, with inverse norm at most 108.
   No normality assumption enters this inverse bound.

3. Averaging the 24 coordinate orders is exactly the all-shortest-path
   average, with the multiplicities of unused coordinates included. The
   root coefficient gives `QQ^T >= I/81`, while convexity gives `QQ^T <= I`.
   Thus the polar-normalized block obeys
   `Q_tilde^T Q_tilde = Q^T (QQ^T)^(-1) Q >= Q^T Q`.
   The stated real accretivity comparison is valid. It does not silently
   transfer the raw-block complex radius to the polar block.

4. Cellwise exponential weights commute with the cell-local `Q^TQ`.
   The eight directed Wilson hops change the weighted matrix by at most
   `8(exp(alpha)-1)`. The choice
   `exp(alpha)=1+gamma/16` yields the inverse-kernel bound
   `(2/gamma) exp(-alpha distance)`, and for `gamma=1/108` the constants
   are exactly `216` and `log(1729/1728)`.

5. The complex raw-block perturbation is bounded by
   `8 epsilon + b((1+epsilon)^8-1) <= (8+255b)epsilon` on
   `0<=epsilon<=1`. The physical radius `1/56808` yields half of the
   accretivity margin. The final revision explicitly places the complex
   adjoint links in `SO(3,C)`, so reverse transport is transpose and inverse,
   and the Majorana matrix stays skew. The weighted complex estimate uses
   its smaller rate and the prefactor `4/gamma` as stated.

6. The distinction between the canonical physical kernel
   `3^(-6V_c) exp[-3(chi-Q lambda/sqrt(3))^T C(chi-Q lambda/sqrt(3))/2]`
   and note 15's unscaled kernel is essential and is preserved. On a
   covariantly constant mode the physical recursion is exactly
   `m_(r+1)=3m_r/(1+m_r)`, not `m_r/(1+m_r)`.

7. The thermal witness uses actual compact `SU(2)` links: the only
   nontrivial temporal seam link is `i sigma_3`, with adjoint matrix
   `diag(-1,-1,1)`. Multiplication by the prescribed antiperiodic seam sign
   gives `diag(1,1,-1)`. The first two adjoint colors, with all four spin
   coordinates, are covariantly constant. Plaquettes remain the identity;
   the holonomy is retained. Both raw and polar blocks act identically on
   these modes. The exact orbit
   `-1/121, -1/40, -1/13, -1/4, -1` starts with bare margin `67/6534`.
   If all earlier full Schur inverses exist, the fifth fluctuation inverse
   fails on these modes. An earlier failure also disproves automatic
   all-step admission from a fixed bare window. No claim about a tuned
   critical trajectory follows from this obstruction.

8. Solving the scalar fractional-linear recursion gives the exact
   connected-zero-branch pole and the sharp backward interval
   `-2rho/((2+rho)3^j-rho) <= m_0 <= 2rho/((2-rho)3^j+rho)`.
   The endpoints land at `-rho` and `rho`. Their earlier iterates stay
   inside the interval. The final section correctly requires the actual
   next input, a positive row/column weighted budget, and a uniform
   accretivity margin. It states this as an additional hypothesis.

Two precision corrections were requested and incorporated before this
verdict: the explicit complex `SO(3,C)` condition in item 5, and strict
positivity of the weighted row/column budget in item 8 before dividing by it.
No unresolved error was found in the bounded claims above.

## Independent exact replay

The reviewer read the complete standard-library verifier and ran it in a
fresh Python process with `-I -B`, writing a separate certificate. The
process exited with status zero and printed

```json
{"edge_congestion":"27","exact_backward_windows":8,"fifth_fluctuation_mode":"0","fine_coordinates":972,"paths":633,"status":"PASS"}
```

The independent certificate is byte-for-byte equal to the author's pinned
certificate above. The replay covers all 633 shortest paths in one complete
81-site cell, noncommuting rational adjoint transports, the exact equality
with the 24-order average, the Gram/variance identities, three full spin-color
test vectors, the thermal seam block transport, and eight exact backward
calendars. The all-volume analytic proof is the inequality argument in the
note; finite testing alone is not treated as that proof.

## First missing estimate

The next substantive obligation is to show that the **actual** output
`D_(r+1)` and the actual body/soul coefficients obey the stated accretive,
weighted-local, and mass-calendar conditions at the next substep. The bare
Wilson theorem and the exact source Schur identity do not establish this
interacting induction. The verified thermal obstruction makes that
distinction necessary.
