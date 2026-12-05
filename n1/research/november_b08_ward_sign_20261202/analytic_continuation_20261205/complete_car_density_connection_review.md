# Distinct review: complete magnetic density and connection bounds

5 December 2026. Human operator: Li Botao. Reviewer: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/overlap_audit`; author: `/root/vacuum_margin`.
This is a distinct internal AI review, not external human refereeing
or proof-assistant certification.

## Exact reviewed bytes

| Artifact | SHA-256 |
|---|---|
| `complete_car_density_connection.md` | `204993088b7c9da1d200fb09f564cb0014e750f2cfb1fb91a29828fdc0e6cc2a` |
| `check_complete_car_density_connection.py` | `69ccf7936cbd907b34e298d105767edb7c6cd9a4eaf5756fb9ed452651bcdc40` |

The reviewer independently fetched and read the literal canonical
connection at commit `7afea40e945d02113c0045ad58025cbc67d4ed1d`, path
`n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md`,
Git blob `8207ea7906e681cf9bbcdbfe8bc8905e7dcfcb7b`. The complete
magnetic source and both coherent orders were checked in PR292
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`, path
`n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md`,
Git blob `c7583abcece761d8ac4a7362f31b2bc2f6291110`.

## Mathematical verdict

**Accept the stated complete same-cut bounds, with their explicitly
unproved separated-current interface retained.**

The four-output scalar CAR square is an inherited exact identity. It
is essential for a connection on the right: summing all outputs first
makes the middle square scalar on the entire Fock space. A connection
on the left instead uses its bounded positive square. These two
different arguments justify both orders in(4), and their direct-sum
triangle inequality gives `4*8^2/beta^2=256/beta^2` in(5).
No individual output row is silently assumed to have a scalar square.

For(6), differentiating the square root and its inverse gives exactly
the displayed Sylvester integral. Since `B_m>=I/2`, its operator and
trace norms are bounded by

\[
\|DB_m\|\,\frac{\|B_m^{-1/2}\|}{2\sqrt{1/2}}
\le\|DB_m\|,
\qquad
\|DB_m\|_1\,\frac{\|B_m^{-1/2}\|}{2\sqrt{1/2}}
\le\|DB_m\|_1.
\]

The proof does not commute `B_m` with its tangent. The scalar trace
term has bound `(1/2)*2*8=8`; the complete number term has bound
eight; the entire annihilation-pair term has bound
`(1/2)*2*8=8`. Thus the full logarithmic factor derivative has
bound24. The number and pairing operators act on all occupations.

The fixed-clover frame derivative in(8) is also correct. Writing
`DB_m^(-1/2)=B_m^(-1/2)[B_m^(1/2)DB_m^(-1/2)]` preserves the
noncommuting order and gives its full positive coefficient bound
by `64 B_m^(-1)`. The four-output CAR therefore supplies the
relative square64, rather than an unrelated absolute source bound.

Equation(9) is the exact differentiated factorization with the
original curvature derivative subtracted explicitly. The subtracted
curvature term remains part of the actual total derivative. Both
factor derivatives, including scalar, number and pairing terms, are
present in the two ordered products. Consequently every cubic
contribution is retained. Applying the preceding full-source bounds
gives `(24+8+24)^2=3136`. The one-bond budgets halve each summand,
giving784. The displayed factors on `beta=4 log N` are correct.

## Independent execution

The reviewer executed from the repository root:

```sh
python -I -B n1/research/november_b08_ward_sign_20261202/analytic_continuation_20261205/check_complete_car_density_connection.py
```

Exit status was zero. All 1,660 exact assertions passed. The replay
retains six canonical modes, all 64 Fock states, four original output
spinors, two coherent orders, a non-diagonal real number matrix, its
noncommuting tangent, complex pairing and its independent tangent.
The complementary minors are differentiated directly before checking
the source-factor identity. The reported scalars were exactly
`1175257/1312200` and `568092269/537477120000`. The execution
reported the same two artifact hashes pinned above.

These tests are exact finite algebra checks. The written operator
argument supplies the volume-independent inequalities; the finite
fixture does not evaluate an interacting gauge integral.

## Gate and independence audit

The result pays the complete density-only daughter at the same cut.
It does not commute that daughter through the intervening thermal
transfer or prove its ratio to the original separated-current Ward
weight. The differentiated clover and electric differential mark
remain. No B08.3.3, B08.3.5, B08.4, B08.5 or C14 closure follows,
and no already credited B08.3.6 result is counted again.

Before reviewing, the reviewer located and sent the inherited CAR
source to the author; the root suggested using its full scalar square.
Those disclosed contributions concern input selection. The author
derived the new estimates and checker independently. This review
separately checked the analytic orders, constants, source scope and
the complete exact replay of the frozen final bytes.
