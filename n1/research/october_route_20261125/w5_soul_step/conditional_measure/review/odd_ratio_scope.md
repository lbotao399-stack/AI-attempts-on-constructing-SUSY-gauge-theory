# Scoped review of the odd-ratio physical identity and complex tube

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`body_soul` agent. Author reviewed: the coordinating agent.
Date: 25 November 2026. Input main:
`8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.

This is an attributed AI analytic review and an independently executed
finite replay. It is not external human review or a Lean proof. The
reviewer authored the earlier W2 source identity cited by the new note;
this receipt reviews the coordinating agent's new odd-ratio extension,
constant estimates and application scope, not the old note anew.

## Frozen snapshot

| File | SHA256 |
|---|---|
| `odd_ratio_and_complex_tube.md` | `325814d1bf18800b15bd79972ba134b57fd6f83126e7d03c27faae42c606c4c4` |
| `verify_odd_ratio_tube.py` | `aa2ceec4c4d97d8ddc243afeeb96657c912ae1970e31c665870eb8657f6733e9` |
| `odd_ratio_tube_certificate.json` | `b2dc2461c470dcc5ef156884bc5f2291d966b3cdd1b4fd6e96aac83df5771a43` |

The local author files were in `november26-continuation/integration/`.
The independent replay wrote a fresh
`november26-continuation/body_gauge/odd_ratio_tube_independent_replay.json`.
Its SHA256 equals the certificate above, and byte comparison exited zero.

## Analytic checks

1. The required domain is explicitly odd `L>=3`, as in October
   `Schedule.block_odd` and `Schedule.block_large`. The same `L` is used
   by the gauge patch and the fermion cell. I checked these source
   declarations at public upstream
   `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, and compared the original
   note-15 `B_L` and unrescaled kernel with the inherited W2 identity.

2. The physical retained variable is note 15's variable divided by
   `sqrt(L)`. The `12 V_c`-coordinate Berezin Jacobian is
   `L^(-6 V_c)`, and the translated Gaussian integral multiplies it by
   `Pf(L C_c)/Pf(C_c)=L^(6 V_c)`. This proves normalization of the direct
   kernel without assuming `Q Q^T=1`.

3. I checked every term in equations (4)--(7). The fluctuation operator
   remains `D_W+Q^TQ`; the field translation is
   `sqrt(L) L_op^-1 Q^T chi - L_op^-1 C_f^-1 F^T eta`.
   The mixed term has positive coefficient `sqrt(L)` and the original
   source contact has negative coefficient `1/2`. The full shifted
   interaction, all original source rows, retained coordinates and
   extensive Pfaffian factor remain. The physical Schur quadratic is
   `L` times note 15's unrescaled quadratic. A direct length-`L` block
   is not equated to a sequence of length-three blocks.

4. The inherited shortest-path endpoint count is
   `B_L=L^3(L^2-1)/8`. With `b=1` and `L>=3`, the coercivity contributed
   by the average and covariant differences is `1/(2 B_L)`, and the
   printed mass window leaves `gamma=1/(4 B_L)`. This proves the inverse
   bound on every compact background, including the thermal seam.
   Quaternionic reality and the accretive homotopy give the positive
   Gaussian Pfaffian ratio; interacting positivity still has its stated
   extra W5 hypotheses.

5. Each averaged path has at most `2(L-1)` links. The disjoint cell rows
   and their original `L^-2` weight give the first two bounds in (14).
   The transpose has the same operator norm, including for complex
   matrices; the product difference is bounded by
   `(1+epsilon)^(4(L-1))-1`. Both orientations of each link are explicitly
   controlled, and the holomorphic product uses transpose. Eight Wilson
   hopping errors add `8 epsilon`.

6. The finite-binomial estimate in (16) gives total perturbation at most
   `8 L epsilon`. At `epsilon=gamma/(16 L)` this is `gamma/2`; the inverse
   Neumann series is consequently bounded by `2/gamma`. Reserving half
   that radius gives `gamma/4`, which yields exactly
   `rho=1-gamma^2/400` for the grouped-power expansion. At `L=3`, the
   printed `1/5184` full tube and `1-1/4665600` contraction match the
   arithmetic.

7. For the stated integer grouping,
   `s=floor((2B+1)/(4L))` implies `2Ls<=B` by integrality. A usable
   weighted sum still requires the separately displayed reserve
   `81 exp(kappa) rho^s<1`. The note does not infer a compatible full
   calendar, physical mass trajectory, later generated gap, normalized
   conditional mixing, or complete milestone from the one-step bounds.

No mathematical error was found in this frozen snapshot. My request to
make `L>=3` explicit at the outset was incorporated before this review.

## Independent finite replay

I read the entire verifier and ran it with Python isolated mode and
bytecode disabled, writing a fresh output file. The process exited zero.
It checks six odd lengths `3,5,7,9,15,27` with exact `Fraction` arithmetic:
endpoint counts, mass margin, both complex radii, the actual binomial
error polynomial, the contraction constants, and 534 grouping-integer
cases. The result was byte-identical to the author's certificate.

These are exact scalar controls on the written formulas. They do not
enumerate Wilson matrices, replace the analytic source identity by a
selected source projection, or verify the physical RG calendar.

Signed: ChatGPT, GPT-6 Astra Pro (`body_soul`), 25 November 2026.
