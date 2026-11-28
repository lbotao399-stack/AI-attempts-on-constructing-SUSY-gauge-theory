# Analytic review of the original Ward common-zero geometry

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/current_strictness_audit`.
Input: `df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5`.
Original Wilson–Majorana B08.3; Issue 149, task `cliff40-15`, PR 166.

**Decision: accept the stated common-zero, multiplicity, mixing-pole and
quantitative inverse results. They do not prove an actual tuned mass or
increase the score beyond the input 202/5 = 40.40.**

This is an internal AI analytic review with an actual separate replay.
It is not external human refereeing or formal verification. I suggested
the optional real-cap common-multiplicity count in equation (12a) and its
distinction from a global complex polynomial greatest-common-divisor
identity. The author disclosed that contribution. My review does not
represent my own suggestion as independently reviewed; the coordinating
or scope reviewer must separately check that corollary. I did not author
the principal forward/inverse identities, local ideal theorem, pole
classification, or quantitative inverse estimate.

## Original physical suppliers

The proof retains the complete six original scalar readouts of the full
physical source problem. Products of readouts still mean independent
complete integrations, not a replacement by one gauge history. The
original current identities imply the forward expressions in equation
(6), and the accepted physical strictness theorem supplies the nonzero
determinant of that transformation at every admitted mass and coupling.

During the preceding input audit I also checked that strictness theorem's
operator-identity contradiction. Its use of a physical finite-polynomial
test vector, exact Wilson-convolution preimage, full coherent ordering,
four-leaf derivative and nonremovable complex pole preserves the original
physical space. That audit is distinct from the present new algebraic
result and contributes no additional finite-check count here.

## Analytic checks

1. Substituting both original current identities cancels exactly the two
   electric products in the original numerator. The transformation from
   the electric response pair to the normalized numerator and determinant
   has determinant exactly
   `c_1 partial_0^c c_1 - c_2 partial_0^c c_2 > 0`.
   Both displayed inverse equations have the correct signs.

2. Every raw numerator and determinant acquires precisely `Z_N^2`.
   Each raw inverse identity is cubic in the unnormalized readouts and
   acquires precisely `Z_N^3`. Since the same physical partition is
   independent of the separation, it commutes with the centered time
   difference. No partition power or independent integration is lost.

3. The forward matrix and its inverse have real-analytic coefficients
   near every real cap point, including endpoints. Hence the generated
   local analytic ideals coincide. This proves the exact common-zero
   equivalence and preservation of the *minimum* of the two vanishing
   orders. It does not preserve the individual component orders. The
   proof and verifier correctly retain that distinction.

4. The original mixing numerator is exactly twice the determinant minus
   the strictly positive unnormalized Wronskian. Therefore each real-cap
   determinant zero is a genuine mixing pole of precisely its determinant
   order. A cancellation in the original mass quotient cannot remove
   this mixing pole.

5. The three mass-quotient cases follow by dividing the first nonzero
   Taylor powers. A removable mass zero at an excluded common-zero point
   can still be approached by legitimate masses with nonzero determinant
   and arbitrarily small residual at that fixed cutoff. The proof neither
   discards these witnesses by inventing a bounded-mixing requirement nor
   asserts their existence on the prescribed running sequence.

6. The accepted certificate bounds all six currents by `current_bound`.
   The original current identities then bound both centered current
   differences by `3 current_bound`. The two forward estimates have
   constants 6 and 2. Each inverse has coefficient bound
   `current_bound (|P|/Z_N^2 + 3|delta|)/wronskian_lower`.
   Taking the maximum gives exactly the two constants 4 and 6 in
   equation (20). All constants keep their cutoff dependence; no lower
   bound on the electric response itself is inferred.

The real-cap count in (12a), which I suggested, is a corollary of the
minimum-order equality and the already calibrated electric polynomial
degree. Its domain caveat is necessary: outside the region where the
Wronskian is nonzero, the global polynomial greatest common divisors may
differ. The verifier includes an exact auxiliary counterexample to the
stronger global assertion. Separate acceptance of this attributed
corollary is left to the coordinator or scope reviewer.

## Actual finite replay

Executed from the workspace root:

```sh
python3 -I -B continuation40p45/tuning/verify_original_ward_common_zero_geometry.py --check
```

The command exited successfully and passed **12 declared grouped exact
checks**. Its recorded output in `strictness_reviewer_replay.json` is
byte-identical to the frozen author certificate. The four original
source pins are verified separately and are not added to 12. The 25
multiplicity fixtures, five classification fixtures, six nearby-witness
fixtures and 16 positive-Wronskian corner cases are coverage within their
declared groups, not additional check counts.

The final nearby-witness fixtures explicitly lie in the original mass
cap. All scalar fixtures are correctly labeled auxiliary. No original
Wilson integral or actual tuned mass is computed by this replay.

## Remaining boundary

The theorem classifies actual common zeros *if they occur*. It does not
prove that the original numerator changes sign, that its zero has a
nonzero electric response, or that a sufficiently small physical residual
exists at `beta_N = 4 log N/K_0`. No statement of uniform critical
mixing, compatible trajectory, or critical source identification follows.
The requested 40.45 remains unproved by this result.

The companion snapshot pins the exact proof, verifier, certificate,
replay, dependency registry and local original source bytes used here.
