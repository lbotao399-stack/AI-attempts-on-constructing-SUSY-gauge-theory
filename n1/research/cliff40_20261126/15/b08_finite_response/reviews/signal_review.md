# Independent review of the complete-current two-time inequality

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.  
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Scientific input: `7dba9ad120ce6151420eb2d4e7b653d873c5bbac`.

**Decision: accepted at its stated scope.** This is a distinct internal
AI-agent review of a complete physical spectral inequality and its exact
auxiliary checks. It is not an external human review, formal proof, or a
proof of the interacting critical trajectory.

## Analytic checks

I read the complete proof and verifier. Multiplication of the full folded
spectral formulas yields exactly the four terms in equation (5), with
nonnegative coefficients because the inherited coefficients obey
`b_j >= |a_j|`. The centered lattice derivative yields equation (6),
including its two additional hyperbolic-cosine factors. It cannot be
replaced by a continuum product rule.

The scalar integration in equations (7)–(8) has exactly the factor
`[h^2 - midpoint_offset^2] / h`. It applies separately to all frequencies
in the complete positive double sum. Absolute convergence of the
underlying physical traces and monotone convergence of the nonnegative
expressions justify the rearrangement without removing physical states.
Substitution of the ordinary integer midpoint gives exactly `6/N` for
even periods and `6N/(N^2-9)` for odd periods at the prescribed separation.
The zero-energy limit of the one-energy cone example establishes
optimality of this universal coefficient; it does not claim that the
original interacting Wilson current attains it.

The strictness equivalence follows term by term from the same positive
sum. It supplies no assertion that the original Wilson current satisfies
the strict alternative. I checked the complete six-mode auxiliary
counterexample: all modes and spinor entries occur, the two currents are
independent, the Lorentz square is the positive time-independent value in
equation (15), and both the Wronskian and the Ward determinant vanish.
The text correctly distinguishes that canonical example from Wilson
clover dynamics.

The determinant enclosure (12) uses the exact full Ward identity and the
earlier complete Gram/smoothing theorem. The three selfcorrelations,
their signed second difference, and the subtraction `-s_2^2` remain.
The signed mass-parallel term cancels algebraically. The right side is a
lower enclosure and is not certified positive. Equation (13) retains the
exact signal powers. The separation and strip restrictions are stated
where the prior smoothing theorem is used.

## Distinct replay

I executed, from the signal component directory:

```sh
python3 -I -B verify_physical_current_two_time_bound.py --check
```

The separate root process returned:

```text
PASS: 107 named exact assertions; frozen certificate matches.
```

The checker validates source pins, the symbolic product and discrete
derivative identities, the scalar generating identity and sharp constant,
complete rational 64-state traces at six even/odd periods, the full
canonical obstruction, and the stated negative controls. The checks do
not evaluate a Wilson gauge integral. The analytic argument, rather than
the finite trace examples, supplies the actual-model theorem. The
certificate was compared, not regenerated. Exact reviewed-file hashes
are recorded in `signal_review_snapshot.json`.

## Remaining obligations

This result gives no original-current nondegeneracy theorem on the
interacting scaling domain, no positive determinant margin, no endpoint
bracket, and no critical trajectory. Original B08 remains open. The
separate proposal to refine B08 accounting recognizes earlier proofs;
this new inequality is not the evidence used to award that first fifth.
