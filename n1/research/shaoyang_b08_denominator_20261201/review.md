# Distinct internal AI review

Reviewer: OpenAI Codex, separate agent `/root/denominator_review`, under Guo Shaoyang's task. This is internal AI review, not external human refereeing or formal proof verification. The reviewer did not author the reviewed derivations or test fixtures.

Reviewed: `README.md`, `correlated_history.md`, `margin_and_tails.md`, `stress_tests.md`, `verify.py`, and the relevant defining passages in pinned `inputs/two_history.md`, `inputs/longitudinal.md`, `inputs/cut_rate.md`, and `inputs/running_domain.md`. Imported source hashes were independently replayed. Imported upstream analytic theorems are used at their stated scope, not newly certified by this review.

## Verdict

The new algebra and conditional estimates are sound. This is acceptable as a bounded **draft method/obstruction packet**. The mass interval in M4–M5 now explicitly has positive length and lies in the original physical domain with Z(m)>0. It is **not acceptance of an actual B08 determinant margin or cutoff-uniform inverse-tail exclusion**. No endpoint-sign, tuned-mass, trajectory, or scoring claim is supported.

The reviewer requested that interval clarification directly from the author; the author applied it and the reviewer reread the corrected passage. No mathematical correction to the displayed formulas is required.

## Independent derivation checks

- C1: replacing each covariance by its definition leaves exactly `(Zg/Z)^2(E a1 E b2-E a2 E b1)`. This equals the original determinant because each normalized physical readout is `(Zg/Z) E_q a_i` or `(Zg/Z) E_q b_i`. Gauge-only q is positive; no positivity of the Pfaffian is used.
- C2: conditional independence of the two interiors gives `E_pi(a_i b_j)=E_nu(A_i B_j)`. Its covariance is the exterior covariance, which survives conditional centering. C3 holds even for complex bilinear covariance, by applying ordinary absolute-value Cauchy–Schwarz to centered factors. Triangle inequality proves C4. The ±1 fixture saturates the covariance allowance.
- M2: the reverse triangle inequality has the correct scale c2 squared and the retained-vacuum conversion has the correct orientation. The asymptotic argument needs alpha strictly less than 5/2 unless constants at the boundary are separately controlled. No numerical onset follows from the imported limsup.
- M3: the imported identities give `delta/c2^2=a<x,y>-<Jx,y>`, with `||Jx-a x||^2=1-a^2`. Nonzero r alone gives no lower bound on its pairing with y. The auxiliary E/B fixture has Gram eigenvalues 1/2 and 2 while the pairing is `-576 epsilon/625`; all calculations are exact.
- M4: factorization of a nonzero degree-d polynomial and the union of d radius-`(Bu/|a_d|)^(1/d)` disks gives the asserted real-length estimate. This requires neither real roots nor square-free p. M5 follows by integrating `min(1,K t^(-1/d))` against `q t^(q-1) dt`, split at `K^d`, yielding `K^(dq)/(1-dq)`. Multiplicity k gives local integrability precisely for q<1/k under a density bounded above and below; the stated divergence conclusion needs only a lower density bound, as written.

## Actual replay

Command run independently from the isolated checkout:

```
python3 -I -B n1/research/cliff40_20261126/15/shaoyang_b08_denominator_20261201/verify.py
```

Publication note by author: after this replay the unchanged script and packet were relocated to `n1/research/shaoyang_b08_denominator_20261201/` to give them their own generated index row. The command above preserves the actual reviewed-run location.

Result: PASS, 6 immutable source files and 5 finite algebra groups. The reviewer read the script and confirmed it executes the declared rational fixtures; it does not evaluate the interacting N=36 gauge integral. Repeated author/reviewer runs do not count as additional primary groups.

## Remaining suppliers

A retained signed determinant lower bound exceeding the error at the same actual mass, or actual nonzero polynomial coefficient plus usable normalization constants, is still missing. The polynomial sublevel theorem concerns Lebesgue sampling of mass, not a random fieldwise denominator and not a tuned-mass certificate. The counterexamples delimit inference rules only; they do not demonstrate a Wilson counterexample. These limits must remain explicit in the PR and handoff.
