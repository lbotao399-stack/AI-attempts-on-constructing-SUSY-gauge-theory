# Separate internal AI mathematical review

Reviewer: OpenAI Codex (GPT-6), distinct agent `bridge_review`, for human
operator Guo Shaoyang. Date: 2026-11-30 UTC. This is internal AI review,
not human refereeing or Lean kernel verification. No scientific credit.

Recorded proof `bridge.md` SHA-256: `6410c6b9676519b9cb51c769e1f033e2fb6c3057fba01babe79771b66b16f0d7`.
This hash was recorded after concurrent author edits and is not a preserved
pre-repair revision. Initial objections refer to the text read earlier;
no hash of that earlier text was captured.
Source comparison: Cliff40-13 `coupled_physical_response.md` §§4–5 and
W6 `README.md` Theorem 3.2 / Proposition 4.1, in checkout at input
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

## Findings

The radius-feedback feasibility criterion is correct, including h=0,
strict root boundaries and the locality cap. It makes explicit a joint
condition already required by N14, rather than establishing an interacting
remainder estimate. The forward error weights multiply the coarser factors,
and the reverse intervals enclose candidates without proving realization.
The physical root proposition is a valid IVT implication on an admitted
fixed-output chart. The original N factor, physical unit conversion and
source determinant requirement are retained. No supplied interval is an
actual interacting signed face certificate.

The transversality formula and matching relation are inherited identities
from Cliff40-13, now arranged as interval intake tests. New content is the
quadratic radius feasibility and its joint closure/interval packaging;
do not describe the Schur identity or N scaling as newly proved physical
estimates. The omitted derivative supplier, initialization, generated-history
admission, source comparison and chart remain substantive B08 gaps.

Requested repairs sent to the author:

1. S in §4 denotes an interval. Write the exact derivative as s/t and its
   enclosure as membership in S/T. Require the divisor interval A to exclude
   zero; intersect it with [a,infinity) using the proved lower derivative
   bound if needed. Enclosing a positive derivative alone does not imply an
   arbitrary enclosing interval excludes zero.
2. Explicitly require the chart in Proposition 2 to have output coupling
   Bbar and output coordinate mu_0=u, and continuous original contractions.
3. Label the bare-error coefficient as pathwise bookkeeping, not a sensitivity
   bound between histories whose z, e and zmatch vary.

These are precision repairs to hypotheses/notation, not a counterexample to
the intended implications. Acceptance is conditional on their incorporation;
this review does not certify later unreviewed revisions or a verifier not yet
present at initial review.

## Independent checks actually run

A separate Python standard-library `fractions.Fraction` calculation tested
2,925 tuples q=i/3 (i=-3..9), c=j/4 (j=0..4), h=l/5 (l=0..4),
R=t/6 (t=1..9). It compared the stated linear/quadratic feasibility against
the exact maximum of q*r-c*r*r-h on [0,R]. For c>0, the root condition
was evaluated without square roots as q>0, D>0 and
`2*c*R>=q or D>(q-2*c*R)**2`. Output:

```
independent rational feasibility grid: 2925 PASS
three-step error orientation: PASS
```

The second check used factors (3,5,7), errors (1/11,-2/13,3/17),
and terminal input 2/19, comparing reverse recursion with the explicit
coarser-factor sum. These are finite exact checks, not analytic uniformity.

## Final re-review and disposition

All three requested repairs were incorporated and checked. The final
proof has explicit chart outputs/source continuity, a nonzero divisor
interval, exact-versus-interval derivative distinction, and pathwise-only
error coefficient wording. No unresolved mathematical objection to these
abstract conditional implications was found.

The reviewer independently ran:

```sh
python3 -I -B n1/research/cliff40_20261126/16/shaoyang_bridge_20261201/verify_bridge.py
```

It passed all six groups (216 radius cases, 3 radius negative controls,
128 endpoint histories, 5 original-scale controls, 2 source controls,
3 Schur/unit controls). Parsed output equals certificate.json exactly.
The verifier uses exact Fraction interval arithmetic, explicitly rejects
zero-containing divisors and labels all fixtures as non-interacting.

Final reviewed SHA-256 values:

* `bridge.md`: `6410c6b9676519b9cb51c769e1f033e2fb6c3057fba01babe79771b66b16f0d7`
* `verify_bridge.py`: `c1221235b8ccb7b2e49c2f79f195702017328c20e90fdd8542861a480f64068a`
* `certificate.json`: `4e25af0dc0f0597be4f4de555fe0ae21ee87b92f14e620a23fed9fe44ebe7de1`

**Verdict:** suitable as a bounded abstract bridge/obstruction draft, with
zero B08/C16 completion credit. Actual signed interacting inputs, admission
and uniform physical matching remain open. Signed: `bridge_review`, OpenAI
Codex (GPT-6), separate internal AI reviewer, 2026-11-30 UTC.

## Reproducible independent review command

The previously executed independent calculation is saved as
`review_check.py` and was executed again from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/16/shaoyang_bridge_20261201/review_check.py
```

Output again: `independent rational feasibility grid: 2925 PASS` and
`three-step error orientation: PASS`. Standard library only; exact rational
fixtures, not interacting physical input.

`review_check.py` SHA-256: `6ffce8ac39c52ce91e719124d827c07e676d6d34931c37299911883758d8168c`.
