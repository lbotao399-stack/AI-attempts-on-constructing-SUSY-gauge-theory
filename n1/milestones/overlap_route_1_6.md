# Map 1.6.0: an independently scored adjoint overlap construction

Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Implementation: ChatGPT GPT-6 Astra Pro root. Distinct scientific scope review:
GPT-6 Astra Pro `/root/overlap_score_review`. Scoring task: Issue #307;
physical research: Issue #305 and PR #308, following merged PR #306.

## Fixed meaning of 100 and 51

This is a fourth coherent regulator route within the existing construction
map. Its target remains the same interacting, untwisted four-dimensional
N=1 SU(2) theory, full physical source hierarchy, continuum and volume limits,
positive reconstruction, renormalized supersymmetry currents, all four real
supercharges on one common dense domain and the stated supersymmetric vacuum.

All 75 milestone identifiers, all 86 atomic gates, their full acceptance
clauses, dependencies and weights are retained from map 1.5.0. The new route
has a separate status and pinned evidence for each gate. A complete gate earns
its exact weight; a partial, open or blocked gate earns zero. Refined parents
receive no award beyond their completed descendants.

| Area | Unchanged budget | Initial overlap baseline | New C08 proof | Current overlap |
|---|---:|---:|---:|---:|
| A: complete finite regulator | 10 | 9 | 0 | 9 |
| B: physical source and regulator interface | 10 | 1 | 0 | 1 |
| C: ultraviolet construction suppliers | 25 | 0 | 1 | 1 |
| D: interacting continuum theory | 20 | 0 | 0 | 0 |
| E: supersymmetry currents and contacts | 20 | 0 | 0 | 0 |
| F: supercharges, algebra and vacuum | 15 | 0 | 0 | 0 |
| Total | **100** | **10** | **1** | **11** |

The current assessed values are generated from the ledger; consult
[assessment.json](assessment.json) for their review/publication state.
Registering the route recognizes an old-evidence baseline and is not itself
a new mathematical result. The subsequent C08 theorem earns one new point
under the unchanged criterion. Wilson remains `1012/25=40.48`; native route
totals remain 25 and 26. The headline is the maximum coherent-route score,
not their sum. No old route points are inherited automatically.

An overlap score of 51 requires actual completed obligations of total weight
at least 51 on this one route. Even completing every A/B/C gate gives only
`10+10+25=45`; at least six points must therefore come from complete D/E/F
obligations. Finite kernel identities, numerical tests, route registration
and a partition lower bound alone cannot meet that threshold.

## Regulator and assessed mass domain

The route is exactly the complete measure in
[the overlap packet](../research/overlap_adjoint_20261205/README.md): SU(2)
links, one full adjoint Majorana field, literal donor normalization
`overlap=(1+chir polarity(H))/2`, the fixed positive orientation and deformation
`D_m=m+(1-m)overlap`, and the explicit smooth positive-type plaquette factor
multiplying the Wilson factor in every numerator and denominator. Gauge and
spatial directions are periodic; the temporal fermion direction is
antiperiodic with even extent. The physical finite measure is assessed for
real `m>=0` and `beta>=0`. Negative masses in the spectral note are a
polynomial/sign continuation, not a nonzero gauge-normalization theorem.

All spin/color coordinates, gauge links, topological components and
zero-mode-saturated source coefficients remain. The full coefficient norm
used in the microscopic estimates is not silently equated with the absent
B04 physical temporal/reflected representation.

## Initial baseline and genuine new proof

The initial reviewed input is main
`0c2c072c82f4277005d65c7e01bd26b176d83e1e`.
The distinct baseline review was published at
`d712caa70bd46cc6ddf427afa395af3f0edb82f0`.
It accepts precisely

\[
A01+A02+A03+A04+A05+A06+A07+A08+B01
=1+1+1+2+1+1+1+1+1=10.
\]

The [86-atom review](../research/overlap_adjoint_20261205/overlap_baseline_review.md)
records every remaining gap and hashes the unchanged acceptance statements.
A05 uses its complete finite-matrix alternative; A06 has no unresolved
infinite determinant or spectral cutoff. Those are actual applications of
the existing criteria, not revised normalizations or discounted obligations.

The new [C08 proof](../research/overlap_adjoint_20261205/density_continuation_mass_endpoint.md)
and its distinct review were published at
`292c6fc89a707bb38a19bf7f69b0deb72c1dbdf9`.
It proves a fully explicit common auxiliary-mass trajectory for all fixed
polynomially bounded smooth-row source families, including gauge-dependent
tests and saturated sectors, at the same physical cutoff. The declared
volume-dependent estimate is used before choosing the trajectory. This
does not prove interacting critical-mass tuning, cutoff-to-cutoff convergence
or a uniform massless physical-source bound. Only C08 changes status.

## Preserved scientific barriers

- A09 needs the full external-center and mixed axial response. Even index,
  smooth-family index bridges and an algebraic order-four map do not prove
  the missing all-admitted statement.
- B02 needs joint physical reflected positivity or an actual normalized
  full-source comparison with the required error. Pure-gauge positivity is
  insufficient.
- B03–B07 need the physical temporal/reflected source forms, full insertion
  map and contacts, source bounds and consistent box embeddings. A massive
  matrix inverse or coordinate-source Gram bound does not discharge them.
- B08–B10 require a compatible interacting trajectory and the same complete
  physical source law through the construction. Every existing alternative
  complete-proof option remains; Wilson's endpoint method is not imposed.
- C01 needs the actual fine fluctuation block, which differs from the gapped
  Wilson kernel used to define overlap. C14–C18 still require physical-source
  integrability, actual output membership, tuning and arbitrary-depth bounds.
- All D/E/F obligations keep their full continuum, current, contact, domain
  and vacuum requirements.

## Reproducible accounting and review

The complete original `n1/milestones` Git tree
`6cc4d2261c529f61fc26ea8fb279b1975c920817` is retained as
`history/map_1_5_0/`; no historical files are rewritten. Its ledger blob is
`054ebaff99a26dfeb422657887209afeaa043915`, and its assessment blob is
`e253fdda1645619f74d8a6841bd0f99ff0d7bf1a`.

The new builder starts from that frozen ledger and binds actual immutable
proof/review commits. The new route is recorded as previously unassessed:
the old three-route historical scores are not padded with a fictitious zero.
The ten-point recognition is isolated in its route-registration baseline;
later new proofs have zero accounting-only increment and cannot replay
already credited atoms or proof commits. Existing route status records and
evidence availability are preserved; this addition does not re-audit their
historical main-only classifications.

Run the builder with the real published review/proof pins, then

```sh
python3 -I -B n1/milestones/manage.py render
python3 -I -B n1/milestones/manage.py check
python3 -I -B n1/milestones/test_overlap_route_scoring.py
```

The coordinator is refreshed only after a real scoring commit contains the
exact generated assessment bytes. Scientific scope and implementation
reviews are distinct internal AI reviews. Validators check accounting and
provenance; they do not certify an analytic theorem or grant score 51.
