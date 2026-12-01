# Independent internal AI review: centered-block obstruction

Human operator: Li Botao. Reviewer: coordinating ChatGPT, GPT-6 Astra Pro,
separately tasked from the `task_map_audit` author. Date: 25 November 2026,
America/Los_Angeles. This is a same-model-family AI review, not external
human refereeing or formal verification. The reviewer authored the separate
thermal-winding note; that note is reviewed by `determinant_curvature`.

## Accepted result

The actual raw centered average cannot supply the literal all-fine-translation
invariance of the October incoming `Rep` on any nonempty open mass interval.
The explicit failure persists in every positive small-link and small-curvature
neighborhood. The complete coarse pushforward and the different polar block
are outside this obstruction. Possible isolated mass values with coincident
multipliers are retained. The thermal/origin-family covariance and the
conditional two-coefficient curvature identity are accepted at their stated
scopes. Full C15 admission is not supplied.

## Independent derivation

1. I independently counted the centered paths that encounter the exceptional
   root bond. For an endpoint of path length `k` with the selected coordinate
   positive, exactly `1/k` of its shortest paths encounter that bond first.
   The four multiplicities are `1, 6, 12, 8`, so the sum of the complete
   mixing losses is

   \[
   6\frac12\frac12+12\frac13\frac23+8\frac14\frac34
   =\frac{17}{3}.
   \]

   Multiplying the adjoint character loss by the four spinor coordinates and
   the squared `1/9` block normalization gives exactly

   \[
   \frac{16}{81}\frac{17}{3}(1-\cos\theta)
   =\frac{272}{243}(1-\cos\theta)
   =\frac{2176t^2}{243(1+t^2)^2}.
   \]

   The seam sign is common to every shortest path with the same endpoints
   and cancels in the Gram trace. Every unaffected cell cancels as well.
2. On the complete `12V`-coordinate space, the square of the normalized
   monic Pfaffian is the ordinary determinant. Comparing their next powers
   fixes the Pfaffian coefficient to one half of the full trace. The Wilson
   trace is `48V` and is unchanged by the translated link. The nonzero
   coefficient is therefore exactly `-1088 b t^2/[243(1+t^2)^2]`.
   A degree `6V-1` difference cannot vanish on an open interval. The note's
   finite set of `6V` positive candidate masses is consequently sufficient
   without computing a giant determinant. This argument does not locate a
   specific root or claim failure at every mass.
3. The rational link in the note has norm distance
   `2|t|/sqrt(1+t^2)` from the identity. All its nontrivial plaquettes are
   that link or its inverse. This proves the claimed arbitrary-small-field
   quantifier. The positive bare Pfaffian follows from the explicitly cited
   complete accretivity and reality input; no zero or sign change is used.
4. I directly read the pinned October declarations
   `Activities.Valid.moves`, `Rep.Lawful.labels`,
   `YM.Push.Local.eval_pull`, and the `Intake` dependency. Their full label
   moves imply invariance of the entire represented density under every
   fine translation. The unchanged Wilson density is positive and
   translation invariant. Thus the computed multiplier gives the claimed
   obstruction to that exact incoming representation.
5. The surviving signed coordinate group has `3! * 2^4 = 96` elements.
   Its seam cocycle is the winding character of integer affine lifts. The
   note retains the central gluino parity rather than identifying it with
   the identity on odd sources. I checked the charge-preserving spin
   generators, the path bijection for center-compatible translations, the
   source contragredient action and the axial block insertion.
6. I read `VerifiedReset/Isotropy.lean` at the pinned archive revision.
   The proposed restricted argument correctly uses each actual
   `total_turn`, the mirrors to kill distinct-plane coefficients, and
   spatial permutations only within the electric or magnetic orbit.
   The two diagonal bounds follow separately from the same `Projects`
   estimate. Their difference remains, with bound
   `2c/p.threshold^2`. The added explicit `G.Simple`, `Projects`, and
   `n.val >= 4` assumptions match the source. The six homogeneous tensor
   directions are not used to erase coefficients depending on block phase.

## Clarifications incorporated before acceptance

The author made the open-interval quantifier explicit, retained possible
isolated mass coincidences, preserved phase-dependent slots at a fixed
block origin, and distinguished the physical coefficient-three retained
kernel from the original unrescaled N15 convention. The physical kernel
keeps the same fine stabilizer and changes only the field-independent
factor `3^(-6Vc)`, so it cannot remove the trace obstruction. Inline
mathematics and the verifier's integer-only parity implementation were
also corrected before this final review.

## Exact replay

I ran the final verifier in a temporary output directory and compared its
certificate bytes with the published certificate. They agree exactly.
The command is the one documented in the packet README, with a temporary
`--output` path. It covers all 633 shortest paths, 81 endpoints, five
rational links, 155520 seam-edge identities, 82944 affine cocycles, all
reflection/exchange spin generators, and the stated mirror/orbit equations.
The finite code does not evaluate the full lattice Pfaffian. The all-volume
result follows from the analytic trace and polynomial arguments above.

| Reviewed file | SHA-256 |
|---|---|
| `thermal_centered_obstruction.md` | `ca360cee6287ed07117e602f634d9b40de7e7e3bf301150e90aa1bda4201a74b` |
| `verify_centered_obstruction.py` | `35c6ec661ea45167deb5d0ad799caf6824d9924e9de965de215c3e07608892ac` |
| `centered_obstruction_certificate.json` | `ebf04bc49ee58eafeb8bc1e9dfb88a5dd46eb4ce3fd54c274770b5999c515ec0` |
| `source_registry.json` | `3c1059ae14a140169ff2919678eff836d6bba685fcda0d78c13dd9f72ee815ca` |

## Decision

Accept the bounded obstruction, exact subgroup/origin-family transport,
and conditional curvature replacement. The literal input-admission
shortcut is ruled out. Keep the full positive producer task and C15
open: an origin-indexed intake or a different exact organization must
still be proved. No score, source normalization, or counterterm changes.
