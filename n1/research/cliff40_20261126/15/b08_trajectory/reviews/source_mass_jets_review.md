# Independent internal review: complete compact source mass derivatives

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked
`/root/b08_scope_review`. Author: `/root/b08_source_domain` of the
same model family. This is internal AI mathematical review, not
external human refereeing or formal verification.

**Mathematical decision:** accept the displayed deterministic compact-atom
mass estimates and their spatial extension, at the original forest-block
scope. The actual normalized mass response still requires connected gauge
estimates. The theorem does not complete B08 or establish physical signed
source normalization. The exact reviewed files and independent executable
result are recorded in `source_mass_jets_replay.json`.

## Immutable inputs and actual block

The compact inverse, source, quartic and actual-law inputs are pinned to
PR53 at `dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`. The author records their
individual Git blobs. I compared the inverse/source/pair/quartic/law texts
with the separately fetched byte-identical copies used by the mass-flow
author, and fetched the two additional inputs directly:

- Fine gap and weighted inverse:
  `n1/research/stage30_20261124/wilson/fine/gap_and_locality.md`,
  blob `7c673e29fe984e0714495bbea9691dc089ea9be0`.
- Existing actual one-step mass theorem:
  `n1/research/october_ym_majorana_20261124/wilson/mass_root/one_step_mass.md`,
  blob `85e68972e77c939b29108a3137c704b42b267049`.

The distinction between the forest average and PR166's variable centered
shortest-path average is essential and is explicit. The proof uses the
forest inverse bound 2592. It never substitutes the centered-block bound
108 into a different conditional law.

## Calculations checked

1. The complete inverse mass derivative follows by differentiating the
   inverse identity at fixed original fields. The induction has exactly
   the factorial and the full power of the same inverse. It needs no
   diagonalization. The compact-atom product inequalities charge every
   rooted factor, so the rooted price has the additional factor `n+1`.

2. The normalized Pfaffian logarithm is on the original accretive branch.
   Its `n`th mass derivative has coefficient
   `(-1)^(n-1)(n-1)!/2` multiplying the complete trace of the `n`th inverse
   power. The full twelve-dimensional block trace costs twelve. Combining
   these two factors with all `n` root placements gives exactly
   `6 n! root(G) row(G)^(n-1)`. This is a rooted activity estimate, not a
   bound on an extensive scalar trace independent of volume.

3. Differentiation of the retained-retained, original-retained and
   original-original source kernels gives all three signs in equation
   (10). The original-original contact is retained. The two possible
   rooted average factors produce both copies of `row(G)^(n+1)` in the
   retained kernel; the mixed kernel has one such copy. The factors
   `243 exp(162a)`, `9 exp(81a)`, `72`, `144`, and the two endpoint
   rotation costs match the pinned source theorem.

4. The source map is the canonical original-source endpoint rotation.
   The final text correctly requires additional row/column/support
   bounds for a different source-row family. The result does not silently
   claim uniformity for arbitrary unbounded source rows.

5. Same-exterior subtraction cancels every atom missing the changed
   links. The double difference retains only connected supports meeting
   both sets. Products of inverse atoms preserve that support property.
   Thus the factors two and four, the changed-set count, and the
   exponential separation factor of equation (13) are inherited at the
   same support exponent. Arbitrarily rough common exteriors remain.

6. The complex mass displacement is controlled by the Neumann series in
   the complete compact-atom algebra. The row sum is geometric, the
   rooted inverse sum is its first derivative, and the trace logarithm
   cancels the integer in its denominator against the root-placement
   count. Equations (16) and (16a) retain the full scalar and all three
   source kernels. The explicit sufficient disk is `11/(32 B_16)`.
   No estimate places the actual interacting critical displacement
   inside that disk, and the text states this limitation.

7. The spatial extension uses the original weighted-similarity inverse
   bound, not a repeated unweighted convolution. Similarity commutes
   with powers, yielding `(4M)^(n+1)` without losing the spatial exponent.
   Inserting one local link derivative into every possible location gives
   exactly `n+1` terms. Their common norm is
   `3 n! * 4 * (4M)^(n+2) exp(20 lambda)`, which reproduces
   `n!(n+1)(4M)^n A_D` after summing. The corresponding diagonal-inverse
   estimate uses the already conservative `A_G`. At `n=1` the retained
   gradient cost is exactly `8M` times its existing price.

8. Mass differentiation precedes any mass-dependent stationary shift or
   whitening. Applying the coordinate bounds afterwards at a fixed mass
   loses no Jacobian or parameter contact. The normalized identity keeps
   the complete centered score and explicitly distinguishes a derivative
   at fixed output coupling.

## Corrections made during review

The author clarified the canonical-source restriction, corrected a
typesetting error in the mixed-source factor, and expanded the complete
source displacement bound rather than leaving its substitution implicit.
The added spatial section was separately checked after it was introduced.

The original local source mirrors had one additional terminal newline.
Their mathematical text agreed with the pinned inputs; the author was
asked to repair only that extra byte when the resulting Git blob matched
the pin. This is a provenance correction, not a change in an imported
proof.

The existing complete mass-insertion and cumulant identities are correctly
attributed. The bounded new estimates are the explicit local compact-atom
prices, their same-exterior derivatives, the complete mass displacement,
and the unchanged spatial exponent for higher mass gradients.

## Scientific scope

The complete density is kept as its exact exponential, and its scalar
Pfaffian is the lifted block multiplier. Integrating the retained Majorana
field still brings back the complete physical Pfaffian and signed
normalization. The inverse estimates do not transfer to a physical
massless inverse. Positivity of the lifted body does not replace physical
normalization. The bare deterministic estimates do not assert a closed
interacting input class or a fixed-output critical trajectory.

The supplied exact finite check is an auxiliary nonnormal charge-compatible
matrix example. It checks all fields and sources of that fixture and the
displayed finite algebra; it is not a physical lattice or a cutoff-uniform
certificate. Volume uniformity in the theorem comes from the written
compact-atom proof and its pinned inputs.

**B08 remains open.** No construction point or route-score change is
supported by this component alone.
