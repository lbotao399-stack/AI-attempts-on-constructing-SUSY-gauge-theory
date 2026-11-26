# Internal mathematical review: every fixed degree and its full mass response

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked `/root/b08_mass_flow`.
Author reviewed: coordinating `/root` agent.
This is an internal AI review, not external human refereeing or formal verification.

## Reviewed object and conclusion

The reviewed draft is `every_order_connected_mass_response.md` in the
B08 trajectory packet. Its input is the unchanged actual first compact
forest-block law at PR53 commit
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`.
The draft explicitly retains the compact complement, physical source
contacts, original orbit Haar variables and full normalized mass score.
It does not transfer the forest-law theorem to the raw centered-path
Majorana law of the preceding PR166 packet.

The mathematical argument establishes a volume-independent bound at
every fixed exterior degree and its complete normalized mass derivative.
The displayed bound loses spatial rate with degree and is not an
all-degree fixed-norm closure or a B08 trajectory proof.

## Analytic checks

1. **Independent-cut cancellation.** Even exterior atoms commute, including
   overlapping generator labels. Independent copies of the two random
   groups factor the formal generating function in this commutative
   coefficient algebra. Its logarithm has no coefficient involving every
   label across a nonempty cut. This is valid without deleting coincident
   source terms.
2. **Partition multiplicity.** In the telescoped moment-partition formula,
   a fixed cross-cut pair belongs to one common block precisely when its
   two labels are merged before partitioning. The number of blocks is
   preserved by merging, so the weighted multiplicity is exactly
   `sum_(pi partition of n-1 labels) (|pi|-1)!`. There is no further factor
   counting blocks: a specified pair belongs to only one block of a
   partition. Replacing support-union sums by sums over atom occurrences
   can only increase the nonnegative upper bound.
3. **Longest-edge cut.** The support distance need not be a metric.
   Removing a longest edge of a minimum spanning tree yields a cut whose
   every crossing edge has length at least that removed edge. The latter
   is at least the total tree length divided by `n-1`. The product of the
   two support-size sums is at most one quarter of the square of their
   total. These facts give the prefactor `2/3` and rate `kappa/(n-1)` in
   the draft's equation (12).
4. **Root and support accounting.** The expansion-radius payment is
   `2(R_N+2)` per connector. The connected fine supports and those
   connectors form a network containing the actual marked endpoints.
   The source norm's endpoint length must be the minimum fine-edge tree
   allowing intermediate vertices; it is not the pairwise-endpoint
   minimum spanning tree. An outgoing parent edge costs `5 b_N |Y|`,
   its child preimage count costs `b_N`, and the combined-site sum is the
   stated `T`. The outgoing support powers sum to `n-1`.
5. **Counting constants.** Cauchy–Schwarz for the squared total support
   size contributes one factor `n`; choosing where its two powers sit
   contributes another. The root choice contributes at most `n`, and
   there are `n^(n-2)` labeled trees. The total support power is `n+1`;
   `product k_j! <= (n+1)!`. Division by the actual logarithm coefficient
   `n!` therefore gives `(n+1)n^(n+1)`, exactly the factor in equation (6).
6. **Mass response.** There are `n` places for the complete derivative of
   the quadratic insertion. The normalized-law derivative adds the
   complete connected score as the `(n+1)`st occurrence. The latter keeps
   the factor `1/n!`, so its estimate is `(n+1)` times the normalized
   `(n+1)`-atom bound. Both powers in equation (8) are correct. Allowing
   the root to sit in the score support is only an upper bound; it does
   not replace the physical marked endpoints.
7. **Limit of the estimate.** The intervals `0<nu<kappa/n` have empty
   intersection over every degree. This proves only that these majorants
   do not supply a single positive spatial exponent. It does not prove
   that the actual law lacks stronger connected estimates. The draft
   distinguishes those statements and leaves physical signed terminal
   normalization and the repeated interacting trajectory open.

## Corrections requested during review

- State explicitly the fine-edge endpoint-tree convention in item 4.
- Derive the mass-response identity for the complete `q_2` first, then
  insert any absolutely convergent connected atom representation of
  `partial_m q_2`. The new product representation of `G^2` need not be
  termwise identical to derivatives of one previously chosen `q_Y`
  decomposition. The exact whole-polynomial identity avoids an
  unnecessary interchange or representation-identification claim.

Both requested clarifications were applied before final acceptance of
this bounded theorem. The reviewer read the revised complete-polynomial
mass identity and its subsequent fresh atom expansion. The exact command
`python3 -I -B verify_every_order_connected_mass_response.py --check`
was independently executed and passed. It checked 84 merged-pair partition
multiplicities, 120 formal independent-cut cancellations, 18 normalized
mass identities and 18 omitted-score negative controls, 896 support-tree
fixtures, and 50,068 rooted tree/power placements. The mass fixtures are
complete eight-state, three-spin auxiliary scalar laws; they are not
physical Wilson systems or a finite check of all original physical
sources. The even-exterior extension is justified by the commutative
algebra argument above.

A final attribution/scope update was also reviewed: the normalized
mass-cumulant differentiation identity is credited to the existing
complete mass-response and mass-mark papers; the new claim is its
spatially summable estimate. The final scope states correctly that a
different direct proof of B08 need not establish this particular
all-degree norm, and that full retained-field integration and the
signed physical normalization remain uncontrolled here. These edits
change no mathematical coefficient or program.

The accompanying receipt records the final reviewed proof, checker and
certificate hashes and the actual replay output. The analytic result is
accepted at its declared first-block, every-fixed-degree scope. Its
all-degree uniform spatial and source norm, repeated physical trajectory,
and B08 completion remain open. No scientific credit is awarded by this
review.
