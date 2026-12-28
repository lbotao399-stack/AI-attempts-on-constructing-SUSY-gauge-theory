# Independent internal AI review

Reviewer: OpenAI ChatGPT / Codex agent `/root/review_endpoint_packet`, distinct from the primary author. Human operator: 郭绍阳 (Guo Shaoyang). This is an internal same-system AI review, not external human refereeing or a formal proof check. The review concerns only the bounded claims in this packet; it does not accept B08 completion.

## Result

No mathematical sign, normalization, or scope blocker found in the two new notes at the reviewed contents below. Acceptable as a bounded research draft with the explicit open endpoint problem. The requested physical two-endpoint bracket remains unproved. In particular, the packet computes no actual signed value of the transverse projection at either endpoint and no numerical relative error gap there. Its relative threshold is an exact diagnostic condition, not an evaluated physical certificate.

## Analytic checks

1. Starting from the pinned exact source identities `p=<b,d x-G y>` and `D=W-<b,c2 x+c1 y>`, I independently substituted `<b,y>=z+d a/G`. This gives `p=-Gz` and `D=W(1-a/G)-c1 z` with the stated signs. Orthogonal projection onto x and `y-dx/G` gives `M>=a^2/G+Gz^2/K`. The claimed minimum is an information-theoretic Hilbert-space minimum; the note correctly declines to assert physical realizability of equality cases. The K=0 and zero perpendicular-magnetic-norm cases yield p=0 and are explicitly separated.
2. The original remainder is `r=p-mD=<b,q+mv>-mW`; retaining the `-mW` offset is necessary. The mixed norm term is `2m<v,q>=-2m c1 K`. This agrees with the inherited coupled numerator/determinant covariance. A symmetric magnetic norm enclosure supplies no strict endpoint sign, however small its radius. Actual signed projection control is still needed.
3. All raw products keep their two independent histories and their original Z-squared normalization. The center cutoff section uses the original denominator and carries the omitted signed errors. The imported -5/2 rate is not represented as an explicit finite-cutoff error constant or onset. The shrinking left endpoint remains in the stated common forest interval, but no tuned-mass inclusion is proved.
4. The physical stress test correctly extends the inherited zero-clover/nonzero-force field by continuity. For each fixed finite N and each proposed finite majorant constant, a nonempty open set violates the bound. Product Haar measure assigns positive mass to this set. The original positive-mass Wilson operator has positive real part bounded below by m; hence its real, vacuum-oriented Pfaffian is strictly positive on the connected compact link space. The same open set therefore has positive mass in the actual positive-endpoint physical gauge law. This argument does not use a positive negative-mass Pfaffian or replace a signed numerator by an absolute measure.
5. The perturbation estimate is consistent: four-link telescoping costs 4h per leaf, the original anti-Hermitian four-leaf clover average costs at most 4h in operator norm, and six 2-by-2 clovers at N^4 sites give `6*2*16*N^4*h^2=192*N^4*h^2`. Strict small-action and small-plaquette neighborhoods exist by choosing the alternating amplitude nonzero and sufficiently small before applying continuity.
6. The nonzero linear coefficient cannot cancel against degree-three Grassmann coefficients. Conversely, this coefficientwise obstruction does not determine the source-contracted or Haar-integrated numerator: the original current vanishes at the displayed field, and nearby contributions can cancel. The note states this essential limitation clearly.

## New versus inherited

The full original field witness, its Wilson force normalization, and the complete cubic replay are inherited from #239, not new results of this packet. The new contribution is the extension to an infinite essential supremum on positive-measure original physical neighborhoods, including arbitrarily small action and plaquette caps. The projection reduction is a new explicit reorganization of the inherited complete-column identities; it is not a new physical sign theorem. The #223 tail rate and the #239 positive-endpoint absolute-budget failure are inherited and labeled as such.

## Commands actually run by this reviewer

Working directory: `n1/research/shaoyang_b08_endpoints_20261201` in the isolated checkout. Python executable: `/tmp/shaoyang-susy-01-venv/bin/python`.

- `python -I -B verify_projection.py`: pass, 11 symbolic identities and the constant 192.
- `python -I -B inputs/verify_complete_ward_clover_cancellation.py`: pass, 2 exact groups on N=36; 18 full-clover representative checks, 36 full action direction/color derivative checks; all four cubic outputs retain 329 monomials at each representative.
- `python -I -B inputs/verify_actual_margin_scope.py`: pass, 2 exact groups; first admitted strict improvement 2982, positive-endpoint constant 9704448/64825, hyperbolic sine 5185/13442112.
- Independently loaded all nine entries in `sources.json`, recomputed their SHA256, and compared their bytes with `git show <full-source-commit>:<original-path>`: all nine match exactly.

These are finite algebra/source-integrity checks. I did not evaluate the complete physical Haar integral or independently reprove the imported all-cutoff frequency/tail theorems.

## Reviewed content hashes

- `signed_projection.md`: `c7ba64560674409d66010e5375df523b08a5696887941eaadcf1fb74917b6df6`
- `physical_stress_test.md`: `c65556f55985d13c232dd9d2f76e3b82f5cb3cdc92fb5901c69470d33f77d51b`
- `verify_projection.py`: `9d97883b9184d66ec38e16fe7edf79012bd4af9ee6c4c279948e30d0407a04ee`

## Remaining acceptance gap

Obtain a signed enclosure of the actual z at an endpoint with error strictly below its nonzero signed center, together with a determinant margin on the needed domain. Then obtain the opposite sign at the other endpoint or a controlled residual sequence satisfying the original N-times-mass condition. The essential-supremum obstruction eliminates one pointwise proof strategy; it neither proves nor refutes those integrated obligations. No issue closure, score change, main merge, or full B08 acceptance is recommended.
