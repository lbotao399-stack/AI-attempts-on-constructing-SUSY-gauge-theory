# Distinct review: calibrated history and uniform running law

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, root. Human operator: Li Botao.
Date: 2026-11-25. Task: [#112][task].

**Disposition:** accepted for the interval construction, common-history
selection, and quantitative accumulation argument described in the note.
The physical step producer and the numerical estimate supplying its drift
remain explicit inputs; this review does not independently certify their
complete analytic proofs or the current compiler replay.

## Exact reviewed artifact

- `understanding/history_selection_and_running.md`
- SHA-256: `2bd2cf99b5379663e95ea9a93ac9bdee277f0d8a7c85c1543a3c290681689c7b`
- Pinned submission: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
  `submissions/openai-20261028/submission/`.

## Corrections and precision added

The reviewer restored the exact namespace
`YM.Pert.Asymptotics.zeroUp_bound`: `RawAxis` is the source filename,
not a namespace containing that declaration. The preceding family now
explicitly has its proved `C.Makes` property.

The competing trajectory in the interior-band paragraph is now explicitly
`t : Trail a p` satisfying `Competes R p N 0 t`, and its step inequalities
are stated below `N`. The calendar denominator is explicitly positive
because `Calendar.adm` gives `4 ≤ J i`.

The final conventional normalization is written directly as
`C.beta(N,p)/4`, in agreement with the earlier foundational derivation.
This avoids adding a separate coupling identifier. The uniform error
statement uses the source inequality at accuracy `4ε` before division.

## Interval and band calculations checked

The reviewer read the complete proof bodies in `Shoot/Reach.lean`,
`FullVolume/Arc.lean`, `FullVolume/Rods.lean` and
`FullVolume/Stage/Rods.lean`, together with the contracts in
`Shoot/Criteria.lean`.

`Issues.advances` applies on any nonempty closed parameter interval to an
incoming `Curve` whose actual representations satisfy `Lives` and whose
couplings lie in the incoming band. Its return has `Lives` and `Relays`;
it does not promise the output band. The note preserves this distinction.

Using the paid drift at level `m+1`, the lower barrier increment is
`(5/8)` of the leading logarithmic increment while the least forward
increment is `3/4` of it. The crossing therefore has the strict margin
`5/8 - 3/4 = -1/8`. At the upper barrier the corresponding difference is
`3/2 - 5/4 = 1/4`. Positivity uses the simple-group slope and block factor
at least 3. The three displayed barrier-to-band differences agree with
their exact source definitions.

`narrow` chooses the least point in the upper-level preimage and then the
greatest point in the lower-level preimage before it. Compactness and the
intermediate value theorem justify both choices. The two contradiction
arguments in the note preserve the direction and strictness of the
inequalities, including the possibility `d = u`. No monotone inverse is
used.

`Arc.bought` restricts the existing curve and every earlier certificate to
the same smaller interval. It retains the original top coupling as the
bare parameter and retains the original bare evaluator at the top.
Only levels in the declared interval through `N` are asserted; padding
outside that interval has no physical role. `Arc.covers` then supplies a
bare parameter reaching the common coarse reference coupling.

## The selected history is the same one

In `rod`, the chosen history is literally `(E p N).replay (k p N)`.
Its `History.Selected` fields, step certificates, zero-level calibration,
and running law are all built from this one function. No parameter is
chosen again inside the running estimate.

In `rodB`, the arcs are first built for the stronger recipe `V.tunes`.
The map `V.disappears` retains their identical replay as arcs for
`still X`. The additional returned `Competes V.tunes` statement concerns
the same selected history, rather than an independently existing one.
The reviewer read `Roof.Lyrics.tunes`, `supplier` and `disappears` in
`FullVolume/C/Songbook.lean` to check this distinction.

`deep_margin` applies to every competing history whose actual zero-level
coupling lies in `nearby a`. Its induction sums the lower `3/4` and upper
`5/4` bounds on each leading increment. The reference-offset terms have
the same factors at level zero, yielding the claimed interval around
`hatBeta` at every `m ≤ N`. This does not assert uniqueness of a successful
bare parameter.

## Complete drift accumulation and limiting coefficient

The reviewer read `Shoot/Race.lean`, `Pert/Asymptotics/RawAxis.lean`, and
the relevant `RG/History.lean` and `Lattice/Scale.lean` definitions and
proofs. The private `βCost` recursion has precisely the drift at `i+1`
in each increment. Its finite-sum expansion and the telescoping error in
the note have the correct sign and the correct range `0 ≤ i < m`.

`trajectory` uses the actual `Transfer` errors and exact common coarse
calibration. `Fits.driftSmall` bounds the ratio of the `i+1` drift to the
`i` block logarithm by `1 / J(i+1)^2`; `Fits.deep` makes this vanish.
The proof's first threshold controls the tail, while its second absorbs
the fixed finite initial cost into `ε*scale/2`. Both thresholds are
selected before `N,p`. The resulting uniform statement covers every
cutoff with `m ≤ N` and every period. It requires no summability of the
unweighted drift sequence.

`zeroUp_bound` removes the fixed reference intercept by division at
sufficiently large positive logarithmic scale. The note's explicit
threshold is algebraically the source's
`(|bar|+1)/(ε/4)`. Its displayed stronger intermediate error below
`ε/2` is valid, and hence implies the source's error below `ε`.

The bare specialization is `m = N`, with the same arbitrary period.
`scale m = log ((a m)⁻¹)` and `2*b0 G = G.slopeConstant` give the stated
coefficient. The subsequent SU(2) substitution uses the separately
reviewed source-normalized Casimir 8 and the factor 4 in the conventional
Wilson normalization; it does not alter the selected bare action.

The physical origin of the drift is kept separate. In `PCalc/Band.lean`,
`Directed.links` combines the actual `Move.δ` receipt with
`B.support.kinetic` to produce `Relays.drift`. This review checks that
consumer and its role, not the complete one-loop producer behind
`support.kinetic`. The universal step estimates, funding and delay
construction, and subsequent insertion-convergence estimates retain their
own source and verification boundaries.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
