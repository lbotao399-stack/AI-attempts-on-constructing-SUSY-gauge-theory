# Frozen near-zero archive recovery frontier (numerical, no new chain)

Starting from 17 forced and one already enumerated checkpoint, freeze
the next 27 ready 31/32 batches on distinct seeds. Use the actual Wilson
update and archived fraction plus a shared RNG tape: the proposal mask,
Gaussian vector count and uniform count are independent of spin values
and the **outer** decision. One accepted prefix and reused rejected-path
suffixes lower the search from 1,024 naïve sweeps to 528 per checkpoint
(includes one terminal tape-establishing sweep). The fixed tape's ending
RNG state agrees in every reconstructed candidate. The measured run
took 80.93 seconds and covered all 27×32 histories. All 27 had a unique
numerical archived plaquette match within 5.56e−17; nearest rejected
alternative across them differs by ≥1.10e−5. Independent saved-field
verification checked digest/price without redoing the 864 hypotheses.
If a future search has multiple candidates, preserve fields and do
not force a choice. The two selected original native results
(β4 hot seed700001/32 and β8 cold 700002/64, three masses each) matched
their archived signs and marks ≤2.57e−16, logs ≤5.46e−12.

Separately the seed700050 opening is 30/32 accepted. A prefix tree checked
all 496 possible rejection pairs with just 5,487 configured gauge sweeps
in 19.65 seconds. Unique price match at step numbers (1,22), exactly
the recorded floating price and next-best discrepancy 8.63e−6.
At the recovered batch end the original base and both endpoint channels
and signs also reproduce (≤5.38e−17 channel/5.46e−12 log-Pf error).
This is not a re-evaluation of the rejected-proposal Pf thresholds
or an authenticated original field-file recovery.

Total: 46 reconstructed batch checkpoints in this separate near-zero
archive, giving 1,472 numerical residence geometries with original
recorded counts. Actual price checks exist at batch ends only.
In the recovered β4 subset all 512 are below the all-lines holonomy
screen; β8 passes 14 of 960, including six in the extra bounded-search
batch. Counting all unresolved records adversarially, finite archive
geometric rates are [0,105/107] and [7/12832,12359/12832], respectively.
These are deliberately wide deterministic intervals, not population or
physical Pfaffian coverage. The initial 64 records are excluded. Even
identical original base/endpoint fits do not recover the unknown
importance weights for different proposals, or a Ward sign crossing.

Replay from the earlier near-zero scratch with the same gzip and sources:
`python -W error -B replay_one_reject_frontier.py` and
`python -W error -B replay_two_reject_700050.py` (1 thread), then
`python -W error -B check_frontier_marks.py` and
`python -W error -B check_two_reject_marks.py` (2 threads). Run
`python -W error -B expanded_with_two.py` (1 thread) for the geometry
and `python -B verify_one_reject.py /path/to/near-zero-scratch` for
independent endpoint digest/price/roster validation. Timing fields may
vary, and the reported floating receipt uses the audited native runtime.
