# Recovering a subset of the separate near-zero checkpoints

The previous initialization replay noted that the post-start archive has
summed accept counts, not full decisions. Two special cases nevertheless
yield deterministic **numerical** recovery:
1. Leading blocks with all/neither accepted force their decisions;
   17 checkpoint fields over 11 seeds, 544 logical transitions,
   all compare normalized plaquette price within 1e−12.
2. On β8 seed 700002 at step 32, the archive accepts 31/32.
   Enumerating all 32 possible rejection positions yields a unique
   numerical price match at rejected step 3 (discrepancy 2.78e−17;
   second best 3.20e−6). The native base and both endpoint marks on
   that replayed field match all archived signs and channels
   (≤8.68e−17 channel/1.82e−12 log-Pf discrepancy).
These are numerical replays for specific frozen data, one separately
remeasured 3-mass checkpoint, not verified raw original file identity,
full per-transition acceptance probabilities, or a Ward endpoint proof.
No new chain launched. Most of the 1,658 batch rows still not recovered.

With the same files as the near-zero initialization replay, run
`python -W error -B replay_bounded_checkpoints.py` with BLAS=1
(17.96s observed), then `python -W error -B check_checkpoint_marks.py`
with BLAS=2 (12.97s). The exact archive gzip hash is checked.

Additional finite gate checks, independently rerun:
- `c15_native_bond_fixture/branch_event_certificate.py`: original
  strict/non-strict cutoff tests, with outward intervals; unresolved
  cutoff mass is bad, not dropped. It requires the full expected set of
  cuts and rows from the trusted law. Synthetic 1/7 event cap and 5/2
  signed margin do not verify their corresponding physical bounds.
- `c16_native_projector/check_joint_covariance.py`: finite exact
  countercontrol includes covariance between shared D0 and the
  E/B projected response, not only an E/B covariance block. An
  ellipsoid using known population covariance needs actual independent
  paired histories; no such assumption from within-chain seeds or an
  empirical pilot is made. Synthetic arithmetic only.
