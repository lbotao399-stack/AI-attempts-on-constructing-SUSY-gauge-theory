# Native D4 on an earlier numerically recovered archive field

First run the pinned recorded-decision reconstruction in
`b08_archive_recovery` to recreate `field-819000-0.npy`. Run the
adjacent `replay_fixture.sh` to create a scratch with original+patched
source under `patched/`, then copy this folder next to it. From this
folder, with the same BLAS caps=2, run
`python -W error -B replay_d4.py /path/to/heavy-archive-replay-scratch`.
The early archive row has literal side N6, 4 source origins and original
three rational heavy masses. Stable data fields and full newly computed
D4/J sidecar are identical between actual 15.12 s and independent
15.10 s runs; runtime timestamps intentionally differ. W0 did not change,
and 54 legacy signed channels match within 1.67e−13. New raw D4 max
0.0469513091. This is a same-field postprocessing observation, not a
new transition, W1 estimator, independent sample, sign theorem, or
critical/continuum E07 proof.
