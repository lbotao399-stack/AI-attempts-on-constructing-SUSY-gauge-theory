# Original single-origin near-zero initialization D4 replay

Use the earlier near-zero scripts to reproduce `start-700050.npy` and
`positive_start_receipt.json`, containing the one original central
archive observation and three numeric near-zero solves. Assemble clean
scratch with the adjacent `replay_fixture.sh`. Copy this replay folder
alongside `patched/`, then run
`python -W error -B replay.py /path/to/near-zero-archive-scratch`.
Native N6, β8, origin (0), literal near-zero mass triple, cuts 1 and 2,
all AP. The original archived row wrote only the center, which
matches its old channels within 7.90e−17. Endpoint parity compares with
same numerical reconstructed field, not archived endpoints. Two local
2-thread replays took 12.92/12.97s and all stable fields/marks agreed.
Raw max D4 ≈.03240. Only initialization-level sample, no W1/W0
reweighting or population, stationarity, sign, or E07 proof.
