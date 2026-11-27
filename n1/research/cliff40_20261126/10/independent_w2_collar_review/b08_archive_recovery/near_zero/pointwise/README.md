# Seed 700050 original N6 mass enclosure (portable, no solve)

Requires Python with NumPy only. From this directory:

```sh
OPENBLAS_NUM_THREADS=1 python -W error -B enclose.py \
  --source-dir frozen --field start-700050.npy \
  --holonomy-receipt positive_start_receipt.json \
  --mark-receipt mark-receipt.json
```

The script writes JSON only to stdout; no inputs are modified. Geometry/operator source bytes are from #53 at commit 9862aa2a5fe6493ebf35960501100dab6570dc5f, under n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/; either use frozen/ or use those byte-identical files from the source tree. All three are pinned and validated before any geometry module is executed. The original holonomy receipt pins the exact rational test on normalized dyadic links and the original field array. The lightweight baseline uses pinned saved scalar observations. An optional --anchors PATH_TO_NPZ enables pinned saved-vector residual and scalar projection cross-checks with zero factor solves; the 6 MB NPZ is not required and is not staged. Current bounds are conditional engineering enclosures; the exact residual identity and exact holonomy premises are separate (POINTWISE.md). This is one field, not a signed expectation or B08 root.

Regression: default and optional route exit zero under -W error, empty stderr, same enclosure bounds. Byte-mutated geometry fixture rejected at pre-execution SHA gate, exit nonzero and empty stdout.
