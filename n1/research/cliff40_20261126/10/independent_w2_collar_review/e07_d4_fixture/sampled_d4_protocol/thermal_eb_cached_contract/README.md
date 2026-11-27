# Native EB/BB split from recovered original center point columns

Local read-only inventory covered the recovered near-zero archive, E07 fixtures and #160 publication stage. The #160 e6e56819 field is the canonical input U (NPY), not a propagator. The earlier all-time D4 replay created 12 point-source columns in RAM and retained only channel/geometry receipts. The resident 216-origin fixture's mark receipts and factor restart identity likewise omit propagator bytes; it is a different U/mass anyway. The original scalar archive alone has no substitute for the split. After the initial inventory, the independent pointwise replay supplied its exact anchors.npz (SHA256 7953ccdc…, producer anchor_replay.py); this package reuses only center. No new solve, factorization or chain was performed here.

Smallest existing-input contract: anchored original U700050 (raw SHA f4dfe913…), N6 AP time, origin 0 at t=0, mass −1/5184. Pass the original solution D^{-1} b as complex128 shape [1296,4,3,4,3] or [1296,4,3,12], native (site, sink spin, sink adjoint color, source spin, source adjoint color), 2,985,984 bytes. The code rechecks Dp=b with original signed hops; factor not required if p handed in or hook reused. An archive Pfaffian log/sign is tracked separately and not created by this contraction. The actual cache has [1296,4,3,12] and is bound to the field by rechecked AP source residual.

For each sink time and plane set, use exactly the original native source relation and Wick minus, replacing the original full-chi sink bivector sum by electric or magnetic restricted sums only. The resulting real projection deck has [6 sink times,2 sink E/B,2 source E/B,2 C/Cgamma0], 48 entries. Retain ordered pre-projection Wick spin tensor [6,2,2,4,4] if desired; this is not automatically the coherent fermionic-adjoint positive Gram, nor a complete physical simultaneous-source support. Check the E+B sink sum matches original full χ at t=2, including full source. Distinct EB and BB are the source-B column at E and B sink rows. For original AP site reflection with source0 fixed, U_thermal_R deck is indexed [0,5,4,3,2,1] with time-site sign [+,-,-,-,-,-] and projector sign [+,−]. This differs from AP time-bond J reversal [5,4,3,2,1,0] and projection [+,−].

C14 use: one finite cut-resolved orientation check; t=0 contains overlap, further times must be checked for physical clover support. A reflected deterministic partner is not a sample. E07 use: only after an independently specified dimensionful normalization and trial coefficient may J−cB be formed; nothing new is inferred or fitted here. No fit or physical closure claimed.



Run (use the exact pre-existing NPY and NPZ; this checker never rebuilds the solver cache):

    OPENBLAS_NUM_THREADS=2 OMP_NUM_THREADS=2 python -B -W error replay.py \
      --field PATH/start-700050.npy --anchors PATH/anchors.npz \
      --native-dir PATH/untouched_upstream_53_sources \
      --archive-receipt PATH/near_zero_one_source/receipt.json > receipt.json

Input native SHA, shape, raw U identity, prior receipt and exact cache SHA all checked. Runtime stamps and final floating bits are not fixed. Reference receipt contains the full ordered pre-projection Wick tensor separately in real/imaginary arrays, and all 48 projections + their deterministic reflected counterparts. Its archived t2 magnetic-origin E+B check prevents using the wrong sink/source order. No coefficient c is inferred. Required E07 D4 arithmetic and C14 canonical full-support signed estimates remain distinct.
