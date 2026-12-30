# `SquareNotClosed`

If the anomaly is not zero, `Q̄_- B ≠ 0` for every nonzero left scalar `B` of dimension four and right weight two (in the free limit `B` is `tr F̄₊₊²`).

Proved from the leaf `ShortDistanceFrame`: `Recon.squareNotClosed` (`Recon/Proof/SquareNotClosed.lean`). The other premises are proved nodes and `DimUp`: a variation raises the dimension by at most
one half. The list of names gives it (`dims_of_names`).
**A proof of `ShortDistanceFrame` must not use the curl identity**, because the notes and `Ring.lean` prove the curl identity with `SquareNotClosed`.

The argument. Let `S = Q̄_+(R_{1+})` and `E = Q̄_- S`. By the anomaly `Q̄_- R_{1+} - Q̄_+ R_{1-}` is a nonzero multiple of `λ_1`, so `E ≠ 0`. Suppose `Q̄_- B = 0`.
At a short distance `x` the singular part of the product of `E` and `B` is then `Q̄_-` of the singular part of the product of `S` and `B`. In the free limit it is a nonzero multiple of `tr λ_1 F̄₊₊`, which has
right weight one. This field is not a limit of fields `Q̄_- V`: such a `V` would have right weight three halves and dimension at most three, and there is none.

| Part | What it says | File |
|---|---|---|
| `AnomalyFacts` | four finite facts about the free polynomials | statement `Recon/Stmt/Anomaly.lean`, proof `Recon/Proof/AnomalyShell.lean` and `Recon/Proof/SquareNotClosed.lean` |
| `squareNotClosed_of` | the argument above | `Recon/Compose/Square.lean` |
