# Independent finite real-momentum diagnostic

`check.py` implements the actual bare Wilson and hard-two incoming covariance, normalized centered box, positive link line and all nonprincipal aliases before the ordinary step. B1 independently checked the sorted exterior signs, real sharp, exact physical L^-4 counting factor and actual H_l/H' normalization. Run `python3 check.py` with NumPy (float64); six examples. Exact script SHA256 `91c8976929af9dc92814cde5077f620349d7c86c5b845349bdfb18e11acaca6d`.

| Incoming | L | J | κ | residual corrected | residual stale | metric residual corrected |
|---|---:|---:|---:|---:|---:|---:|
| bare | 5 | 4 | .1 | 1.13e-16 | .401240142 | 0 |
| bare | 3 | 4 | .2 | 2.41e-17 | .177557257 | 1.11e-16 |
| bare | 5 | 5 | .3 | 3.13e-18 | .0227757051 | 1.11e-16 |
| hard2 | 5 | 4 | .1 | 7.85e-18 | .391764260 | 2.22e-16 |
| hard2 | 3 | 4 | .2 | 4.05e-17 | .172357664 | 2.22e-16 |
| hard2 | 5 | 5 | .3 | 7.76e-18 | .022504479 | 1.11e-16 |

The residual is max absolute entry of D_l^sharp T_l − L^-4 F1_l^sharp D^sharp, not a new normalization. This is an independent finite punctured real numerical check of the correction. The analytic counterexample and derivation live in the same packet. Native nonzero identity and full physical row chain still require proof; no score.
