# Weighted curvature section and original C16 measurement protocol

B08: the proof in `WEIGHTED_CURVATURE.md` replaces uniform 30ε by a
pointwise potential with total mass exactly 5×sum of the unsigned positive
plaquette defects. It combines an anchor at negative mass with the scalar
diamagnetic kinetic-energy form. On the explicit two-link sparse
noncommuting homotopy, loss is ≤9/(10 N²), gaining over a defect supremum
which remains nonzero as N increases. This is a sufficient deterministic
section along the fixed-negative-mass homotopy, not a claim about
typical Wilson samples/weights, the signed Ward denominator or B08
acceptance. Replay independently passed at N=2 under
`OPENBLAS_NUM_THREADS=1 python -W error -B weighted_sparse_qa.py`
with SymPy. Nine exact spin-color form tests and all 384 oriented
plaquettes, not a continuum simulation.

C16: `c16_native_projector/check_probe_manifest.py` independently
reconstructs the 20 ordinary rows plus the odd row from original
`99659dfc` sparse integer probe paths. Bind each row's path, base,
opposite sign and matrix-row hash; reversing F01 flips five mixed
coefficients but cannot be detected from a diagonal-only test.
`check_connected_acquisition.py` verifies the signed second-order
gradient formula against a separate exact two-history product formula
on the 20 actual paths using synthetic signed histories. At one common
terminal/base V0, record original chosen signed weights and two trace
values on each of the 324 unique links, with the same tags for all paths.
From those derive S1_i, S2_i from score (23) of #156. Then
d0=E_abs σ, d1_i=E_abs σS1_i, d2_i=E_abs σ(S2_i+S1_i²);
the ordinary second-order coefficient of −log(D_i/d0) is
−(d0 d2_i−d1_i²)/(2d0²). Reweight explicitly if the proposal is not the
absolute base law; a separately normalized or unsigned Pf-only history
is not interchangeable. Near-zero d0 prevents acceptance. This does not
emit actual coarse-law coefficients or a finite-sample unbiased ratio.
Replay in scratch under the projector directory:
`python -W error -B check_probe_manifest.py`, then
`python -W error -B check_connected_acquisition.py`. Both passed.
