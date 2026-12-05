# Isolated three-cross heavy Ward coefficient at four cutoffs

The original translated two-mark support sits at clocks 0 and T−1, T=N/3,
at m=−1/2 and beta=4 log N. The spatial Fourier sum is complete at each
cutoff; the time kernel includes both antiperiodic images. The two marks'
own isolated Wilson/Haar measure is used, with two positive radial nodes
per mark and the exact three-node relative angular contraction. Both
electric and magnetic source types, row stubs and original AP signs are
retained. There are 12 angular/radial cases per cutoff. This is the
three-cross coefficient on the isolated chart; no spectator vacuum
prefactor or unrestricted exterior average is included.

| N | P from cubic rows | delta-hat from cubic rows | P/delta-hat |
|---:|---:|---:|---:|
| 36 | -9.277560334e-51 | +9.651626596e-51 | -0.96124319 |
| 48 | -1.703148108e-60 | +1.449114900e-60 | -1.17530232 |
| 72 | -1.569736055e-78 | +1.127108117e-78 | -1.39271116 |
| 96 | -1.650546067e-95 | +1.118298370e-95 | -1.47594427 |

Table decimals are for display; the JSON has outward integer bins in
units of 10^-120. In particular each bin independently excludes zero.
The N36 replay also overlaps the three earlier determinant/vacuum bins
in fea8e5986d0166cfc4ad8ecb0a58cdaf37714811. No all-cutoff sign is inferred.

**Spin check.** At N36 only, replace every long line by its exact p=0 AP
component (both temporal images), retaining all local kernels, source
vertices and quadrature. The first two cubic rows stay nonzero while the
next two align with their negatives and both middle-clock rows cancel
to the displayed outward resolution. P and delta-hat then lie in
[-2,2] and [-4,4] units of 10^-120. This is a controlled projection,
not a proof of asymptotic vanishing: a uniform theorem needs the first
transverse/spatial-momentum correction and a bound smaller than the
surviving wedge. An ambient sign will also require actual exterior
weights and retained same-trajectory source contacts.

Replay: `node native_heavy_three_cross_multicutoff.mjs -1 2 N` for
N = 36,48,72,96; add `--p0-ap` at N = 36.
