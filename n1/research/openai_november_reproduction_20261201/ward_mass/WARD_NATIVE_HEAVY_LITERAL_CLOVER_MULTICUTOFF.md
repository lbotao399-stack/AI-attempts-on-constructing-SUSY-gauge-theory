# Literal isolated fundamental-clover three-cross at fixed cutoffs

Use actual \(m=-1/2,\ \beta=4\log N\), physical AP clock \(T=N/3\) and isolated aligned marks at 0 and T−1. The original radially dressed q0*u proxy was corrected: on a leaf containing one mark in the aligned geometry, the native fundamental clover uses its oriented imaginary vector ±u. Pure central leaves vanish. At each source mark we pair (q0,u) with (−q0,−u). The center-even adjoint kernels and odd literal source replace the row moment measure cosh(h q0) by sinh(h q0)/q0 in the positive-branch implementation, \(h=6\beta\). The factor is smooth at q0=0 (limit h). Normalized Gaussian nodes of this positive row law are built with exact positive series moments, and the two mark weights include the square of its unnormalized mass relative to the original Wilson partition. The vacuum uses the unmodified even Wilson measure. Both AP images and exact full spatial mode sums are kept.

| N | P built from literal cubic rows | delta-hat | P/delta-hat |
|---:|---:|---:|---:|
| 36 | -1.04104954109e-50 | +1.08302410083e-50 | -0.961243190 |
| 48 | -1.89497957111e-60 | +1.61233372466e-60 | -1.175302322 |
| 72 | -1.72909617326e-78 | +1.24153250214e-78 | -1.392711162 |
| 96 | -1.80714522861e-95 | +1.22439936897e-95 | -1.475944267 |

The JSON holds the full outward BigInt interval endpoints, not rounded values above. Every sign excludes zero. Original q0-proxy controls and vacuum bins independently overlap those previously reported in c4fb475108cf052898436da3dae6fb88a418eb8a. This is an isolated three-cross coefficient at four actual cutoffs; it neither bounds all graphs nor integrates general adjoint exteriors. The all-cutoff aligned theorem and actual center-lift comparison are separate restricted results. Replay `node native_heavy_three_cross_literal.mjs -1 2 N` for each N.
