# Outward interval replay at the actual N36 mesh

Use exactly the link, pin order, spin matrices and AP Fourier inverse of the [N36 fixed-field pin fixture](WARD_N36_AP_SELECTED_PIN_MEASUREMENT.md). A separate directed fixed-point replay used integer scale \(10^{40}\). Trigonometric grid arguments were reduced to \([0,\pi/2]\) with an enclosure of \(\pi\) and 30 Taylor terms and an outward remainder unit; temporal sign folds and the grouped spatial Fourier mesh retain the actual AP signs. Value and bare-mass derivative were propagated through the 48/50-dimensional selected skew matrices via interval dual elimination. Every selected pivot interval excluded zero. No enlargement to the dense original matrix was needed.

The resulting integer endpoints, each divided by \(10^{40}\), are:

| Quantity | Lower | Upper |
|---|---:|---:|
| \(\mathrm{Pf}/\mathrm{Pf}_{\rm flat}\) | 9515099667159023352155076631563701031955 | 9515099667159023352155076631563701570261 |
| mass derivative of relative vacuum | 586464343817367664891896976877734393292 | 586464343817367664891896976877734641566 |
| ordered cofactor/\(\mathrm{Pf}_{\rm flat}\) | 4589010878771257289490238758926735 | 4589010878771257289490238758926843 |
| mass derivative of relative cofactor | 60851570196835820884543252336955642 | 60851570196835820884543252336957660 |
| divided pin | 4822872107803600120219764270761546 | 4822872107803600120219764270761661 |
| mass derivative of divided pin | 63655377308641846949636266157218633 | 63655377308641846949636266157220766 |

These intervals certify strict positivity of the signed ordered-pin read and its mass derivative on the stated fixed configuration at this mass. They upgrade the earlier floating-point fixture; the analytic dual derivative, not subtraction between nearby masses, is used here. A fixed coordinate pin is not an original full gauge-invariant Ward source, and this is not sampling or integration of a signed field distribution.
