# D12 / Sectors: exact rectangular Fourier coefficient

Issue #305, Sectors §3 “Averages” preceding Theorem 2(a), exact blob `6796a9758621aeedf3eb7ae0f3dc992f681d19de`. Consumes #1851.

The normalized centered interval exponential integral is exactly sinc(R p), including zero frequency. Shifting the center produces the exact unit-modulus phase. For Q_R at R=2n, centers n, 7n, n, n, the normalized separable Fourier coefficient is the product of those actual interval integrals for n>0; at n=0 its formula is the harmless unit extension. The modulus equals the product amplitude used by #1851, the coefficient is measurable and equal to one at joint zero, and thus its squared spectral error really tends to zero. Momentum sign convention is absorbed into the four real frequencies.

The integration statement is a product of four literal interval integrals; the identification with a physical joint spectral resolution and its squared-norm identity remains upstream. No operator-norm convergence or unconditional existence claim; no grade change.
