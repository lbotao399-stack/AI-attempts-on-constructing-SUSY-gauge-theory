# N48 five-link shared-Wilson conditional vacuum

For the flat-exterior [complete centered support](WARD_N48_FULL_CENTERED_FIXTURE_REDUCTION.md) with three source and two sink active links, the actual same-law conditional vacuum is positive and satisfies
\[
 Z_{\rm raw}\in[0.96111670,0.96111681].
\]
Units are the flat Pfaffian reference divided by the actual five-link pure-gauge mass, not the absolute-Pfaffian ensemble or an unnormalized Wilson product.

The pure-gauge law factors between the two remote clusters but retains both source shared plaquettes and the sink shared plaquette. The independently integrated isolated Pfaffian values with posterior radii are \(0.9764411717664738\pm3.33\,10^{-8}\) (source) and \(0.9843058439074743\pm1.51\,10^{-8}\) (sink). Restore the actual cross vacuum by \(\det(I-X_B G_{BA}X_A G_{AB})^{1/2}\) with its positive branch. The [directed free AP support](WARD_N48_CENTERED_AP_SUPPORT_CERTIFICATE.md) gives \(xyg^2<1.311\,10^{-12}\); the rank-16 loop bound makes the absolute logarithmic correction \(<1.05\,10^{-11}\). The replay uses a looser \(1.2\,10^{-11}\) absolute factor difference. No signed numerator is divided until its own complete mark integration.

Run:
```sh
set -o pipefail
node verify_n48_centered_ap_blocks.js --table | tail -n1 |
  node verify_n48_centered_vacuum_nodes.js |
  OPENBLAS_NUM_THREADS=2 python -B -u verify_n48_centered_vacuum.py
```
The data script bounds the central Chebyshev-II nodes and conditional five-node radial rules with directed 512-bit arithmetic. It includes the tilted side normalizers in the central weights and drops at most \(4.714\,10^{-20}\) (source) and \(10^{-18}\) (sink) of positive normalized gauge mass. Five latitude nodes and ten azimuths integrate degree nine for these programs; common axial symmetry removes the first side azimuth. The central rule is exact for the positive truncated exponential approximants as in the [three-link construction](WARD_N48_COMPLETE_SUPPORT_AP_BLOCK_CERTIFICATE.md); for the two-link sink the center exponential is \(e^{5\beta s}\) and the single side is \(b=\beta\sqrt{26+10s}\). The exact shifted cut degrees 240 (base) and 80 (each shared exponential) plus the degree-nine central polynomial fit both 205-node rules. The Python stage encloses matrix assembly and the Pfaffian square by the residual of each pivoted LU, enforces positive square-root arguments, and restores the bounded omitted mass. The posterior numeric full product is \(0.9611167516016021\pm4.752\,10^{-8}\).

This supplies the complete vacuum denominator for these eight marked spin rows, with exactly the physical shared plaquettes. The signed cubic moments of the rows, the two determinants and the unrestricted exterior integral are separate.
