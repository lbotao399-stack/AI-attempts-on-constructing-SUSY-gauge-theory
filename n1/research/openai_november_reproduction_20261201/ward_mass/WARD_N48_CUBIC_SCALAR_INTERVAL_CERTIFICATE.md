# Directed certificate for all 1,540 positive N48 scalar moments

Run `node verify_n48_promoted_cubic_scalar_moments.js --table` (output gives directed interval endpoints scaled by \(2^{512}\)). This is the positive table \(S_{pq,a}/S_{00,0}\) in [the promoted cubic reduction](WARD_N48_PROMOTED_CUBIC_SCALAR_MOMENT_TABLE.md) at \(N=48\). No signing or rounding pass was imported from the prior Sobol replay.

All arithmetic in the verifier is positive fixed-point BigInt interval arithmetic. Construct \(\beta=16\log2+4\log3\) by the positive 230-term atanh series at \(1/3,1/2\) plus an explicit geometric tail. With polynomial variables on \([0,1]\), \(\Phi^{(p)}(\beta^2(16+20x))\) is truncated at index 160 and \(e^{8\beta x}\) at degree 400. Each \(\Phi\) factor loses less than \(4.329001\cdot10^{-76}\) relative to retained term 46, and the relative exponential shortfall is less than \(1.745780\cdot10^{-86}\), using monotonicity of the relative remainder and \(e^{8\beta}=48^{32}\) at \(x=1\). Positive polynomial products and the normalized beta moments \(\mathrm B(k+3/2,3/2)/\mathrm B(3/2,3/2)\) allow immediate directed summation. Divide by the directed \(S_{00,0}\) interval only after expanding each upper endpoint by the proven relative shortfall.

The standalone script was independently executed on the deposited source: all 1,540 normalized entries have positive lower endpoint and interval width below \(1.732\cdot10^{-75}\) times that lower endpoint. For example \(S_{00,1}/S_{00,0}\) lies in
\[
 [\,0.99144665662491255340762186637896985628252854003396038470121636095919,\ 
 0.99144665662491255340762186637896985628252854003396038470121636095920\,].
\]
These displayed decimal endpoints are rounded more coarsely than the binary table. The exact directed table removes the scalar moment computation as a practical accuracy bottleneck. The signed AP spin/color polynomial, its coefficient cancellations, and the contraction defining the actual cubic sign still need a separate directed evaluation. This is not a sign certificate for the raw marked block or Ward determinant.
