# Directed AP blocks for the full N48 centered stencil

This certifies the free inverse needed for the [two-cluster centered fixture](WARD_N48_FULL_CENTERED_FIXTURE_REDUCTION.md), with fixed flat exterior, \(N=48\) and \(m=-1/2\). Run `node verify_n48_centered_ap_blocks.js` (no packages); `--table` also exports the exact interval endpoints in units of \(2^{-96}\).

The table uses eight separations \(0,1,2,14,15,16,17,18\) and six displacement classes \(0,(1,0,0),(2,0,0),(1,1,0),(2,1,0),(1,1,1)\). It verifies all 240 scalar/gamma coefficients to interval widths \(<10^{-22}\). At displacement two the scalar/time factor uses \(2\cos^2p-1\), and the \(\gamma_j\) factor there is \(2\cos p\sin^2p\). Direction permutation and spatial reflection restore signs, and reversing the time separation flips the temporal gamma coefficient. Both AP images remain in the exact scalar denominators. The previously checked \(A(0,e_1)-C_1(0,e_1)\) is reproduced.

For expanded source update sites \(A\) (six at times 0,1,2), sink update sites \(B\) (four at 17,18) and pin set \(X\) at source time 1, the actual block Schur norm bounds are \(\|G_{AB}\|,\|G_{BA}\|<3.52\,10^{-7}\), \(l_A=\|G_{XA}\|<.460\), and \(c_B=\|G_{XB}\|<3.01\,10^{-7}\). For each sink pin set \(Y_h\) (two electric sites at 16; ten sites at 17 and 18) the guards are
\[
\begin{array}{c|ccc}
 h & l_B=\|G_{BY_h}\| & c_A=\|G_{AY_h}\| & s=\|G_{XY_h}\|\\\hline
16&.107&7.11\,10^{-7}&6.02\,10^{-7}\\
17&.441&7.11\,10^{-7}&6.02\,10^{-7}\\
18&.441&3.63\,10^{-7}&2.79\,10^{-7}.
\end{array}
\]
These bounds follow from the individual spin block \(|a|+\sqrt{\sum b_i^2}\) and the minimum of the block Frobenius bound and the geometric mean of maximal block row and column sums; color is diagonal.

With isolated dress bounds \(x=3.83,\ y=2.761\) from the promoted-source and two-link sink reductions, \(\tau=xyg^2<1.311\,10^{-12}\). Use the [odd crossing majorant](WARD_N48_COMPLETE_SUPPORT_AP_BLOCK_CERTIFICATE.md) with \(U=c_B+gxl_A,\ V=c_A+l_Byg,\ M=s+c_Axl_A+l_ByU,\ H=VxgyU\). The sink has at most 16 reduced modes in the mixed loop, so vacuum feedback is bounded by \((1-z^2\tau)^{-8}\) for formal bridge variable \(z\) in modulus. The uncontracted block after the cubics has norm bounded by the product of isolated vacuum factors times
\[
 M[(1-\tau)^{-8}-1-8\tau]+H[(1-\tau)^{-9}-1]
 \ \le\ 36.01 M\tau^2+9.01H\tau .
\]
The integer verifier certifies the bracket \(<2.5\,10^{-28}\) at all three sink clocks. This is a uniform five-and-higher bridge bound per unit isolated Pfaffian product, before contraction into physical pin coefficients or any signed vacuum division. It does not evaluate the signed cubic tensor or the conditional determinant.
