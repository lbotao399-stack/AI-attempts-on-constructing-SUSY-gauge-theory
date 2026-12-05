# Complete four-link Haar replay at the native heavy clock

This executes the variable-radius continuation of WARD_NATIVE_COUPLED_PAIR_ANGULAR_HAAR, keeping the actual current dictionary and every AP source. At \(N=36\), \(m=-1/2\), and \(\beta=4\log36\), integrate the original source-bearing clock-0 and clock-11 quaternions and the two mutually coupled true spectator quaternions at clocks \(5,6\), all on the original bond. All other links are fixed to the identity. In particular the source-link integrals now include **all** Haar radii and directions, not two or three chosen orientations. The spectators have the actual coupled Wilson factor with a shared plaquette and ordinary exterior staples. For the two marks, each isolated Wilson star has six identity staples. Factorization is only of these explicit pure-Wilson weight factors, not of any Pfaffian source or two paired signed moments.

The three exact relative-angle nodes and two exact Gaussian radial nodes per mark follow from the group-minor degree proof and true \(\cosh(6\beta\sqrt{x})\,\mathrm{Beta}(1/2,3/2)\) radial law. Every one of the 12 angle/radius cases uses the original, oriented, finite-dimensional AP 24-dimensional spin-projected bordered cofactor. Their seven raw means include the full source-dependent Pfaffian contributions. They are reconstructed over both spectator links by the exact \(35^2\) interpolation and actual joint Wilson moments. There were 14,736 cofactor solves including 252 off-grid output comparisons. A separate exact integer postprocessor checks all case weights and encloses all seven weighted products, sums the undivided rows at 120 scaled decimal places and only then applies the original quadratic forms. The seven raw intervals also overlap for all three between-mark radius-swap controls.

The true directed bins after combining all four link integrations are
\[
\begin{aligned}
0.966661 &< I_{\rm vac}<0.966662,\\
-9.26884\times10^{-51} &< P<-9.26883\times10^{-51},\\
 9.63893\times10^{-51} &< \widehat\delta<9.63894\times10^{-51}.
\end{aligned}
\]
These are raw Wilson-normalized cofactor row products, with the same free-unit convention as earlier packets. Their signs are unchanged on dividing by the square of the true positive conditional absolute normalizer. The original aligned magnitude of order \(10^{-28}\) is not representative of this conditional integral. This is not an unrestricted ensemble sign, a continuum limit, or score credit; the exterior beyond these four links is still frozen.

## Replay

`check_ward_native_four_link_haar_case.mjs i j t` accepts consecutive triples with \(i,j\in\{0,1\}\), \(t\in\{-1,0,1\}\). It emits one exact record per requested case; `check_ward_native_four_link_haar_combine.mjs WARD_NATIVE_FOUR_LINK_HAAR_DATA.jsonl` checks all 12 stored case records and the final bins in 134 exact aggregation checks. The raw output intervals, weights and scaled products are kept in the JSONL; printed decimals are not used for the final certificate.
