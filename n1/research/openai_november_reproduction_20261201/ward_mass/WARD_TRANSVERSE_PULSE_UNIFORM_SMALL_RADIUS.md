# A uniform small-pulse window in the flat two-pulse fixture

Use the [complete quartic electric slope](WARD_TRANSVERSE_PULSE_COMPLETE_QUARTIC.md) for two spatially uniform pulses with independent circle axes at \(m=-1/2\), running \(\beta_N\), and flat untwisted spatial seed. Use one common complex pulse amplitude \(s\); the exact normalized angular slope \(F_N(s)\) is even. A uniform analytic bound on \(F_N(s)/s^4\) needs the two original AP arcs, not a generic norm on an extensive Pfaffian.

Mode by mode the Schur factorization into two single-pulse determinants and a connected factor \(\Xi\) is exact. Each pulse determinant is independent of its axis by global color rotation, so both such factors cancel from the true angular normalization. With \(d=t+1,\ E=\log2,\ S_N=\sum_{\rm spatial\ p}e^{-2d\omega(p)}\), the mixed block has norm \(O(|s|^2 e^{-2d\omega(p)})\) (two arcs). For \(|s|\le r=1/64\), the free diagonal gap and the unitary-axis finite-rank update give \(\|\delta D_i\|\le3|s|\), \(\|T_i\|\le4|s|\), where \(T_i\) is the single-pulse dressed insertion. The free arc norm is bounded by \(4e^{-d\omega}\). Thus the mixed block costs at most \(256|s|^2e^{-2d\omega}\); the twelve-component determinant and Majorana half-log give \(|\log\Xi|\le2048|s|^2 S_N\). In turn \(|\Xi-1|\le4096|s|^2 S_N\) and the angular denominator has magnitude at least \(1/2\) on this disk since \(S_N\le N^3\,2^{-2d}<0.001\).

The zero-spatial-momentum valence row has an independent suppression. A single-pulse link perturbation annihilates its own color axis exactly on left and right. Between a marked \(X\) source and \(Y\) sink, any surviving valence correction must leave the source via the opposite pulse, cross back and then reach the sink. It uses three separated AP propagators and at least two dressed insertions, so its magnitude is at most \(C |s|^2 e^{-3Ed}\) before the clovers. The unperturbed row contributes \(X\cdot Y\), which vanishes under angular integration unless multiplied by \(\Xi-1\). Including both clovers and the at-most-three ordered source origins gives the finite common bound
\[
 |F_N(s)/s^4|\le B_N:=2^{21}e^{-Ed}(S_N+e^{-2Ed})/N .
\]
Here the normalization is by the actual angular vacuum, not the free Pfaffian. In particular no dimension-exponential lower bound on a charged vacuum ratio is needed.

If \(A_N<0\) is the exact quartic coefficient from the preceding calculation, even Cauchy expansion ensures \(F_N(s)/s^4\le A_N/2\) for real
\[
 0<|s|\le r\min\{1/2,\sqrt{|A_N|/(4B_N)}\}.
\]
The ratio \(|A_N|/B_N\) has a strictly positive uniform lower bound: the free pole has its sole minimum \(E\) at zero, with positive quadratic coefficient \(1/3\) at \(a=1/2\), so \(S_N\asymp N^{3/2}e^{-2Ed}\); the small-momentum coefficient of the positive mixed sea trace is \(2/a^2\) after removing \(e^{-2d\omega}\) and tends to this strictly positive value in the saddle scaling. The remaining finitely many admitted \(N\) have nonzero quartic coefficient by the modewise positivity and valence formula. Hence a nonzero common real small-amplitude window exists for the flat **restricted** electric slope. This does not transfer the sign to a quantized magnetic background; there the marked valence relation is not established, much less the other Ward sign directions or unrestricted Haar complement.
