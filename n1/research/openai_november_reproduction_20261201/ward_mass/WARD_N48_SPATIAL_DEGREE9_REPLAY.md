# N48 stable local E/M replay with an exact spatial degree-nine rule

For the [stable spatial-link block formula](WARD_N48_STABLE_FINITE_RADIUS_EM_REPLAY.md), use the conservative [rank-eight bound](WARD_N48_EXACT_ANGULAR_DEGREE_AND_PF_TAIL.md), not a spin bound for a temporal link. The degree-nine cubic sphere rule integrates the raw numerator and signed vacuum exactly, with 38 points per independent orientation (one magnetic axis held fixed by rotation):

* six axes with per-point weight \(1/105\);
* eight signed body diagonals with per-point weight \(9/280\);
* 24 signed permutations of \((\sqrt{\alpha},\sqrt{\gamma},0)\), with \(\alpha,\gamma=(1\mp1/\sqrt3)/2\), per-point weight \(1/35\).

All weights are positive and sum to one. Monomials odd in any component vanish. For \(x^{2i}y^{2j}z^{2k}\) use the sphere moment \((2i-1)!!(2j-1)!!(2k-1)!!/(2i+2j+2k+1)!!\). Because \(\alpha+\gamma=1,\ \alpha\gamma=1/6\), the symmetric orbit power sums are rational by the two-term recurrence. Agent's rational replay covered all 220 monomials through degree nine (185 parity zero, 35 even). The formal cross-covariance marking preserves the same rank exterior bound for each bridge coefficient; in particular the stabilized subtracted term also integrates to zero under this exact rule.

The 1,444 orientation tuples for each radius and actual AP Fourier blocks gave:
\[
 \begin{array}{c|ccc}
 r&N_{\rm ang}&Z_{\rm ang}&N_{\rm ang}/Z_{\rm ang}\\
 0.20 &1.0019910873395082\,10^{-24}&0.9709066988036406&1.0320158348625775\,10^{-24}\\
 0.24 &2.021116577085068\,10^{-24}&0.9583329605313234&2.1089920312920377\,10^{-24}
 \end{array}
\]
The degree-nine replay reproduces the earlier approximate angular scheme rather than presuming it exact. Momentum coefficients and selected inverse arithmetic here are still floating, not outward. This is a finite-radius local pair with frozen exterior, not the full native Ward sign.
