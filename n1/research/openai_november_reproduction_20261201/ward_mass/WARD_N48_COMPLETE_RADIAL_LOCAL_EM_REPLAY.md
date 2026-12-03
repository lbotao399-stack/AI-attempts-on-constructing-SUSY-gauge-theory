# Completed full-radius local N48 E/M replay on the frozen exterior

The [five-node tilted Wilson radial rule](WARD_N48_COMMON_THREE_LINK_TRUE_RADIAL_REDUCTION.md) is now weight-enclosed as well as node-enclosed. The directed integer interval construction used 90 decimal places for shifted positive tilted moments, Hankel elimination, 65 root-bisection steps, and interval Vandermonde weights. All weights are strictly positive and their internal interval diameters are below \(5.24\times10^{-21}\). Safe outer display intervals for the weights in increasing-radius order are
\[
 \begin{array}{r}
 [.41797729892208,.41797729892210]\\
 [.46555995078927,.46555995078929]\\
 [.11035302824650,.11035302824653]\\
 [.00606596334579,.00606596334581]\\
 [.00004375869632762,.00004375869632765].
 \end{array}
\]
The corresponding radii centers \(.0961212164742208,.193440047998016,.293541016517888,.399217043498139,.517689434843834\) are within \(2\times10^{-13}\) of the true nodes.

The full numerical stable replay used all \(5^3=125\) radial tuples and the independent degree-nine angular rule. After fixing the one magnetic axis by common color symmetry, simultaneous \(C_4\) transverse rotations reduce its \(38^2=1444\) source-direction pairs to 364 orbits. Burnside counts four fixed pairs for each nonidentity rotation (both directions on the vertical axis), giving \((1444+3\cdot4)/4=364\). Each orbit's weight is the sum of its exact quadrature weights. Across the five magnetic-reader radii the same local source solve can be reused. The unequal radii enter within each original clover factor, in particular \(r_+ a_+-r_- a_-\) for the signed electric source and \(r_b\) for the magnetic reader. Do not replace these by the equal-radius formula and do not average a pointwise vacuum-divided ratio.

At the largest radius the existing block enclosure gives \(\|\Delta D\|_\infty<1.795\) and local inverse norm \(<2.69\). The certified active-support cross kernels obey \(\|G_{AB}\|_\infty<3.0\cdot10^{-7}\), \(\|G_{BA}\|_\infty<3.62\cdot10^{-7}\), so \(\|T\|_\infty<2.6\cdot10^{-12}\) uniformly at all radial/angular nodes. Truncating the trace-log after the quadratic term costs less than \(1.5\cdot10^{-34}\) in log determinant; the missing resolvent terms beyond \((T+T^2)R_b\) are bounded by \(1.76\cdot10^{-35}\|R_b\|_\infty\). There is no angular or radial quadrature degree error on the raw polynomials.

The stable floating-point sums in flat-Pf units before common clover factors were
\[
 \begin{array}{rr}
 N_{\rm block}&Z_{\rm block}\\\hline
 2.6961966730072614\cdot10^{-25}&.410571990839796\\
 2.8749137812384527\cdot10^{-25}&.45415105253011434\\
 6.311022155400992\cdot10^{-26}&.1063589320889901\\
 3.083156337358266\cdot10^{-27}&.005740740293685426\\
 1.860040243564608\cdot10^{-29}&.00004029428309472132
 \end{array}
\]
for the five outer source-radius blocks. Summing signed numerator and vacuum separately gives \(N=6.233230237183752\cdot10^{-25}\), \(Z=.9768630100356805\), and \(N/Z=+6.380864228809400\cdot10^{-25}\). Although nodes, weights, degree, and series tails are controlled, the full matrix arithmetic and accumulation are floating-point; **the full-radius sign is not outward-certified**. This remains the frozen-exterior local E/M pair, not the complete gauge-integrated Ward row or a proof-gate change.
