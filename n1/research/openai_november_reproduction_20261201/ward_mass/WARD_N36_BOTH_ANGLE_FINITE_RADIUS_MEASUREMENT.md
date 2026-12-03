# Finite-radius independent two-angle clover measurement at N36

Use the [both-angle flat-exterior reduction](WARD_N36_BOTH_LINK_ANGLE_CUBATURE.md) but keep both radial values fixed at \(u=399/401,\ r=40/401\), matching the previous fixed-field \(12\)-clover pair, leaving the two axes Haar-independent. Here the conditional Wilson factor is constant across directions. Evaluate the actual selected AP Wilson update on the 48 endpoint components, using \(n_1=e_3,n_2=(\sqrt{1-z^2},0,z)\) and \(z\) uniform in \([-1,1]\). The perturbation norm is at most \(80/401\): even after taking both radii they act on disjoint endpoint pairs. This is below the heavy free singular gap, so every target vacuum has positive orientation. The relative Pfaffian may be evaluated by its positive determinant square root. The original ordered spin-projected clover pair uses four small inverse columns with both incident hop projectors.

For numerical stability pair \(z,-z\), remove the odd free-reference source part algebraically and retain the contribution of its signed Pfaffian variation (using an exponential-minus-one of the log ratio near one). The exact integrand in \(z\) is polynomial of degree at most 26, so 14 Gauss–Legendre nodes suffice analytically. Three floating-point orders 14, 18 and 22 gave relative-to-flat divided-by-no-vacuum angular signed means respectively
\[
 \begin{array}{c|ccc}
 &14&18&22\\\hline
 +&(8.28426)&(8.27290)&(8.27413) \quad\text{in }10^{-23}\\
 -&(-3.45123)&(-3.44821)&(-3.44853)\quad\text{in }10^{-22}.
 \end{array}
\]
The angular mean vacuum relative to flat is \(0.99512413993329\). Dividing by that **common true angular vacuum** gives about \(+8.315\,10^{-23}\) and \(-3.465\,10^{-22}\) from the 22-node replay. The quadrature polynomial exactness is independent of the observed roughly \(0.1\%\) floating discrepancy; the values and their signs are not outward certified. This is the full independent angular average at these fixed radii, not a Taylor slope or a radial, spatial-summed Ward or gauge-ensemble result.
