# Full signed angular projection on the genuinely noncommuting N36 exterior

Use the same heavy \(m=-1/2,\ \beta=4\log36\) one-link fixture as WARD_NATIVE_NONCOMMUTING_MIRROR_VARIANCE: variable spatial link at clock 0, frozen U11 on color axis 1 and noncommuting U5 on axis 2, with both frozen quaternions of real part \(399/401\) and all other links identity. The true fundamental Wilson staple is \(H=6\beta\) and the original Wilson-only angular law at fixed \(q_0\) is exactly uniform on \(S^2\). The orientation of the fixed noncommuting links **is not** rotated or averaged. Only the variable link is integrated; its raw \(36\times36\) oriented spin/cofactor tape, both AP arcs and original clover factors are retained.

## Exact 50-node sphere rule

At a fixed real component \(q_0=x\), write \({\boldsymbol q}=\sqrt{1-x^2}\,{\boldsymbol n}\). Normalize sphere area to one. The following signed-permutation orbits and per-node weights integrate all restriction polynomials of degree \(\le10\):
\[
\begin{array}{c|r|l}
 {\rm representative}&\#&w\\ \hline
 (1,0,0)&6&4/315\\
 (0,1,1)/\sqrt2&12&64/2835\\
 (1,1,1)/\sqrt3&8&27/1280\\
 (3,1,1)/\sqrt{11}&24&(1-6(4/315)-12(64/2835)-8(27/1280))/24
\end{array}
\]
Odd exponents vanish by exact sign symmetry. For even exponents, the verification only involves powers of rational squared coordinates: the exact rational identities match every \(\prod_j(2a_j-1)!!/(2\sum_j a_j+1)!!\) for \(\sum a_j\le5\). The independent interval replay also encloses all 286 angular monomials of degree at most 10. The covariant raw vacuum degree is at most 8 and the separated complete cofactor rows at most 10. None of these bounds applies to an absolute-value row without further work.

The resulting angular-averaged raw rows are polynomials in \(u=x^2\) of degree at most 5: odd angle monomials integrate to zero, and center parity makes the remaining dependence even in \(x\). On the six source rows, the original varying pulse clover \(q_0{\boldsymbol q}\) vanishes at both \(u=0\) and \(u=1\). Thus each projected source row equals \(u(1-u)\) times a polynomial of degree at most three. This permits four radii \(u=1/4,1/2,3/4,7/8\) for all six source rows; one additional \(u=1\) evaluation completes the quartic vacuum. In total the replay uses 201 actual native cofactor nodes. It integrates the reconstructed radial polynomials and their squares with the original \(S^3\) Wilson tilt and outward AP arithmetic.

## Measured conditional signs and variance

Use the true Wilson-only one-link law, with all raw rows expressed in positive flat vacuum units. The independent-history contractions of the original integrated \((t,w,k)\) rows satisfy
\[
 P\in(-8.692545,-8.692544)10^{-52},\qquad
 \widehat\delta\in(9.041677,9.041678)10^{-52}.
\]
The conditional vacuum mean is in \((0.98678085438,0.98678085440)\). These are signs of independently integrated native rows, not of diagonal-bilinear samples.

The angular-projected \(t_1\) RMS is in \((4.752898,4.752900)10^{-26}\). Compare the previous directed lower bound \(2.16\cdot10^{-25}\) on the **standard deviation** after one reflection on exactly this exterior. Since standard deviation is bounded above by RMS, full angular projection reduces standard deviation by more than 4.5× relative to that single reflection even using only these one-sided certificates. The scale is again comparable to the axial exterior result, although no axial symmetry of the fermion field was assumed. Integrating its squared law does not require angular degree 20: the squared quantity is the *square of the signed angle average*, after projecting each row.

This is genuine signed angular projection under Wilson weights, not the naive averaging of local ratios \(F/A\) under a global absolute reference. For the latter use the exact rotated-design weighted lift or the exact angular ratio mean \(F\)/mean \(A\); the latter denominator is not polynomial. The raw angular mean is invariant under rotating the 50-node rule, so the same design can be used in the weighted lift. Exterior still arbitrary in the method, not in this measurement. No claim of small residual after exterior integration, mixing, or a scoring gate follows.
