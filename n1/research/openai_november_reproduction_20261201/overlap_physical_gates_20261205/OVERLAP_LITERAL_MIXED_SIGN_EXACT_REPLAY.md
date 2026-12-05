# Exact finite replay for literal overlap mixed-contact packet

These controls verify the mixed resolvent sign and the color transport contact. The Hermitian two-slot check is a sign-function unit test, **not** a claim about a physical SU(2) gauge fixture. The fine-to-coarse transport check is on the actual flat gauge with the nested coordinate-axis tree.

1. Take \(H(s,t)=\begin{pmatrix}s&1\\1&t\end{pmatrix}\) with \(|s|,|t|\le1/4\). Differentiate in the two diagonal entries, with endpoint projections \(P_1=\operatorname{diag}(1,0),P_2=\operatorname{diag}(0,1)\). The directions have disjoint support and \(H_{12}=0\). Since the two eigenvalues have opposite signs,
\[
 \mathrm{sgn}H=\frac{\sigma_1+(s-t)\sigma_3/2}{\sqrt{1+(s-t)^2/4}},
\]
so \(\partial_{st}\mathrm{sgn}H(0,0)=+\sigma_1/4\), not zero. Independently \(R_\omega=(\sigma_1+i\omega I)/(1+\omega^2)\) at zero and
\[
 R_\omega P_1 R_\omega P_2 R_\omega+R_\omega P_2 R_\omega P_1 R_\omega
 =[(1-\omega^2)\sigma_1+2i\omega I]/(1+\omega^2)^3 .
\]
The odd term cancels, while the two even integrals are \(3\pi/8\) and \(\pi/8\), hence division by \(\pi\) again gives \(+\sigma_1/4\). The overlap prefactor adds \((1-m)\mathrm{chir}/2\), not another sign.

2. At depth two, \(b=9\), take a fine site \((8,0,0,0)\) measured from its coarse root. The actual monotone spatial tree uses the eight consecutive links, each once. Choose any two distinct nonadjacent edges on that ray and vary both with \(X_{12}=-1,X_{21}=1\) (other color entries zero). In the all-identity background the marked coefficient of \(st\) in the transport product is \(X^2=\operatorname{diag}(-1,-1,0)\), since the derivatives each occur once and on separate factors. The fine-row weight \(1/b^2=1/81\) and axial fine–coarse scalar coefficient \(1/\sqrt b=1/3\) give the exact \(X^2/243\) up to charge factor and path transpose/endpoint sign. At any even depth \(j\), the same proof gives exact rational coefficient \(b^{-5/2}\) at link separation proportional to \(b\). It certifies the **literal contact**, not a lack of axial cancellation in the complete source observable.

3. For the massive inverse sign, the product rule \((DG)_{12}=0\) and \((DG)_i=0\) give \(G_{12}=GD_1GD_2G+GD_2GD_1G-GD_{12}G\). The elementary positive-exponent 2-Grassmann check \(A_{12}=a\) gives raw ordered insertion \(1\), denominator \(a\), and \(-(A^{-1})_{12}=1/a\), verifying the sign for the ordered covariance derivative.
