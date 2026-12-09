# A uniform gap for the native guard Schur matrix is impossible

Keep the actual AP overlap and both-cut guard projection \(Q\) of width \(R=C\log N\). Let \(H\) be the Hermitian dilation of the massless overlap on the chosen admissible history, \(t=m/\sqrt{1-m^2}>0\), and \(S(t)\) the physical guard Schur complement, with
\[
 S(t)^{-1}=Q(H+it)^{-1}Q\big|_{\operatorname{Ran}Q}.
\]
For a normalized dilation eigenvector \(H\psi=\lambda\psi\), positivity of the other spectral terms gives
\[
 -\Im S(t)^{-1}
 = t Q(H^2+t^2)^{-1}Q
 \succeq \frac{t}{\lambda^2+t^2}|Q\psi\rangle\langle Q\psi| .
\]
Consequently \(\sigma_{\min}(S(t))\le(\lambda^2+t^2)/(t\|Q\psi\|^2)\).

At the actual free field, take spatial momentum zero and the lowest genuine AP temporal momentum \(\pi/N\). Here \(|\lambda|=O(N^{-1})\), and constant-modulus plane waves give \(\|Q\psi\|^2\asymp R/N\). Thus at \(t\asymp N^{-1}\) the smallest guard singular value is at most \(C/R\), despite strict admissibility. It is not legitimate to assume a cutoff-independent gap in estimating the original seam compensator.

For smaller \(t\), the admissible flat toron with spatial links identity and temporal links \(U_4=\exp(i\pi\sigma_3/(2N))\) shifts one momentum in each charged adjoint color to the zero of the physical overlap symbol. This does not change the AP spin structure: the phases \(\pm\pi/N\) come from the actual gauge links. Choosing a charged zero mode gives the sharper bound \(\sigma_{\min}(S(t))\le C tN/R\). The frozen-host Schur comparison at \(t\asymp N^{-1}\) inherits the obstruction, since the resolvent difference has norm at most \(t^{-2}\|H^\sharp-H\|\), negligible for sufficiently large logarithmic guard constant.

These are fixed-history obstructions. They do not imply a surface density of small singular values, a bound on the weighted Haar probability, or a sign for the compensator contrast.
