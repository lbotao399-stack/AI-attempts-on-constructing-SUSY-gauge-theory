# Two source tests for the softened-collar ratio

Use the [single positive kinetic collar](ODD_NATIVE_SOFTENED_KINETIC_COLLAR_TAIL.md) with full exterior AP and spatial factors \(Y\) fixed. Write \(F(v)=\operatorname{Re}\langle Y,L_vY\rangle_{\rm HS}\) for the actual one-link translation autocorrelation and \(D_\alpha=\int k_\alpha F\) for normalized central Wilson law. Since
\[
k_\gamma/k_\beta\le e^{\gamma-\beta} Z_1(\beta)/Z_1(\gamma)
=O((\gamma/\beta)^{3/2})
\]
for \(\gamma\ge\beta\ge4\), the response is at most this prefactor times \(1+\int k_\beta F_-/D_\beta\). This uses only the original-weight negative part of the marked autocorrelation. Positive definiteness of \(F\) does not imply its pointwise nonnegativity; fixed spin already gives a counterexample through oscillating characters.

Independently, for \(n\ge1\) the positive Bessel integral and derivative show \(I_{n+1}(\beta)/I_n(\beta)\in(0,1)\): the ratio is the expectation of the angular scalar \(t\) under \(e^{\beta t}(1-t^2)^{n-1/2}dt\). The recurrence then gives \(I_n/I_{n-1}\ge(1+2n/\beta)^{-1}\). Multiply for \(n=2,\ldots,2j+1\); using \(\log(1+x)\le x\) yields \(r_j(\beta)\ge e^{-6j(j+1)/\beta}\). Thus Jensen in the true incoming spin distribution of \(Y\) and \(D_\gamma\le\|Y\|_{\rm HS}^2\) give \(D_\gamma/D_\beta\le e^{6M/\beta}\) with \(M=\langle Y,C_2Y\rangle/\|Y\|_{\rm HS}^2\). A native pre-collar Casimir bound \(M=O(\beta)\) would control the response uniformly; \(M=O(\beta\log N)\) gives a polynomial bound. No such gradient estimate or original negative autocorrelation estimate has been proved; the actual nonzero separated odd norm remains open.
