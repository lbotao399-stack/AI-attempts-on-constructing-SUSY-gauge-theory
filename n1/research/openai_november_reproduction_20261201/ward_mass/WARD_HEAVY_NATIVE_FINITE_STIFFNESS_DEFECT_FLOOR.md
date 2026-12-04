# The sharp angular defect is not small in the actual N36 native low kinetic channels
Keep the actual normalized SU(2) Haar link, original positive temporal kernel \(k_\beta(u)=e^{-\beta(1-\frac12\operatorname{tr}u)}\), and one original spatial link across an AP temporal cut. The sharp heavy defect used in WARD_HEAVY_NATIVE_LOCAL_BAD_PLAQUETTE_CUT.md is \(\|\operatorname{Ad}u-I\|>1/240\). It keeps the class angles \((\rho,\pi-\rho)\), \(\rho=\arcsin(1/480)\). Write \(K_{\rm bad}\) for its signed convolution and \(K_{\rm cap}=K_\beta-K_{\rm bad}\) for the complement (endpoint convention is null in Haar). Do not confuse a pointwise nonnegative kernel with a positive operator.
 
For any \(\beta>0\) the exact Hilbert operator norm bound is
\[
 \|K_{\rm cap}\|\le a_\rho(\beta):=
 \frac{2}{\pi}\int_0^\rho\sin^2\phi
 \left(e^{-\beta(1-\cos\phi)}+e^{-\beta(1+\cos\phi)}\right)d\phi
 \le \frac{2\rho^3}{3\pi}\big(1+e^{-\beta}\big).
\]
The first inequality is Young with normalized Haar, and in fact equality because the constant representation attains the total mass. The last follows from \(\rho<\pi/2\), \(\sin\phi\le\phi\). All three class convolutions commute with the Peter–Weyl cutoff \(P_J\) (irrep dimension at most \(J\)) and both endpoint gauge actions. Put \(\lambda_{\min,J}=\min_{1\le d\le J}\lambda_d(\beta)\) with \(\lambda_d=2e^{-\beta}I_d(\beta)/\beta\). Then
\[
 -\varepsilon_J K_\beta P_J\preceq K_{\rm cap}P_J\preceq\varepsilon_J K_\beta P_J,\quad
 (1-\varepsilon_J)K_\beta P_J\preceq K_{\rm bad}P_J\preceq(1+\varepsilon_J)K_\beta P_J,\quad
 \varepsilon_J=a_\rho(\beta)/\lambda_{\min,J}.
\]
When \(\varepsilon_J<1\), every retained irrep of the bad convolution is positive, although its uncompressed operator is not. This is the complementary finite-stiffness regime to the existing large-\(\beta\) estimate using \(e^{-\beta e_*}\). It implies also \(|K_{\rm bad}|\succeq(1-\varepsilon_J)K_\beta P_J\) on the entire link Hilbert space, since the high irreps of the modulus are positive. These are exact continuum-group statements, with no angular discretization.

At actual \(N=36,\beta=4\log36\), one has the certified upper bounds below.
 
| Maximum dimension \(J\) | Upper bound on \(\varepsilon_J\) |
| --- | --- |
| 1 | \(1.6\,10^{-7}\) |
| 4 | \(2.7\,10^{-7}\) |
| 8 | \(1.5\,10^{-6}\) |
| 12 | \(2.1\,10^{-5}\) |
| 16 | \(7.0\,10^{-4}\) |
| 20 | \(0.051\) |
 
The rational verification uses \(\rho<1/479\) from \(\sin(1/479)>1/480\) by the first two alternating terms, \(\pi>3\), and exactly \(e^{-\beta}=36^{-4}\). From the positive atanh series with \(t=5/7\), \(14.3<\beta=16\sum_{k\ge0}t^{2k+1}/(2k+1)<15\). Lower bound each needed eigenvalue separately by
\[
 \frac{2}{15\cdot 36^4}\sum_{k=0}^{23}\frac{(143/20)^{2k+d}}{k!(d+k)!}.
\]
No floating point or monotonicity in representation dimension is needed; the companion script verifies all 61 band comparisons.

## A same-source screening consequence for the actual reflected Gram

For the actual endpoint map \(Y\) with all electric/magnetic marks, AP history and sea weights intact, let \(A=Y^\dagger K_\beta Y/Z\), \(A_{\mathrm{hi}}=Y^\dagger K_\beta(1-P_J)Y/Z\) with the original positive physical \(Z\) of the unmodified AP vacuum. Define \(B_{\rm abs}=Y^\dagger|K_{\rm bad}|Y/Z\). Then
\[
 B_{\rm abs}\succeq (1-\varepsilon_J)(A-A_{\rm hi}).
\]
In particular, if a directional check certifies \(A_{\rm hi}\le \eta A\), absolute sharp-cut loss is at least \((1-\varepsilon_J)(1-\eta)A\); e.g. a measured bound \(\eta\le0.1\) at \(J=8\) implies at least \(0.89999865 A\). This explains why a low-spin physical source and a small modulus bound for that same single sharp omission cannot both hold at this cutoff. It does not require the size of the Green-glue readings and can screen out this route at N36 before measurement. It is not a statement about the actual \(\eta\), a signed determinant, or the positive *spatial* midpoint omission effect (which is a different operator).

For two different endpoints use the corresponding low mode signed bound directly: the discarded low error incurred by replacing \(K_{\rm bad}P_J\) by \(K_\beta P_J\) has operator norm after normalization on the left and right source spans at most \(\varepsilon_J\). Equivalently, for individual \(R,Y\) Cauchy–Schwarz bounds its magnitude by \(\varepsilon_J\) times the product of their original low \(K_\beta\)-norms. The remaining high part is signed and still needs the Green-glue diagnostic. Thus the tight comparison can also simplify a signed native replay without dropping high channels. No gate or assessment change.
