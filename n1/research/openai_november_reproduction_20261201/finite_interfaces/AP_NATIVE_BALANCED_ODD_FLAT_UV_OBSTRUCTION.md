# Fixed-flat AP balanced-odd slice read and the UV obstruction to a short source

This is the original native Wilson–Majorana mark on the fixed gauge history with all links equal to the identity, including the temporal seam. Preserve the AP trace and the original mass; freeze the gauge history only. The ratio \(\mathcal Q/p\) below is an exact fixed-field ratio, not a Gauss-projected ensemble average. In particular this is a baseline for the six-column compiler, not a substitute for an interacting above-strip measurement.

## Exact momentum formula using no dense source solve

Write \(n=N^3\), spatial \(k_i=2\pi j_i/N\), \(M_k=m+\sum_i(1-\cos k_i)\) and \(b_k=1+M_k\). In the transfer-positive window, \(b_k>0\). In the free AP history let
\[
 E_k=\operatorname{arcosh}\!\left(1+\frac{M_k^2+\sum_i\sin^2 k_i}{2b_k}\right),
 \qquad \ell_N(E)=\frac{e^{-E}+e^{-(N-1)E}}{1+e^{-NE}} .
\]
Indeed the time-momentum Wilson block is \(b_k-\cos k_0+i\gamma_0\sin k_0+i\sum_i\gamma_i\sin k_i\); its inverse denominator is \(b_k^2+1+\sum_i\sin^2 k_i-2b_k\cos k_0\). Fourier transfer has a single positive excitation energy \(E_k\) for both spin polarizations (equivalently, the real positive decay root of this denominator is \(e^{-E_k}\)). For each combined real momentum sector \(\{k,-k\}\), the one-particle Gaussian diagonalization is a canonical Bogoliubov rotation within that sector; it preserves the total squared linear-mode coefficient, irrespective of its distribution between particle and hole.

On this history the coherent trace is the ordinary AP (not supertrace) fermion trace of the positive matter density \(S=F_\kappa\), up to a scalar common to vacuum and mark. The potential-centered multiplication is \(F=S^{1/2}\) up to that scalar, so \(D=S^{-1/2}US^{1/2}\). Cyclicity gives
\[
 \mathcal Q/p=\frac{\operatorname{Tr}(S^{N-1}USU)}{\operatorname{Tr}S^N}.
\]
For one normalized Hermitian real Clifford row \(p=c+c^\dagger\), a diagonal free mode of gap \(E\) contributes \(\ell_N(E)\) times its squared row coefficient: the two thermal arcs give the two numerator terms and the occupation partition gives \(1+e^{-NE}\). A local unit row has squared Fourier coefficient \(1/n\) in each momentum before diagonalization; since \(E_k=E_{-k}\), combined sector preservation is enough. Free colors factor; in the ordered \(U=i p_1p_2p_3\) two-word trace, moving same colors together has permutation sign \((-1)^3\), canceled by \(i^2\). Therefore
\[
 q_{\rm flat}:=\mathcal Q/p
 =\left[\frac1{N^3}\sum_k\ell_N(E_k)\right]^3 .
\]
Finite AP avoids a divided zero at \(m=0\), since the temporal mesh has no zero momentum; the free vacuum has the original orientation continued from positive mass. The formula uses the ratio and does not set the undivided physical vacuum to one.

## Certified failure even near the flat gapless point

Uniformly for \(N\ge36\) and \(m\in[-1/2,1/2]\), if any \(\cos k_i\le0\) then \(M_k\ge1/2\), giving \(E_k\ge\log(3/2)\) (the omitted spatial sine term is nonnegative). \(\ell_N(E)=\cosh((N/2-1)E)/\cosh(NE/2)\) decreases for \(E\ge0\). The fraction of one-coordinate mesh with positive cosine is at most \(1/2+1/N\). Thus, exactly,
\[
 q_{\rm flat}\le\left[1-\big(1-(19/36)^3\big)
    \big(1/3-(2/3)^{35}\big)\right]^3<3/8 ,
 \qquad d_{\rm flat}>5/8 .
\]
This rules out the proposed \(d=O(1/N)\) certificate on this entire flat history even at massless bare tuning and at masses above the interacting strict-strip benchmark. It does not rule out a massless flat branch, separated propagation under a different low-energy scale or source, or a small defect on the true signed ensemble.

At \(N=36\), direct double-precision momentum sums (not interval bounds) give:
| \(m\) | \(\mathcal Q/p\) | \(1-\mathcal Q/p\) |
|---|---:|---:|
| \(-2.605712939/(4\log 36)\) | 0.0152977705664 | 0.984702229434 |
| \(-1/2592\) | 0.0138652105161 | 0.986134789484 |
| \(0\) | 0.0138622020546 | 0.986137797945 |
| \(1/2592\) | 0.0138591938325 | 0.986140806168 |

## A flat uncertainty obstruction for spread blades too

Let the same normalized one-color Hermitian Clifford row now be smeared in space, with its support contained in \(s\) coordinate planes perpendicular to the first direction, where \(1\le s\le N/8\); all spin coefficients are allowed. Before diagonalization each first-direction Fourier marginal weighs at most \(s/N\), by Cauchy–Schwarz in that direction and Parseval over the others. Use the reflection-invariant low set \(|j_1|<N/(8s)\) with centered representatives. Its cardinality is at most \(N/(4s)+1\), so its total row weight is at most \(3/8\), also after canonical rotation within \(\pm k\). All other sectors have \(|k_1|\ge\pi/(4s)\). Put \(q=1-\cos k_1\): for \(q\le1\), \(\sin^2 k_1\ge q\); for \(q\ge1\), \(M_k\ge q/2\). As \(b_k\le 15/2\), this gives \(\cosh E_k-1\ge q/60\) and \(E_k\ge |k_1|/25\) by \(\operatorname{arsinh}(x)\ge x/2\) for \(0\le x\le1\), \(\sin(|k_1|/2)\ge |k_1|/\pi\). In high sectors \(E_k\ge3/(100s)\) and \((N-1)E_k\ge1/5\). From
\[
 1-\ell_N(E)=\frac{(1-e^{-E})(1-e^{-(N-1)E})}{1+e^{-NE}},
 \qquad 1-e^{-x}\ge \tfrac12\min(x,1),
\]
their deficit is at least \(3/(4000s)\). Their total weight is at least \(5/8\). A three-color blade using this identical profile factorizes as before, so its deficit is at least the one-color deficit, in particular \(>1/(4000s)\). Hence sublinear support thickness \(s=o(N)\) cannot reach the \(O(1/N)\) first-step criterion in this free history even with optimally chosen local profiles. This does not exclude a low-momentum separated signal, a macroscopically spread mark, or interacting native criteria. Any physical realization of a spread blade beyond the flat chart must retain exact gauge-covariant transport and recheck native locality.

Exact companion: 38,103 integer/rational support and threshold checks; the floating-point table is descriptive only.
