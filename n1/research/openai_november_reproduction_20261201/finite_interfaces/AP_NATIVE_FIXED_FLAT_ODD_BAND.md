# Native AP centered odd band in the fixed-flat Wilson benchmark

Freeze every original SU(2) gauge link and temporal seam to the identity on the original AP torus. Use the original unit local odd blade \(U=i p_1p_2p_3\), with identical unit local real Clifford row in the three free colors, and \(A=\operatorname{Herm}(S^{-1/2}US^{1/2})\) for the positive free one-slice matter transfer \(S\). The fixed-field original oriented AP vacuum is the divisor throughout. This is not a gauge-integrated or Gauss-projected observable and cannot be used as an interacting critical score.

## Exact separated clocks, with the original \(A\) rather than \(U\)

Put \(k=2\pi n/N,\ M_k=m+\sum_i(1-\cos k_i)\), \(b_k=1+M_k\), \(c_k=1+(M_k^2+\sum_i\sin^2 k_i)/(2b_k)\), \(r_k=(c_k+\sqrt{c_k^2-1})^{-1}\). The Wilson time Fourier denominator gives the positive decay root \(r_k\) on this flat transfer. For one color, the original coherent AP linear Clifford contraction at the two separated times is
\[
L(j)=N^{-3}\sum_k\frac{r_k^j+r_k^{N-j}}{1+r_k^N}.
\]
The local unit row has uniform momentum weight; canonical rotation within the momentum pair \(k,-k\) preserves its total squared linear-mode coefficient and the two gaps are identical. The color signs from gathering the three pairs cancel \(i^2\), so the native blade gives \(C_U(j)=L(j)^3\). For eigenstates of \(S\) with energy difference \(g\), the Hermitian balanced row multiplies the corresponding matrix element of \(U\) by \(\cosh(g/2)\) (the sign of \(g\) is irrelevant). Squaring the multiplier, \(\cosh^2(g/2)=(e^g+2+e^{-g})/4\), proves the exact formula
\[
C_A(j)=\frac{C_U(j-1)+2C_U(j)+C_U(j+1)}4
\]
for the disjoint clocks used below. This is one original separated two-point read, not a fresh choice of smearing, an equal-time contact or the first-step defect. The massless zero-energy mode causes no divide-by-zero: \(r=1\) gives exactly 1 in the ratio and the temporal fermion mesh remains antiperiodic.

## Directed finite-window band acceptance

At \(N=36\) use \(d=3\), with native \(A\) clocks \(18,15,12\), respectively \(M_0,M_1,M_2\) in AP_NATIVE_A_ONLY_CENTERED_ODD_BAND. For \(q_L=21/20,q_U=5\), compute
\[
Q=-M_2/2 +(q_L+q_U)M_1-(q_Lq_U+1/2)M_0 .
\]
For the folded native gap measure \(dM\), \(M(q_L<\cosh(3g)<q_U)\ge4Q/(q_U-q_L)^2\). The band is strictly positive and finite, \(g\in(\operatorname{arcosh}(21/20)/3,\operatorname{arcosh}(5)/3)\); in units \(a=1/36\) physical energy is \(36g\). The code's exact intervals (displayed coarsened) give:

| Bare mass | \(C_A(18)\) | \(C_A(15)\) | \(C_A(12)\) | \(Q\) | Certified mass lower bound (coarsened down) |
|---|---:|---:|---:|---:|---:|
| \(0\) | \(8.798500\,10^{-14}\) | \(1.392602\,10^{-13}\) | \(6.000224\,10^{-13}\) | \(3.659916\,10^{-14}\) | \(9.3828\,10^{-15}\) |
| \(-1/2592\) | \(8.798473\,10^{-14}\) | \(1.392629\,10^{-13}\) | \(6.000838\,10^{-13}\) | \(3.658668\,10^{-14}\) | \(9.3796\,10^{-15}\) |
| \(+1/2592\) | \(8.797750\,10^{-14}\) | \(1.392469\,10^{-13}\) | \(5.999331\,10^{-13}\) | \(3.660656\,10^{-14}\) | \(9.3847\,10^{-15}\) |

The replay uses 40-decimal directed BigInt intervals, Machin's identity and alternating arctangent bounds for \(\pi\), alternating cosine remainders after terms decrease, integer square-root enclosures, and the positive AP denominator. All \(19^3\) representatives are included at the correct parity multiplicities rather than extrapolated from the first few low shells. It asserts \(Q>3.6\,10^{-14}\) and certified mass bound \(>9\,10^{-15}\) separately on each actual frozen branch. This shows the separated-gap diagnostic succeeds even on the fixed flat history where the local single-step near-unitarity criterion fails severely.

## Necessary odd normalization in the free benchmark

More generally let \(m=\mu/N\) with real fixed \(\mu\) and \(j/N\to u\in(0,1)\). Relabel the spatial mesh by centered integers. For fixed \(n\), expansion of the exact Wilson energy gives \(N E_{2\pi n/N}\to \omega_n=\sqrt{\mu^2+4\pi^2|n|^2}\). In the entire \(|m|\le1/2\) window the free dispersion has \(E_k\ge\max_i|k_i|/25\), as shown by the cosine/sine split in AP_NATIVE_BALANCED_ODD_FLAT_UV_OBSTRUCTION. Take \(j/N\in[\delta,1-\delta]\) for some \(\delta>0\). Each unnormalized one-color sum, including at clocks \(j\pm1\) with a smaller common \(\delta\), has a summable majorant \(2\exp[-(2\pi\delta/25)\|n\|_\infty]\). Dominated convergence gives
\[
N^9 C_A(j)\ \longrightarrow\
\left[\sum_{n\in\mathbb Z^3}
 \frac{e^{-u\omega_n}+e^{-(1-u)\omega_n}}{1+e^{-\omega_n}}\right]^3.
\]
The limit is finite and strictly positive even for \(\mu=0\), so the native unrescaled local three-color read at such clocks is of order \(N^{-9}\). In particular an absolute lower bound independent of \(N\) on any fixed positive finite-band weight of this unrescaled mark is impossible on the free benchmark: its positive band contributes to the centered \(C_A\) with a multiplier bounded below for \(Ng\) bounded. Uniform native band testing for this field therefore needs a physically justified renormalization, or a separately declared relative/normalized spectral objective. This does not identify the interacting renormalization, assume critical transport, or prove anything about the full signed ensemble.

## Directed positive limit with the free normalization

At \(\mu=0\), choose \(N\) a multiple of 12 and \(d=N/12\) so that the three fractions are \(u=1/2,5/12,1/3\). Keep the same rational band, now \(\cosh(Ng/12)\in(21/20,5)\). The native inequality and the continuum mesh limit above imply
\[
5.42<\lim_{N\to\infty}N^9Q_N<5.43,\qquad
\liminf_{N\to\infty}N^9 M_N\big(21/20<\cosh(Ng/12)<5\big)>1.38 .
\]
For independent replay, sum all integer modes with \(\|n\|_\infty\le12\), grouped by \(|n|^2\). Each one-color omitted shell has at most \(2(24k^2+2)8^{-k}\) for \(k\ge13\), since \(\min(u,1-u)\ge1/3\) and \(e^{2\pi/3}>8\) by a directed lower Taylor sum. Successive majorant terms have ratio \(<1/6\), so \(6/5\) times the first shell controls the total tail. Bound each retained exponential by a positive Taylor sum with a geometric tail and invert. The continuum inequalities are checked with directed intervals and establish positive separated odd weight on the *normalized free sequence* only. They do not validate this source normalization on the interacting Wilson trajectory.
