# Finite actual L=3 parity stripe: strictly positive integrated leading pressure shift

This uses the reviewed fixed-volume weak-coupling result in weak_coupling_actual_shell.md, the literal N=6 in four directions and positive \(m=1/2592\) body of #253 (pin 9b1710adfe114f536021ab803ba76a927d679cf0), the exact AP prescription, and the original October predictor at ratio \(L=3\). It uses the original parity stripe rather than an auxiliary harmonic probe. The #253 source parameterizes the noise penalty \(\lambda\) and convolution count \(J\) as supplied in its StepData; the proof below holds for every \(\lambda>0\) and positive integer \(J\), so it does not replace or vary an actual fixed penalty. It is not a Calendar-admitted outer ratio, a larger-volume estimate, or the limit at the reset's growing scaled probe.

## 1. Exact Wilson minimizer in the transverse channel

The stripe has half-amplitude harmonic component and signed nonconstant temporal-link component \(B_0(X)=(-1)^{X_1}/2\); changing its overall sign makes no difference to the resulting quadratic form. For coarse temporal Fourier momentum zero, the two frame terms in \(P_0\) cancel identically in all fine aliases, because they differ by one coarse temporal translation. The straight three-link temporal sum is zero for all aliases with nonzero fine temporal momentum. The centered weight \(w\) is the actual \(J\)-fold convolution, with one-dimensional Fourier multiplier \(((1+2\cos p)/3)^J\), killing all nonzero fine aliases of the zero momenta on axes 2, 3. Thus only fine temporal fields \(A_0(x_1)\) with \(p_1\in\{\pi/3,\pi,5\pi/3\}\) enter \(P_0^* B\), and those fields are fine Coulomb transverse. On these modes \(d^*d\) has eigenvalues \(1,4,1\). The target is the only reflection-odd coarse temporal channel with that momentum, while the other three link channels are reflection-even.

Write \(F(x_1)=2\cos(\pi x_1/3)\), \(G(x_1)=(-1)^{x_1}\). Fine/coarse Fourier conversion contributes \(V_c/V_f=1/81\), the actual path length contributes \(3\), and the signed source amplitude contributes \(1/2\). Applying \((d^*d)^{-1}\) therefore gives the exact profile
\[
 r(x_1)=\frac{(2/3)^J}{54}\left[F(x_1)+\rho G(x_1)\right],
 \quad\rho=\frac{(-1/2)^J}{4},\qquad
 s=\frac19\left[2(2/3)^{2J}+\tfrac14(1/3)^{2J}\right].
\]
Here \(P r=s B\) in the nonconstant sector. The minimizer profile is \(\lambda r/(1+\lambda s)\) by the single coarse temporal-channel equation; the harmonic profile is uniform with fine amplitude \(1/6\). Translation invariance of \(J_W\) eliminates their mixed term. This renders the whole-stripe cancellation question independent of any numerical choice of \(\lambda\) once the two quadratic forms are known to have the same sign.

## 2. The actual thermal Pfaffian contractions

Use fundamental links \(\exp(ihA_0(x_1)\sigma_3)\) so the charged temporal phase is \(2hA_0(x_1)\). The neutral factor stays constant and complex charge conjugation interchanges the two (equal determinant) charged sectors; positive Pfaffian orientation retains **one** charged Dirac log determinant, not twice it. Fourier transform only axes 0,2,3 (AP on axis 0). For each fine momentum the one-color \(D_W\) is a 24 by 24 spin and position matrix with periodic spatial coordinate 1. Its ordinary Wilson projector neighbors are \(-(1\mp\gamma_1)/2\); its diagonal uses the actual time phase \(p_0+2hA_0(x_1)\). Every spin entry is retained.

The literal \(Q\) mixes fine aliases through two coarse x1 centers in blocks of eight spin-center coordinates. For endpoint \(x=c+dx\) in a centered cell, an order with the temporal offset before the spatial offset uses \(A_0(c)\); the reverse uses \(A_0(x)\). Each has equal frequency among all shortest coordinate orders, including when axes 2,3 are active; zero offsets do not affect the average. Sum temporal offsets \(-1,0,1\) and set \(a=A_0(c)\), \(b=A_0(x)\). The resulting first three power-series coefficients from those paths are exactly
\[
(1+2\cos p_0,\ -2\sin p_0(a+b),\ -2\cos p_0(a^2+b^2)).
\]
Multiply by \((1+2\cos p_2)(1+2\cos p_3)/(9\sqrt{27})\), from the exact \(1/9\) centered cell coefficient and ratio of coarse/fine Fourier normalizers in just the transformed axes. Set all other entries zero. The adjoint gives \(Q^T\) in the real representation; these partial Fourier \(Q\) coefficients are real.

At positive mass all \(D_W\) blocks are invertible, so evaluation may take the determinant lemma without changing the body:
\[
\log\det(D_W+Q^TQ)=\log\det D_W+\sum_{\text{coarse aliases}}\!\log\det(1+QD_W^{-1}Q^*).
\]
The exact second jet for a determinant block \(M=M_0+hM_1+h^2M_2\) is \(2\operatorname{Tr}(M_0^{-1}M_2)-\operatorname{Tr}[(M_0^{-1}M_1)^2]\). Phase derivatives are literal; no artificial derivative insertion, bare det substitute, spin truncation, or fixed-momentum approximation. The modular replay also obtains \(J_W(1,1)=4\partial_t^2\log W_{\rm AP}(0)\) from the independent fully transformed toron calculation.

## 3. Certified sign

The IEEE replay bounds every output in the following intervals:
\[
\begin{array}{c|c}
A&J_W(A,A)\\ \hline
F&(-297,-296)\\
G&(-385,-384)\\
F+G&(-785,-784)\\
1&(-86,-85).
\end{array}
\]
Each initial block entry uses exact rational numbers and the fixed sine/cosine table at multiples of pi/6 (built with a square root), fewer than 20 elementary operations with operands of magnitude at most 32. The input error \(2^{-36}\) per complex entry in absolute real-plus-imaginary norm is overconservative at IEEE binary64. The replay propagates true max-row-sum error; multiplication budgets use \(2^{-40}\) times the inner dimension (more than 8000 binary64 unit roundoffs, hence above complex product, accumulation and norm rounding). Every proposed inverse is accepted only by a residual bound on \(I-MX\), using \(\|M^{-1}-X\|\le\|X\|\eta/(1-\eta)\); no trust in floating-point inversion steps is needed. Trace errors receive the full dimension factor. No exponentials or general trig implementations occur in this sign replay. The independently structured modular witness is a check of exact jets but does not establish a real sign.

In particular \(J_W(F+G,F+G)-J_W(F,F)-J_W(G,G)\in(-105,-102)\), and \(|\rho|\le1/8\), so \(J_W(F+\rho G,F+\rho G)<-296+105/8<0\). The harmonic contribution to the full stripe is \(-J_W(1,1)/(8L^2)>85/72\), and the transverse contribution is positive at every prescribed \(\lambda>0\). Hence
\[
\boxed{\lim_{\beta\to\infty}[h^2](\mathcal C_F-\mathcal C_G)(\text{literal parity stripe})>85/72.}
\]
The coefficient is the total coarse-body scalar log contrast at \(V_c=16\), not divided by \(V_c\). Runs: OPENBLAS_NUM_THREADS=1 python lattice-rg/transverse_certify.py and OPENBLAS_NUM_THREADS=1 python lattice-rg/transverse_mod.py.

Independent replay checked the exact temporal path weights, AP transport, one-charged Pfaffian factor, error padding and residual inverse bounds. An alternative real-space check of the transverse span is to pair (P A) with the stripe and sum over coarse time: the two frame terms cancel by shift, and the contiguous length-three paths cover all fine times once for each offset. The two passive spatial offset marginals are uniform modulo three, unchanged by folding the complete centered-cell convolution. The remaining transverse profile is even under (x_1mapsto -x_1) and odd under (x_1mapsto x_1+3), thus belongs to (operatorname{span}(F,G)). In fact the interval matrix is strictly negative definite on this entire span: (|J_W(F,G)|<53) and (296cdot384>53^2).
