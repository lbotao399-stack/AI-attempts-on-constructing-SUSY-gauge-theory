# Complete quartic electric slope in the flat transverse-pulse average

Use the [two independent transverse circle orientations](WARD_TRANSVERSE_ANGLE_QUADRATIC_AND_SEA_QUARTIC.md) on the flat static seed with untwisted spatial torons. Fix \(m=-1/2\), \(t=N/3\), \(d=t+1\); put the direction-one spatial pulses at times \(0,d\), with both amplitudes \(\delta\) in fundamental convention \(\exp(\delta T_X),\ T_X=-i\sigma\cdot X/2\). The neutral lobe normalization is \(\sin(\delta/2)\). The full Pfaffian weight, both AP arc weights and the translation-averaged centered clock are retained. This is a flat restricted family, not the distinct quantized magnetic seed.

In the uniform-\(p_{\rm spatial}=0\) source contraction set \(a=1/2,\ f_k=a^{k-1}/(1+a^N),\ b_k=a^{N-k-1}/(1+a^N)\), \(S_k=f_k+b_k\), and \(K_N=(2S_d+S_{d-2})/(4N)\). The quadratic electric term before orientation averaging is \(-K_N(X\cdot Y)\delta^2\); it averages to zero. The Wilson weight is independent of the two circle directions on these separate uniform pulses. The vacuum supplies \(-K_N C_N/2\) at degree four, where \(C_N(X\cdot Y)=-\frac12\operatorname{Tr}(G D'_X G D'_Y)\) in the actual AP directions.

In fact \(C_N>0\) mode by mode. In a fixed spatial Fourier mode write \(A=a+\sum_i(1-\cos p_i)\), \(\omega\) the free pole energy, \(B_+=e^{-d\omega}+e^{-(N-d)\omega}\), \(B_-=e^{-d\omega}-e^{-(N-d)\omega}\), and
\[
 U=\frac{(A-\cosh\omega)I-i\sum_i\gamma_i\sin p_i}{\sinh\omega},\qquad
 V=\gamma_1\cos p_1-i\sin p_1.
\]
Both matrices are unitary by the residue identity and Clifford relations. The AP kernels are \(G(\pm d;p)=(B_- U\pm B_+\gamma_0)/(2A(1+e^{-N\omega}))\). One-\(\gamma_0\) trace terms vanish; \(\gamma_0 V\gamma_0 V=-I\). Thus the numerator of the real spin trace in \(G(d)V G(-d)V\) is at least \(4(B_+^2-B_-^2)>0\), using \(\operatorname{Re}\operatorname{tr}[(UV)^2]\ge-4\). Color gives \(\operatorname{Tr}(L_XL_Y)=-2(X\cdot Y)\), canceling the minus sign of the mixed Majorana log term. This sign does not rely on a saddle approximation.

For the valence term, at lag \(d\) the origin pairs are \((-1,d-1),(1,d+1)\) with positive leaf products, and at lag \(d-2\) only \((1,d-1)\) with negative product, all within the exact AP clock. Same-pulse pairs do not meet. Independent angular parity kills cubic-times-linear leaves, same-slice derivatives and the \((3,1)\), \((1,3)\) exponents. The ordered aligned rotation chain is zero (\(L_X X=0\)); the reversed chain is \(Y^\top L_X L_Y X=1-(X\cdot Y)^2\) with average \(1/2\). Its spin kernel uses
\[
 G(v)\gamma_1G(-d)\gamma_1G(d-u)=G(v)G(d)G(d-u)
\]
at the selected spatial momentum. The \(\gamma_0\)-trace is \(2[b_v b_d b_{d-u}+f_v f_d f_{d-u}]\). The original leaf factors, temporal average and centered difference therefore give the explicit negative valence coefficient
\[
 -\frac1{8N}\left\{2[b_{d-1}b_db_{d+1}+f_{d-1}f_df_{d+1}]+b_{d-1}^2b_d+f_{d-1}^2f_d\right\}.
\]
The normalized coefficient is the sum of these two negative terms. No Wilson or normalization term multiplies a nonzero averaged quadratic row. At \(N=36\) a floating replay of all 46,656 spatial modes gives sea \(-2.5584004\,10^{-11}\), valence \(-3.0316490\,10^{-13}\), total \(-2.5887169\,10^{-11}\). The sign argument is exact independently of that numerical replay. For each admitted fixed \(N\) this yields a negative averaged electric slope at sufficiently small \(\delta\); it gives no radius uniform in \(N\), physical Ward determinant, or signed Haar complement bound.
