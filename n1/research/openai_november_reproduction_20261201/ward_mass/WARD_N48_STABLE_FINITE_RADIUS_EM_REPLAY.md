# Stabilized finite-radius three-link E/M replay

Use the same common three-link \(N=48\) geometry, actual source/reader sites and AP Fourier kernels as the [degree-eight E/M result](WARD_N48_COMMON_DEGREE_EIGHT_NORMALIZED.md), but evaluate at finite quaternion radius \(r=0.05\). One magnetic orientation is fixed by common color rotation. On the remaining independent spheres, large direct one-bridge contributions would swamp the actual signed mean if merely accumulated in floating point. Instead use the exact cancellation of that block after the local angular averages and compute its vacuum-modulated remainder.

Write \(a,b\) for the source and reader active supports, \(D_a,D_b\) for their local Wilson perturbations, \(s,r_o\) for the external source and reader support, and \(G\) for actual AP free blocks. Define
\[
 A_0=(I+G_{aa}D_a)^{-1},\quad B_0=(I+G_{bb}D_b)^{-1},\quad
 Y_A=A_0G_{as},\quad L_A=A_0G_{ab}D_b,\qquad
 R_b=B_0(G_{bs}-G_{ba}D_aY_A),\quad T=B_0G_{ba}D_a L_A .
\]
Set \(W=G_{r_o a}D_a L_A,\ H_0=G_{r_o b}D_b\). The one-bridge part and the extra exact ordered contribution are
\[
 M_{\rm lin}=G_{r_o s}-G_{r_o a}D_aY_A-H_0R_b,\quad
 M_{\rm extra}=WR_b+(W-H_0)(I-T)^{-1}T R_b .
\]
This follows by solving the two block equations with \(Y_b=(I-T)^{-1}R_b\). The cross vacuum is \(p=\sqrt{\det(I-T)}\) on its branch through zero perturbation, multiplying the two exact local Pfaffians. After inserting the source/reader clover factors, the independent orientation average of \(M_{\rm lin}\) with only the local vacua is zero by one-vector color invariance at each end. Hence evaluate \((p-1)M_{\rm lin}+pM_{\rm extra}\) against the actual local Pfaffians, using a stabilized exponential-minus-one for the cross log. In particular \(WR_b\) cannot be dropped: it includes the leading three-bridge term.

With the 72-component support and full AP \(48^3\) mode sums, the floating replay at radius \(0.05\) gives signed local E/M angular numerator \(4.14646226330194\,10^{-27}\), angular vacuum \(0.9981604530832144\) relative to flat, and hence quotient \(4.154103932382762\,10^{-27}\) before common clover factors. Its divided \(r^4\) value is \(6.64656629181242\,10^{-22}\). The low-degree cubic angular rules of degrees two and four agreed to about \(10^{-35}\) in the quotient in this replay; they are not full interval-exact quadrature of every higher polynomial degree at finite radius. No outward finite-radius certificate or estimate of the exterior complement follows.

At larger radii the same physical block formula gives the following floating angular results:
\[
 \begin{array}{c|ccc}
 r&N_{\rm ang}&Z_{\rm ang}&N_{\rm ang}/Z_{\rm ang}\\ \hline
 0.12 &1.350968489033494\,10^{-25}&0.9894431540087951&1.365382623104677\,10^{-25}\\
 0.20 &1.001991087339509\,10^{-24}&0.9709066988036493&1.032015834862569\,10^{-24}
 \end{array}
\]
At \(r=0.12\) the degree-six sphere rules used 676 tuples after fixing the magnetic axis; at \(0.20\) the 196-tuple degree-four replay agreed with degree two to roughly \(5.25\,10^{-35}\) on the quotient. The cross log was evaluated as \(-\operatorname{tr}T-\frac12\operatorname{tr}T^2\), with the smaller cubic tail controlled only diagnostically using the measured tiny cross-matrix norm. Neither these convergence comparisons nor the numerical cross norms amount to outward bounds on the full angular means.
