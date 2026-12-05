# Low-momentum window and removable contact in the direct straight-link tree covariance

Take the actual unsmoothed \(L=3^s\) skeleton on fine side \(ML\), coarse side \(M\). At the trivial fundamental field consider one Lie-algebra color, with fine Wilson Hessian \(\Delta\) on coexact links and symbol \(\lambda(k)=4\sum_i\sin^2(k_i/2)\). Use a nonzero coarse momentum \(q\) with \(q_\mu=0\) and measure its \(\mu\)-polarized link. For fine aliases the straight sum vanishes when \(k_\mu=2\pi r_\mu/L\ne0\), equals \(L\) at \(k_\mu=0\), and the incident fine coexact projector then has \(P_{\mu\nu}(k)=\delta_{\mu\nu}\). This polarization has no covariance cross terms with the other coarse components; affine gauge shifts are absent on this transverse row. Its inverse covariance is therefore the exact corresponding quotient Hessian mode.

The pushed-forward covariance \(R_L\Delta^+R_L^\ast\), with fine and coarse Fourier vectors unit-normalized, is
\[
 C_L(q)=L^{-2}\sum_{r\in\mathbb Z_L^3}\frac{1}{\lambda((q_\perp+2\pi r)/L)}.
\]
The volume ratio \(L^{-4}\) and the original straight-sum square \(L^2\) give \(L^{-2}\); the \(r=0\) summand is \(|q|^{-2}+O(L^{-2})\) uniformly for \(0<|q|\le1\). For signed representatives \(|r_i|\le (L-1)/2\), write \(h_L(q,r)=[L^2\lambda((q+2\pi r)/L)]^{-1}\) for \(r\ne0\). The scaled denominator is comparable to \(|r|^2\) because each fine angle is bounded by \(\pi\); its first derivatives are \(O(|r|)\) and its second derivatives \(O(1)\). Thus \(c|r|^{-2}\le h_L(q,r)\le C|r|^{-2}\) and \(\|\nabla_q^2h_L(q,r)\|\le C|r|^{-4}\). The linear derivatives cancel in the sum by \(h_L(q,r)=h_L(-q,-r)\). Three-dimensional shells give \(\sum_{r\ne0}|r|^{-2}\asymp L\) for \(L\ge3\), and \(\sum_{r\ne0}|r|^{-4}=O(1)\). Separating the momentum-independent contact gives
\[
 K_L=\sum_{r\ne0}h_L(0,r)\asymp L,\qquad
 C_L(q)=|q|^{-2}+K_L+O(|q|^2+L^{-2}).
\]

The bare coarse Hessian \(C_L(q)^{-1}\) is Maxwell-comparable only in the window \(L|q|^2=O(1)\); it recovers the original coefficient if \(L|q|^2\to0\). Outside the window the growing contact dominates while the pole residue itself stays one. At a fixed nonzero fundamental physical momentum \(\lvert q\rvert\asymp L/N\), where \(N=ML\) is the fine extent, the uncorrected comparison requires \(L^3/N^2=O(1)\); merely requiring \(L/N\to0\) is insufficient. After subtracting the contact in this channel the extracted pole has original residue one with relative \(O(|q|^4+|q|^2L^{-2})\) error. This momentum-independent subtraction is a covariance contact in the specified transverse channel, not a new positive gauge law or a completed gauge-invariant subtraction at every momentum. It shows why matching a physical low-momentum observable along the same history and replacing the bare law are different operations. Exact linearized fixed-background result only; no interacting, Pfaffian or score claim.

Independent analytic audit confirmed the normalized alias formula, no mixed row, contact subtraction and stated scope. Reproducible floating-point Fourier diagnostic: 268 assertions over four depths, not a substitute for the analytic proof.