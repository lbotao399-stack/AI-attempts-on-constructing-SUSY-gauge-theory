# Weighted column refinement to the rooted spectral-power clip

Companion to overlap_rooted_spectral_power_clip_2026-12-05.md. Its weighted operator bound \(\|e^{\kappa f}C_{\tau,p}e^{-\kappa f}\|\le C\sqrt p/\tau\), \(\kappa=c\tau/\sqrt p\), implies more than a pointwise kernel bound. Take \(f(x)=d(x,y)\) and a complete unit site-spin-color frame at \(y\). Then
\[
 \left(\sum_x e^{2\kappa d(x,y)}\|(C_{\tau,p})_{xy}\|_{\rm HS}^2\right)^{1/2}
 \le C\sqrt p/\tau .
\]
The fixed one-site spin/color rank is the only Hilbert–Schmidt factor. By Cauchy–Schwarz and \(\sum_x e^{-2\kappa d(x,y)}\le C\kappa^{-4}\) on the original torus, the column \(\ell^1\) norm is at most \(Cp^{3/2}\tau^{-3}\), not \(Cp^{5/2}\tau^{-5}\) from summing the pointwise bound. Thus on the actual normalized rooted Q amplitudes \(b^{-2}\),
\[
 \|Q C_{\tau,p}(K_-^{\rm reg})^{1/2}\|_{\rm HS}^2
 \le C\operatorname{Tr}W\,b^{-4}p^{3}\tau^{-6}.
\]
Use the same positive ordering \(K_-^{\rm reg}\preceq W_-\) and original site-diagonal scalar anchor. Do not apply this to a general nonlocal anchor using only its trace.

The exact dressed row \(V_+=Q|_{H_{+,*}}-R_N\), \(R_N=U W_{00,+}^{-1}W_{01,+}\), allows separate spectral powers. On the complementary odd inverse write its true plus-minus \(L_0=C_{\tau,p_Q}+R_{\tau,p_Q}=C_{\tau,p_N}+R_{\tau,p_N}\) in the respective row terms. Use
\[
 V_+L_0(K_-^\mathrm{reg})^{1/2}
 = [Q C_{\tau,p_Q}+Q R_{\tau,p_Q}-R_N C_{\tau,p_N}-R_N R_{\tau,p_N}](K_-^\mathrm{reg})^{1/2}.
\]
Here \(Q|_{H_{+,*}}\) may be replaced by \(Q\) on \(C,R\) only because they annihilate the physical exact kernel. Squaring the four terms costs a factor four; no false joint cancellation is asserted. The hard budget after physical \(t\) is
\[
 C t\,[b^{-4}p_Q^3\tau^{-6}P_0+p_N\tau^{-2}P_{\rm null}]
\]
in the same original shell, with the usual explicit contact grades from the preceding result. Take \(\tau=1\), \(p_Q=\lfloor b^{5/3}/(\log b)^M\rfloor\), \(p_N=\lfloor b/(\log b)^M\rfloor\), \(t\asymp b^{-1}\). Both costs vanish times their displayed original pressures: \((\log b)^{-3M}P_0\) and \((\log b)^{-M}P_{\rm null}\). The remaining Q term uses genuinely deep nonzeros below \(b^{-5/6}(\log b)^{(M+1)/2}\), and the null-dressing term below \(b^{-1/2}(\log b)^{(M+1)/2}\), up to intermediate envelopes obtained as before at each choice \(u=\sqrt{A_0\log b/p}\). On fibres without exact kernel the second row term vanishes. These are **not** claims of physical \(b^{-1}\) control or pressure normalization. Extending the row bound to the physical scale would need a true local spectral moment under the anchored shell, or some cancellation of the propagated rooted amplitudes, not only a bounded global density of states.

## A concrete anchored local supplier sufficient to reach 1/b on the undressed row

Let \(P_0>0\) be the original shell pressure of \(p_W\). It would suffice to prove, only for the local anchor-weighted spectral measure in that shell,
\[
 \frac{1}{Z_0P_0}\int_{\cal E}p_W\sum_y W_-(y)\,
   {\rm Tr}(P_y\,1_{\{0<|D|\le u\}}P_y)\,d\mu_g
     \le C u^{1+\delta},\qquad c/b\le u\le u_0,
\]
for some fixed \(0<\delta<1\), with no inference from an unweighted spatial count. Indeed choose \(\tau=1,\ p\asymp b^2\log b\). The squared clip multiplier off zero is \(\le\min(p,\sigma^{-2})\). Below the smallest controlled threshold \(c/b\), use the bound at \(c/b\) and the crude \(p\) cap: this costs \(Cb^{1-\delta}\log b\). Above \(c/b\), dyadic integration costs \(Cb^{1-\delta}\), and the rest is \(O(1)\). Thus the same-anchor weighted mean unweighted column square is \(O(b^{1-\delta}\log b)\); no estimate below the physical threshold was needed and exact zeros are annihilated.

To turn this into rooted decay, split the column sum at radius \(R=C\sqrt p\log b\). Inside, Cauchy uses the above unweighted column square and the 4D volume factor at most \(C p^2(\log b)^4\). Outside, the already proved weighted locality makes the residual negligible with \(C\) large (on a small periodic torus the outside set may even be empty). The rooted first-pressure clip cost has factor \(t b^{-4} p^2(\log b)^4 b^{1-\delta}\log b=O(b^{-\delta}{\rm polylog}\,b)\) times \(P_0\) at \(t\asymp b^{-1}\). The spectral-power residual from nonzeros \(\sigma\ge c/b\) is suppressed by \(b^{-A}\) by increasing the proportionality in \(p\). This leaves only the physical-scale nonzeros below \(c/b\). The separate null-dressing component still needs its own local matrix-moment supplier. Neither supplier is claimed here.
