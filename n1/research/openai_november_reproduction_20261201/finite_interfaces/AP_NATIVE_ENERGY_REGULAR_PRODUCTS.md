# X4: product compatibility needs energy-regular multipliers

Keep the original AP reflected test amplitudes and native physical clock. At the attachment cut write \(v_N(F)=F T_N^{h_N}/\sqrt{Z_N}\) in the transfer Hilbert–Schmidt representation (physical times in powers are converted to lattice units), so \(v_N(AF)=L_{A_N}v_N(F)\) for the actual gauge-invariant completed product, with \(L_A\) left multiplication. Use the already prescribed contact-completed order, not the literal Berezin product. Away from that cut the hypothesis below must be checked for the actual transported multiplier, not for the bare slice block. Write \(D_N=H_{\rm left}-H_{\rm right}\) in physical units on the relevant transfer support.

## Exact native obstruction

The vanishing-collar construction preserves every positive clock and removes the boundary escape atom from the zero norm. It cannot automatically preserve multiplication. The original gauge-invariant unit Clifford blade \(O_N=iP_1P_2P_3\) has \(O_N^2=I\) exactly, as established in AP_NATIVE_CANONICAL_MULTIPOINT_CONTACTS.md. On the strict angular strip and a scaling where the native long-clock screening applies at every fixed positive clock, its positive clock limits vanish, but the identity clock is one. Therefore the boundary escape kernel is not a product ideal, even for actual physical marks. A common translation of both insertions preserves their exact coincident product and so does not cure this counterexample. This is not a statement about the actual tuned mass outside the strip.

## A sufficient energy test on native multipliers

Assume \(\|L_{A_N}\|\le M\) and that \([D_N,L_{A_N}]\) extends to a bounded operator with norm \(\le C\), uniform in native cutoff in physical units. These hypotheses include domain preservation by the multiplier; one can equivalently work with bounded commutator forms on a spectral core. For \(P_L=\mathbf1_{D_N\le L}\), \(Q_R=\mathbf1_{D_N\ge R}\), \(R>L\), the original transfer projections satisfy
\[
 \|P_L L_{A_N}Q_R\|,\ \|Q_R L_{A_N}P_L\|\ \le C/(R-L).
\]
Indeed with \(X=P_L L_{A_N}Q_R\), the separated spectral blocks solve \(D_L X-XD_R=P_L[D_N,L_{A_N}]Q_R\). Integrate the derivative of \(e^{t(D_L-L)}X e^{-t(D_R-L)}\) from \(0\) to \(\infty\); its integrand is bounded by \(C e^{-t(R-L)}\). The opposite block follows by adjoint. The same argument applies to the negative spectral wing by replacing \(D_N\) with \(-D_N\).

Suppose \(v_N(F)\) has bounded zero-clock norms and all actual positive clock limits vanish. Then \(\|P_R v_N(F)\|\to0\) for every fixed \(R\), because \(e^{-tD_N}\ge e^{-tR}\) on that projection in its quadratic form. Split at \(R>L\); for fixed \(L\),
\[
 \limsup_N\|P_L v_N(AF)\|\le C\,\limsup_N\|v_N(F)\|/(R-L).
\]
Send \(R\to\infty\). Thus the multiplier does not turn an escaping vector into retained boundary mass. If \(v_N(F)\) is tight in energy, split the outgoing tail around a fixed sufficiently large input cutoff, then apply the opposite separated-block bound and take the outgoing cutoff to infinity. Both wings are tight after multiplication, including for vanishing-collar representatives with the previously proved tightness. Operator norms control the high-to-high term. The argument also works with the more general input hypotheses that these compression norms tend to zero uniformly as the separation tends to infinity, not necessarily with a commutator.

Consequently, once common native mixed-clock limits for the required words and their products have separately been established, a uniformly energy-regular family acts as bounded left multipliers on the retained sector; reducing a representative by an escaping sequence gives the same retained result. The same conclusion for right products needs its actual reversed-cut/adjoint representative and the same block control. For the bounded action estimate, fix an output cutoff \(L\), apply \(\|P_L L_{A_N}P_R\|\le M\), suppress the complementary block as above, and take \(R\to\infty\) before \(L\to\infty\) on the limiting spectral norms. This gives norm at most \(M\) on the retained sector. The original contact relations and associativity are inherited for products within this family, with the stated common limits, not for the whole unrestricted equal-time Clifford algebra.

The strict-strip blade explicitly fails the energy test. The identity amplitude \(v_N(I)\) is \(D_N=0\) and has norm one; the blade amplitude also has norm one. The native strict-strip spectral screening places all but \(O(\operatorname{poly}(\beta)e^{-c'\beta^2})\) of its norm outside the absolute physical band \(c/(\beta a_N)\), where \(a_N\) is the native physical time step. Hence \(\|[D_N,L_{O_N}]v_N(I)\|\gtrsim(\beta a_N)^{-1}\) (or the energy-domain norm is infinite). This divergence, when \(\beta a_N\to0\), explains quantitatively why exact CAR is insufficient.

## A quantitative projected odd covariance design

For a uniformly bounded physical odd insertion \(A_N\), a real smooth transfer-time convolution is an explicit energy-regular multiplier on the original transfer Hilbert space:
\[
 A_{N,\chi}=\int_{\mathbb R}\chi(t)e^{itH_N}A_Ne^{-itH_N}\,dt,\quad
 \|A_{N,\chi}\|\le\|\chi\|_1\|A_N\|,\quad
 \|[H_N,A_{N,\chi}]\|\le\|\chi'\|_1\|A_N\|.
\]
The commutator bound follows by integrating the time-translation derivative by parts, or differentiating the shifted integrable kernel in operator norm. Parity/gauge invariance remain. With \(v_N(I)\) stationary in the gap generator, \(v_N(A_{N,\chi})=\widehat\chi(\pm D_N)v_N(A_N)\), the sign fixed by the Fourier convention. Thus original odd covariance has the same positive spectral measure multiplied by \(|\widehat\chi|^2\), with no law replacement. If the actual odd band \(|\lambda|\le E\) has certified mass \(c>0\), choose \(\chi\) with \(\inf_{[-E,E]}|\widehat\chi|\ge c_\chi>0\); the smoothed mark retains at least \(c_\chi^2c\) there and has energy-controlled product estimates. Conversely if the odd band is strictly screened as above, any fixed \(C_c^\infty\) convolution loses the whole norm, quantitatively at most the screened low-band mass times \(\|\chi\|_1^2\) plus \(C_{\chi,p}(\beta a_N)^{2p}\) for each fixed \(p\), by Fourier integration by parts. Such convolution is a transfer-defined mark, not asserted to be a literal Euclidean time-local source; nothing here proves existence of an actual critical odd band. A fixed positive Euclidean collar as in the previous note instead gives native one-vector energy estimates but does not give this two-sided operator commutator bound.
