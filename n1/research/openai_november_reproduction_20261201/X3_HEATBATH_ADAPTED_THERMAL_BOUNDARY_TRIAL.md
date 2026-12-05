# A gauge-integrated heatbath-adapted boundary trial with exact physical scale

Work on the already accepted Gauss-invariant Wilson physical link transfer and ordinary AP trace, with the correctly transversely padded native clover word. No replacement of the signed Pfaffian law by a Wilson/absolute-Pf gauge marginal is made. The result below gives an exact positive norm criterion and an energy decomposition test for a candidate slice trial; it does not establish the needed small energy or overlap for the actual interacting source.

## A mixed thermal trial can certify the native source without a naked HS projection

Let \(N\) be even, \(Z=\operatorname{Tr}_{\rm phys}T^N\), \(K=T^{N/2}\), and \(V,W\) self-adjoint gauge-invariant odd physical observables. Take \(V\) to be a correctly identified reflected polarization of the accepted current, not a proxy which replaces an unpadded Ward insertion. Use the thermal bilinear quantities
\[
 C_{VW}(0)=\Re\operatorname{Tr}(T^N V W)/Z,\qquad
 C_{VW}(N/2)=\Re\operatorname{Tr}(K V K W)/Z .
\]
Then
\[
 C_{VW}(0)-C_{VW}(N/2)
 =\Re\langle[K,V],[K,W]\rangle_{\rm HS}/(2Z).
\]
This follows by expanding the four terms and cyclic trace; it is the exact mixed \(k=N/2\) polarization of the paired commutator. In particular \(0\le C_{WW}(N/2)\le C_{WW}(0)\) and \(\|[K,V]\|_{\rm HS}^2\le 2Z C_{VV}(0)\).

Suppose a trial \(W\), which need not equal \(V\), has same-native thermal overlap
\[
 C_{VW}(0)\ge \rho\sqrt{C_{VV}(0)C_{WW}(0)},\qquad
 \|[K,W]\|_{\rm HS}^2/(2Z)\le\epsilon\,C_{WW}(0)
\]
with \(\rho>\sqrt\epsilon\) uniformly. Then the mixed physical midpoint reading is at least \((\rho-\sqrt\epsilon)\sqrt{C_{VV}(0)C_{WW}(0)}\). Since \(C_{VW}(N/2)\) is the real HS pairing of \(T^{N/4}VT^{N/4}\) with \(T^{N/4}WT^{N/4}\), the physical native current satisfies
\[
 C_{VV}(N/2)\ge(\rho-\sqrt\epsilon)^2 C_{VV}(0).
\]
For self-adjoint \(V\), positive spectral weights give \(C_{VV}(r)\ge C_{VV}(N/2)\) for every \(0\le r\le N\): pair \(a,b\) and use the exact \(\cosh[(r-N/2)(E_a-E_b)]\ge1\). Thus the verification can use only a genuine trial's midpoint energy, not transport of the difficult source itself. The exact same story applies with \(V=\mathcal L\) for \(S=T\mathcal L T\) when the accepted gauge-reflected source identification allows that interpretation: clocks stay \(p+2,q+2\) and the actual \(N^3Z_N\) normalization remains. A native lower \(s_N\) requires \(C_{VV}(0)\gtrsim N^3s_N\) in the formula's convention, so the resulting squared overlap before normalization is at least a constant times \(N^3Z_Ns_N\). Each actual renormalization factor multiplies both the proposed current and the comparison scale.

## Positive two-boundary bridge test for a heatbath-adapted multiplication trial

Embed the Gauss projection in the kernel on slice link coordinates \(x,y\) with the fermion fibers included. If the trial acts as multiplication by a gauge-covariant odd matrix \(W(x)\) on the fiber, it preserves the Gauss subspace. Write \(\mathcal K(x,y)\) for the kernel of \(K\) including the Gauss projection (or use an orthogonal gauge-coordinate realization with the same Haar Jacobian). The true half-cell bridge on two full boundaries is
\[
 d\lambda_K(x,y)=\frac{\|\mathcal K(x,y)\|_{\rm HS(fib)}^2}{Z}\,dx\,dy,\qquad
 \int d\lambda_K=1.
\]
It is positive by construction and is *not* the pure-Wilson boundary measure, the absolute Pfaffian measure, or a gauge history frozen behind a conditional. Each kernel has already integrated all interior link variables and fermions on its own actual half-interval. Where \(\mathcal K=0\) use zero for quotient terms. Exactly,
\[
 \frac{\|[K,W]\|_{\rm HS}^2}{Z}
  =\mathbb E_{\lambda_K}
       \frac{\|\mathcal K(x,y)W(y)-W(x)\mathcal K(x,y)\|_{\rm HS}^2}
            {\|\mathcal K(x,y)\|_{\rm HS}^2}.
\]
The \(y\)-marginal gives the actual normalized thermal boundary metric:
\[
 C_{WW}(0)=Z^{-1}\iint\|\mathcal K(x,y)W(y)\|_{\rm HS}^2\,dx\,dy ,
\]
not the average of an unweighted matrix norm under an independently chosen heatbath.

Polar-decompose each fiber map \(\mathcal K=U B\), \(B=(\mathcal K^\dagger\mathcal K)^{1/2}\); on equal finite-dimensional fibers the polar isometry extends to a unitary, and choices on the kernel do not affect the summed identity. Then exactly
\[
 U^\dagger(\mathcal K W(y)-W(x)\mathcal K)
 =[B,W(y)] + (W(y)-U^\dagger W(x)U)B.
\]
Thus a **measurable** heatbath or transport estimate can be checked by bounding two actual bridge-weighted squared terms: a covariant boundary variation under the actual fermionic polar transport, and the commutator with its positive singular factor. For instance define the integrals \(D_{\rm var},D_{\rm sing}\) of the squared respective terms divided by \(Z\), in \(dx\,dy\). Then \(\|[K,W]\|_{\rm HS}/\sqrt Z\le \sqrt{D_{\rm var}}+\sqrt{D_{\rm sing}}\) by the triangle inequality in the genuine bridge Hilbert space. If this sum is \(<\sqrt2\,\rho\,\sqrt{C_{WW}(0)}\) with a uniform strict margin, and the exact overlap above is certified, the native lower follows. A heatbath proof which estimates only \(D_{\rm var}\) leaves the thermal singular mismatch entirely unanswered; gauge mixing is not fermionic finite-energy transport. No inverse or pointwise absolute Pf denominator occurs anywhere. A true trial which is itself an integral/padded operator rather than multiplication still has the exact doubled-space mixed criterion, but not this particular single-kernel difference formula without separately deriving its sewn word.

## Negative controls

Take two parity states \(T_f=\mathrm{diag}(1,e^{-c/\beta})\) tensored with **any** positive gauge thermal transfer, and \(W=V\) an odd parity flip on the two states. The gauge transfer can have maximal classical heatbath mixing. Each actual fiber polar transport is the identity for nonnegative gauge kernel; hence \(D_{\rm var}=0\) for \(W\) constant in gauge variables. But \(D_{\rm sing}/(2C_{WW}(0))=1-2q^{N/2}/(1+q^N)\to1\), \(q=e^{-c/\beta}\). The same normalized native-scale scalar correlator still screens at any macroscopic separation. This is the simplest exact counterexample to inferring the needed lower from thermal gauge-coordinate coupling alone. It is diagnostic, not a claim that the actual Wilson singular factor has this gap.

To verify both terms for the interacting theory, a candidate trial would need its local gauge-invariant odd frame to be transported with the **actual** \(U(x,y)\), and its dominant thermal singular energies to narrowly couple those odd/even states furnishing the source overlap. The midpoint bridge removes small Pfaffians and signed normalization from the proof surface; it does not remove the need to establish low-energy weight in the actual coarse fermionic history.


## Required singular scale and a finite-dimensional certificate

At each \((x,y)\) diagonalize the actual half-interval singular factor \(B\) with singular values \(s_i\ge0\). Define the exact positive parent-source metric measure on pairs of fiber states by density \((s_i^2+s_j^2)|W_{ij}(y)|^2/(2Z C_{WW}(0))\) in \(dx\,dy\), excluding zero weights. It has total mass one. In this measure,
\[
 \frac{D_{\rm sing}}{2C_{WW}(0)}
  =\mathbb E\left[1-\operatorname{sech}\log(s_i/s_j)\right],
\]
where the right side's deficiency is 1 when exactly one \(s_i,s_j\) vanishes. This is elementary from \(1-2s_i s_j/(s_i^2+s_j^2)\). If the heatbath polar variation is already negligible, specifically \(D_{\rm var}=o(C_{WW}(0))\), an \(\epsilon\)-small midpoint commutator forces the same \(\epsilon+o(1)\) deficiency averaged in the *actual* thermal fiber metric, by the reverse triangle inequality. Hence for fixed \(a>0\), the metric mass on \(|\log s_i/s_j|>a\) is at most \((\epsilon+o(1))/(1-\operatorname{sech}a)\). Along a translation-invariant true eigenchannel, an \(O(1)\) ratio over the half-interval represents an \(O(N^{-1})\) transfer energy mismatch. For arbitrary coordinate-conditioned fiber singular values this last global eigenchannel interpretation is not assumed; the exact contrast criterion remains valid. This is a concrete necessary thermally weighted singular condition when boundary mixing has removed the angular error.

For an actual trial computation choose a finite gauge-invariant odd span \(\{W_i\}\), e.g. local covariant clovers times retained boundary characters, using matched reflected polarizations. Let \(G_{ij}=C_{W_iW_j}(0)\), \(b_i=C_{VW_i}(0)\), \(D_{ij}=\Re\langle[K,W_i],[K,W_j]\rangle/(2Z)\), and \(C=C_{VV}(0)\). On the support of \(G\), every real coefficient vector \(x\) certifies
\[
 C_{VV}(N/2)\ \ge\
 \frac{(|b^\top x|-\sqrt{C\,x^\top D x})_+^2}{x^\top G x}.
\]
The sign of \(x\) may be reversed. One can replace \(D\) by an actual upper Gram certificate from the two bridge terms, but not by an unrelated gauge heatbath variance. A deterministic starting trial is \(x=G^{-1}b\), with \(G^{-1}\) on its support. This is the equal-time optimal projection, not automatically a low midpoint-loss trial; one can optimize the displayed lower over the same span. Positivity of the result, with the original \(N^3 Z_N\) scaling, is checkable with rigorous enclosures of a few entries rather than reconstructing the full physical energy spectrum. Do not infer those entries from the one-step Wilson or strict-strip proxy.


### Sharp same-normalization mixed lower

The parent agent independently checked the midpoint identities and sharpened their lower bound. Normalize both sources by \(C_{VV}(0)^{1/2}\), \(C_{WW}(0)^{1/2}\), set \(x=C_{VV}(N/2)/C_{VV}(0)\), \(y=C_{WW}(N/2)/C_{WW}(0)\), and let \(\rho\in[0,1]\) be the normalized real equal-time overlap lower. Both physical forms \(C_{\rm mid}\) and \(C_0-C_{\rm mid}\) are positive bilinear forms, so two Cauchy–Schwarz inequalities give
\[
 \rho \le \sqrt{xy}+\sqrt{(1-x)(1-y)}.
\]
If \(y\ge1-\epsilon\) and \(\rho^2>\epsilon\), this forces the sharp bound
\[
 x\ge\left(\rho\sqrt{1-\epsilon}-\sqrt{1-\rho^2}\sqrt{\epsilon}\right)^2 .
\]
Indeed put \((\sqrt x,\sqrt{1-x})=(\cos\alpha,\sin\alpha)\), and similarly \(\gamma\) for \(y\). Their dot product is \(\cos(\alpha-\gamma)\), so \(\alpha\le \arccos\rho+\arcsin\sqrt\epsilon<\pi/2\). This is optimal from the two abstract positive forms (two real orthogonal one-dimensional sectors saturate both inequalities); no extra physical assumption or new normalization is used. In the finite heatbath span, take \(\rho=|b^\top x|/\sqrt{C\,x^\top Gx}\) and \(\epsilon=x^\top Dx/(x^\top Gx)\) whenever this is stronger than the previous display. In particular the trial feasibility threshold is simply \((b^\top x)^2>C\,x^\top D x\), independent of \(G\) apart from final normalization.


For the finite-span yes/no feasibility question, if \(b\) has a nonzero projection on \(\ker D\), that direction is an immediate zero-loss trial. Otherwise the supremum of \((b^\top x)^2/(x^\top Dx)\) is exactly \(b^\top D^+ b\), by ordinary Cauchy–Schwarz on \(\operatorname{ran}D\), attained by \(x=D^+b\) when \(b\neq0\). Thus a conservative certified bridge upper matrix \(D_{\rm up}\succeq D\) can be used to generate the practical trial \(D_{\rm up}^+b\), and \(b^\top D_{\rm up}^+b>C\) is directly sufficient (or certify the zero-loss null direction). This feasibility optimization need not maximize the final normalized lower bound, for which \(G\) still enters.

Independent analytic review confirmed the mixed commutator identity, the native shared bridge law and the refined sharp two-Gram bound. It does not certify an interacting trial or an X3 gate.