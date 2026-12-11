# B08.5 research: high-window contrast for actual finite-link edits

2026-12-11 02:42 UTC. Pointwise result for two accepted fields on the original strict overlap collar, with the same cutoff, mass normalization, and original boundary conditions. No claim about independence, change in native measure, arbitrary volume-sized edits, or score. This controls the previously open high-window term for compact edits; the low term remains a native source problem.

Let \(W_0,W_1\) be the actual Hermitian Wilson sign kernels, \(\|W_i\|\le\Lambda\) and \(|W_i|\ge\delta I>0\) by the fixed collar; write \(r=\operatorname{rank}(W_1-W_0)\). For an edit on \(k\) physical links \(r\le Ck\) by the finite color/spin rows incident to those links. On the same spin/color Hilbert space of dimension \(d\), set \(A_i=(\Gamma+\operatorname{sgn} W_i)/2=\Gamma D_i\). Then \(|A_i|\le1\) and \(A_i^2=D_i^\dagger D_i\). Use the physical mass block \(D_m=m+(1-m)D\), not the additive shift. For \(0\le a<b\le1\) write \(\Delta=b^2-a^2\) and
\[
 f(t)=\tfrac14\log\frac{a^2+(1-a^2)t^2}{b^2+(1-b^2)t^2},\qquad
 h_u(t)=f(\min(1,|t|))-f(\min(u,|t|)),\qquad 0<u<1.
\]
Define the latter as zero for \(|t|\le u\), also when \(a=0\). This is exactly the high-window residual to clipping the genuine mass contrast. It is monotone in \(|t|\), and \(f(1)=0\). For \(u<t<1\),
\[
 0<f'(t)=\frac{\Delta t}{2[a^2+(1-a^2)t^2][b^2+(1-b^2)t^2]}\le\frac{\Delta}{2t^3}.
\]
Its radial variation is \(-f(u)\le\Delta/(4u^2)\) and its Lipschitz constant is at most \(\Delta/(2u^3)\).

**Two-sided count without a factor of two.** For Hermitian \(B_0,B_1\) and \(E=B_1-B_0\) with positive and negative inertia \(p,q\), respectively, the change of \(n_+(B_i-tI)\) belongs to \([-q,p]\) at each threshold by the min–max principle, and that of \(n_-(B_i+tI)\) belongs to \([-p,q]\). Thus the strict count outside \([-t,t]\) changes by at most \(p+q=\operatorname{rank}E\), including at exact threshold eigenvalues. Integrating this count against \(f'(t)\) on \((u,1)\) bounds the high trace change by \(\operatorname{rank}E\,\Delta/(4u^2)\).

**Apply to the genuine overlap pair.** Set \(\rho=1-\delta^2/\Lambda^2\). The binomial series for \(\operatorname{sgn}W=(W/\Lambda)(I-(I-W^2/\Lambda^2))^{-1/2}\), truncated after the term of degree \(L\) in \(I-W^2/\Lambda^2\), gives a polynomial \(P_L(W)\) of degree \(2L+1\), with norm error \(\le\rho^{L+1}/(1-\rho)\). If \(\rho=0\), the degree-one term is exact. Telescoping \(W_1^j-W_0^j\) puts the range of the polynomial difference in \(\sum_{l=0}^{2L} W_1^l\operatorname{ran}(W_1-W_0)\); its rank is at most \((2L+1)r\). For \(\widetilde A_i=(\Gamma+P_L(W_i))/2\), apply the count lemma, then pay the error back to the actual \(A_i\) by eigenvalue min–max and the scalar Lipschitz bound, including any approximate eigenvalues beyond the norm-one edge. This proves
\[
 \left|\operatorname{Tr}h_u(A_1)-\operatorname{Tr}h_u(A_0)\right|
 \le \frac{(2L+1)r\Delta}{4u^2}
       +\frac{d\,\Delta}{2u^3}\frac{\rho^{L+1}}{1-\rho}.
\]
Both endpoints remain in the original measure; the polynomial is only a proof device. For \(d=O(N^4)\), fixed \(\rho<1\), \(b=O(N^{-1})\), \(u=N^{-\eta}\) with \(0<\eta<1\), choose \(L=O(\log N)\) to make the second term \(O(N^{-2})\). The leading term is \(O(k\log N\,N^{-2+2\eta})\), vanishing for polylogarithmic-size edits. At this scale the window can be matched to Cayley clipping from the 02:12 note by the exact relation \(u_{\mathrm{Cayley}}=u/\sqrt{1-u^2}\) on low eigenvalues; the high proof itself never needs a Cayley inverse. In particular this does not substitute a high-window sign for the total signed contrast.

Finite exact count diagnostic: 140,000 real \(3\times3\) rank-0/1/2 edit and threshold pairs using characteristic-polynomial signed variations, with 5,292 cases where at least one counted threshold has an exact eigenvalue. No count violations. Remaining: native low projected/Schur return source estimates, sufficient relative comparison of whole admissible histories rather than one compact edit, and original normalization.
