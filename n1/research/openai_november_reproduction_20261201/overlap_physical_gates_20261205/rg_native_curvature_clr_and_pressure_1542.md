# Native overlap counting at the four-dimensional curvature scale

On the admitted even \(N^4\) lattice with the original AP shift, set \(V=N^4\), \(D=(I+X|X|^{-1})/2\), \(X=W-I+K\), \(K=\sum_i\gamma_i S_i\), \(S_i=(T_i-T_i^\dagger)/2\). Use \(F(x)\) for the sum of fundamental plaquette chords within a fixed radius of \(x\). There are uniform constants such that, counting complex slots,
\[
 {\cal N}_D(s)\le C(1+Vs^4+\sum_p \|1-U_p\|^2),\qquad 0\le s\le1.
\]
This is deterministic on the existing collar, including flat resonant torons. Neither \(D\) nor its low space is replaced by the free operator.

## Transfer of local curvature through the actual polar factor

Write \(P=|X|, Q=|X^\dagger|, U=XP^{-1}\), so \(Q=UPU^\dagger\), \([U,P]=(Q-P)U\). The uniform Wilson-kernel gap is the standard \(X^\dagger X\ge1-30\epsilon_{\rm adj}\) at Wilson mass 1 (Hernández–Jansen–Lüscher, [§2.3](https://arxiv.org/pdf/hep-lat/9808010), with the same proof for signed AP shifts because the scalar signs cancel around plaquettes); the exact collar gives \(\epsilon_{\rm adj}\le2/120\). The conjugate \(XX^\dagger\) has the same gap. Both are fixed-range and uniformly bounded. For either \(H=P^2,Q^2\), expand \((H+t)^{-1}\) by the geometric series about a constant upper bound \(B+t\). Its ratio norm is at most \(1-c/B<1\), the range grows linearly in the series index, and the leading factor is \(1/(B+t)\). Thus the block kernels are bounded uniformly by \(C(1+t)^{-1}e^{-c d(x,y)}\). The same expansion, or the integral of these resolvents, gives exponential locality of \(U\).

Use the square-root resolvent identity with its multiplication order:
\[
 Q-P=\pi^{-1}\int_0^\infty t^{1/2}(Q^2+t)^{-1}(XX^\dagger-X^\dagger X)(P^2+t)^{-1}\,dt .
\]
The difference is \(2[K,W]\); each term is a finite word containing a basic shift commutator in different directions. A mixed signed-shift commutator has a unitary shift times a transported adjoint plaquette deviation. Combining the kernels above, with slightly decreased exponential rate to absorb convolutions, bounds \([(Q-P)U]_{xy}\) by \(C\sum_z e^{-c(d(x,z)+d(z,y))} F(z)\). Twice weighted Cauchy–Schwarz and the uniform exponential sum on the torus imply
\[
 \|(Q-P)U v\|^2\le C\sum_y (e^{-c d}*F^2)(y)|v_y|^2.
\]
On the true \(\sigma(D)\le s\) spectral subspace, normality gives \(\|Dv\|,\|D^\dagger v\|\le s\|v\|\). The exact two identities \(X+P=2PD+(Q-P)U\), \(X^\dagger+P=2PD^\dagger\) bound \(\|Kv\|^2\) by \(C s^2\|v\|^2\) plus that local potential. Expanding \(K^\dagger K\), the Pauli cross \(-\sum_{i<j}\gamma_i\gamma_j[S_i,S_j]\) is bounded in absolute quadratic form by a multiplication operator \(CF\) after enlarging the fixed radius (use \(2|v_x||v_y|\le|v_x|^2+|v_y|^2\) for each finite shift). Thus for this subspace
\[
 \langle v,Lv\rangle\le C s^2\|v\|^2+\langle v,F_{\rm eff}v\rangle,\qquad L=-\sum_i S_i^2,\quad F_{\rm eff}\ge0,\quad
 \sum_x F_{\rm eff}(x)^2\le C\sum_p\|1-U_p\|^2 .
\]
The last follows from Young's inequality, bounded \(F\), and fixed plaquette multiplicity.

## Elementary finite-volume counting inequality

\(L=\sum_i(2-T_i^2-T_i^{-2})/4\). Unitary walk expansion bounds its on-site heat kernels by the scalar periodic two-step kernel, times the fixed spin/color multiplicity in the trace. On the even torus the walks are on the 16 parity components; each scalar return kernel is \(\le C((1+t)^{-2}+V^{-1})\) by the Fourier Gaussian sum on the component. Thus \(A=L+N^{-2}\) has diagonal heat trace \(\le Ct^{-2}\) for every \(t>0\). For large \(t\), the \(V^{-1}e^{-t/N^2}\) term has the same bound, uniformly in \(N\).

Here is the required finite heat-kernel counting argument, without a scalar-positivity assumption on the vector semigroup. For nonnegative multiplication \(Y\), let \(f=\sqrt{Y}\), \(T=M_f A^{-1/2}\). Let \(E_i\) be spatial dyadic bands of \(f\) at \(2^i\) and \(Q_j\) spectral dyadic bands of \(A^{-1/2}\) at \(2^j\). Zero \(f\) rows vanish. At fixed \(i+j=k\) the blocks \(E_i T Q_j\) have pairwise orthogonal ranges and pairwise orthogonal domains, so their sum has norm \(\le4\cdot2^k\). Sum \(k\le-5\) to get norm \(\le1/4\). For the other blocks the squared Hilbert–Schmidt norms add by the two orthogonal partitions. Since \(Q_j\le e\,e^{-2^{2j}A}\), including on capped finite bands, the diagonal heat estimate gives
\[
 \|E_iTQ_j\|_{\rm HS}^2\le C2^{-2j}\sum_{x\in E_i}f(x)^2.
\]
Sum \(j>-5-i\), then \(i\), to obtain at most \(C\sum_x f(x)^4\). Singular-value min-max at threshold 1 and inertia of \(A-Y=A^{1/2}(I-T^\dagger T)A^{1/2}\) now give \(n_-(A-Y)\le C\sum_xY(x)^2\). Take \(Y=F_{\rm eff}+Cs^2+2N^{-2}\), enlarging \(C\) if needed: the form is strictly negative on the entire specified low overlap band. Since \(VN^{-4}=1\), this proves the claimed count. No local singular directions have been discarded.

## Actual compensated pressure consequence

For the actual positive compensated weight \(G_q(m)\), \(q>2\) fixed, \(m=a/N\) with prescribed fixed \(a>0\), the existing matched native action Chernoff at \(\beta_N=4\log N\) gives \(\sum_p\|1-U_p\|^2\le A_0 V/\beta_N\) with probability \(1-e^{-c_{A_0}V}\), where \(c_{A_0}\) can exceed any fixed constant by increasing \(A_0\). On this event all spectral thresholds obey
\[
 {\cal N}_D(s)\le C_{A_0}(1+Vs^4+V/\beta_N).
\]
The exact positive compensation logarithmic derivative for a slot at \(s>0\) is bounded by \(C_q\min(1,(m/s)^{2q})\), by the binomial rational identity in the preceding note. Exact zero slots have a bounded mass derivative by the positive-mass determinant identity. Summing dyadic bins with \(q>2\) gives the uniform bound \(C_{q,b,A_0}(1+Vm^4+V/\beta_N)\) for \(m\le m'\le bm\), fixed \(b\ge1\). The complement has crude pointwise log cost \(C_{q,b}V\), so the original Chernoff bound absorbs it when integrating the ratio against the actual \(G_q(m)\) law. Hence
\[
 0\le\log\frac{Z_{G_q(bm)}}{Z_{G_q(m)}}\le C_{q,b}(1+Vm^4+V/\beta_N).
\]
This improves the previous \(V/\sqrt{\beta_N}\) and \(Vm^2\) terms. The curvature-volume term still overwhelms what a microscopic clock, massless partition comparison, or ambient physical signed source bound requires. No score claimed.

For completeness one can integrate a longer increasing mass strip on any starting positive law with the same action tail \(\Pr(E>A_0 V/\beta_N+x)\le e^{-cV-\beta_N x/2}\), \(E=\sum_p\|1-U_p\|^2\), after absorbing the fixed chord-to-action convention into constants. The pointwise count and dyadic derivative integrate to \(C_q[VM^4+(1+E)\ell]\), \(M\ge m>0\), \(\ell=\log(M/m)\). If \(\ell\le c_q\beta_N\) with sufficiently small constant, integrating the action tail gives
\[
 \log(Z_{G_q(M)}/Z_{G_q(m)})\le C_q[VM^4+(1+V/\beta_N)\ell]+O(e^{-cV}).
\]
Indeed for \(X=(E-A_0V/\beta_N)_+\), \(\mathbb E e^{C_q\ell X}\le 1+O(e^{-cV})\) by the integrated tail. This is a statement about starting laws satisfying the specified Chernoff input, not about taking \(m=0\). 
