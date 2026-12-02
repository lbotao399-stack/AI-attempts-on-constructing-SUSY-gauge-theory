# Reflected shell comparison and a one-slab defect bound

Use the positive AP transfer and the original normalization and padding of [the conjoined marks](WARD_CONJOINED_REFLECTED_MARKS.md). Set \(U=E_++B_-\), with \(V\) its coherent reverse, and \(H=-\log B\) on the positive support. With \(q=N/2-2\), the negative-minus-positive midpoint gap tail is
\[
D(a)=(N^3Z_N)^{-1}\int e^{-qE}\operatorname{Tr}_h\!\left[dP_H(E)\left(U^\dagger Q_a(E)U-UQ_a(E)U^\dagger\right)\right],
\quad Q_a(E)=\mathbf1_{[E+a,\infty)}(H)e^{-qH}.
\]
For \(a>0\), pair an incoming low energy \(E\) with a high energy at least \(E+a\). In the spectral-entry sum the two squared amplitudes are the forward transition of \(U\) and its reverse. Both carry the same thermal multiplier; coherent adjunction identifies the latter with \(V\), with its original unitary frame. The integral is a joint spectral measure identity, so it requires no density of states. Dominance of the compressed shell traces is sufficient; positivity of the separate traces does not order them.

One can use an integrated margin instead of all-threshold dominance. Put \(f(x)=\sinh x\cosh(hx)\), \(h=N/2-t\), and
\[
R_{\le b}=\int_{0<|\omega|\le b}\operatorname{sign}(-\omega)\,
 f(|\omega|)\,d\|P_\Omega(\omega)M\|^2.
\]
Choose an integer \(s>1\) with both earlier/late clocks \(t-s,N-t+s\) valid (including padding). For \(|\omega|=x>b\), \(\cosh(hx)/\cosh((h+s)x)\le 2e^{-sx}\) and \(\sinh x\le e^x/2\). Consequently the complete reflected polarized slope is at most
\[
-2R_{\le b}+e^{-(s-1)b}\left(C_U(t-s)+C_U(N-t+s)\right).
\]
Thus a measured native signed low-gap margin and an ordinary same-source clock envelope suffice together with the spinless electric–magnetic contrast bound. The exponential tail factor is useful only if those two clock readings are controlled on the original current scale.

For a self-adjoint mark \(X\), define \(D_X=\operatorname{Tr}_h(B^N X^2)-\operatorname{Tr}_h(B^a X B^b X)\) at \(a+b=N,\ a,b\ge1\). The sharp inequality
\[
0\le D_X\le \tfrac{ab}{2}\operatorname{Tr}_h(B^{N-2}[B,X]^\dagger[B,X])
\]
follows by symmetrizing each pair of transfer eigenvalues \(x,y\). After division by \((x-y)^2\), \((x^a-y^a)(x^b-y^b)\) is a sum of \(ab\) monomials of degree \(N-2\). Complementary monomials have sum at most \(x^{N-2}+y^{N-2}\) by weighted AM–GM. Equality in the ratio is approached for distinct \(x,y\to x>0\). The bound extends by spectral integration of the pairwise nonnegative inequality, including zero-transfer eigenvalues. A magnetic mark \(M_f\) has the exact kernel decomposition
\[
[B,M_f](u,v)=B(u,v)(M_f(v)-V_{uv}^\dagger M_f(u)V_{uv})+[B(u,v)V_{uv}^\dagger,M_f(u)]V_{uv}
\]
for any unitary identification \(V_{uv}\) between source fibers (distinct from the reverse conjoined mark above). If the identification acts by orthogonal CAR transport, the square of the first bracket is the scalar coefficient-vector mismatch norm squared. The remaining Fock commutator stays in the weighted Hilbert–Schmidt bound. No native bound of either contribution relative to the original propagated current, and no heavy-endpoint sign, follows here.
