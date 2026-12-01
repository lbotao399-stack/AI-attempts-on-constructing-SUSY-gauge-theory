# Native Ward force against fourth-order magnetic tests

Keep the two signed integrated histories, clocks \(t\pm1\), full unfiltered slope coefficients, and the literal spatial magnetic polynomial of [finite-range magnetic Ward](../majorana_elimination/finite_range_magnetic_ward.md).

**Original separated clocks.** Insert the polynomial only in the magnetic coefficient vectors on the reader slice. In the exact joined-clover divergence decomposition the varied spatial Wilson-force link on the other end belongs to the force slice; a varied temporal link cannot occur in the purely spatial magnetic reader. Thus the derivative of the reader's filter under this specific force substitution is zero at both original clocks, independently of spatial filter degree. The bare transported gluino pin also has zero contracted gauge derivative. These statements do not remove derivatives of other coincident sources in a different Ward contact. The signed Haar substitution retains the native seam and Grassmann order. The Fierz splitting still uses the **force pin's** endpoint weights: a filter on the distant magnetic reader does not equalize them. The unequal-endpoint vector and scalar Wilson terms keep their first differences. The reconstruction error for both magnetic rows applies to their original joint functional, not to each new force summand separately. Difference counting plus \(\beta^{-1}\) from Haar integration does not bound the magnitude or sign of the resulting mixed expectation relative to the interacting Wronskian.

**Coincident spatial reader.** Write \(L=B_m-(1+m)I=\frac12\sum_\ell B_\ell^*B_\ell\), \(B_\ell v=R_\ell v_y-v_x\), \(R_\ell=\operatorname{Ad}_{U_\ell}\) on the positive spatial link \(\ell=(x,y)\). Under \(R_\ell(s)=e^{sA_\ell}R_\ell\), \(A_\ell^*=-A_\ell\), the compact derivative satisfies
\[
 \langle u,D_\ell L v\rangle=-\tfrac12\left[
  \langle u_x,A_\ell B_\ell v\rangle-\langle B_\ell u,A_\ell v_x\rangle\right].
\]
Its diagonal is unchanged. It factors through one actual spatial covariant difference per term. For the clover vector \(H\) the complete derivative is
\[
 D_\ell(f(L)H)=f(L)D_\ell H+
 \sum_{j\ge2}a_j\sum_{r=0}^{j-1}L^r(D_\ell L)L^{j-1-r}H .
\]
The first term retains the literal clover derivative; the sum marks all traversals of the varied link. Between two eigenspaces it has multiplier \(f^{[1]}(\lambda,\mu)=(f(\lambda)-f(\mu))/(\lambda-\mu)\) on \(P_\lambda(D_\ell L)P_\mu\), with diagonal multiplier \(f'(\lambda)\).

Let \(P_a=\mathbf1_{[0,a]}(L)\), \(D=\sum_\ell D_\ell\), \(\max_\ell\|A_\ell\|\le1\). By Cauchy–Schwarz, \(\sum_\ell\|u_x\|^2=3\|u\|^2\) (positive spatial links) and \(\sum_\ell\|B_\ell P_a u\|^2\le2a\|u\|^2\),
\[
 \|P_a(DL)P_b\|\le\sqrt{3/2}(\sqrt a+\sqrt b),
\quad
 \|P_a D[f(L)]P_b\|
 \le\sqrt{3/2}(\sqrt a+\sqrt b)\sum_{j\ge2}|a_j|
                         \sum_{r=0}^{j-1}a^r b^{j-1-r}.
\]
Thus the fixed-degree differentiated **low–low** block is \(O_f(a^{3/2})\) when \(b=a\), not the undifferentiated \(O_f(a^2)\). This is a native spatial operator norm, not yet a bound on an interacting thermal correlation; the constant need not stay bounded as degree increases.

There is no general small low-window factor for **low–high** contacts. At flat links, testing between constant momentum zero and plane wave \(k\), choose color vectors \(c,d\) with \(\langle c,A_\ell d\rangle\ne0\). A variation on the origin \(i\)-link gives
\[
 -\frac{e^{ik_i}-1}{2V}\langle c,A_\ell d\rangle
 \frac{f(\lambda(k))}{\lambda(k)},\qquad
 \lambda(k)=\sum_j(1-\cos k_j).
\]
This need not vanish when one operand lies in the exact kernel of \(L\). A coherent spatial variation has no \(V^{-1}\) saving: complexify \(A_{x,i}=e^{-ik\cdot x}A\) to evaluate the Fourier amplitude, then split into two real bounded cosine and sine variations. The complex amplitude is \(V\) times the single-link one, so at least one real variation has modulus at least half the coherent modulus. This is a symbol-level structural obstruction, not a counterexample to the interacting Ward sign. The same formula also makes the \(a^{3/2}\) low–low bound sharp for a filter with \(a_2\ne0\): take \(k=(2\pi/N)e_i\), \(a=\lambda(k)\), and use the bounded coherent variation. Both states lie in \(P_a\); \(|e^{ik_i}-1|=\sqrt{2a}\) and \(|f(a)/a|=(|a_2|+o(1))a\). Thus at least one bounded real variation has low–low norm bounded below by a positive constant times \(a^{3/2}\) along this sequence.

Finally, a pure site gauge variation \(A_\ell=\Theta_x-R_\ell\Theta_yR_\ell^*\) gives \(D_\Theta L=[\Theta,L]\) and \(D_\Theta f(L)=[\Theta,f(L)]\). Since the clover itself satisfies \(D_\Theta H=\Theta H\), the two terms combine to \(D_\Theta(f(L)H)=\Theta f(L)H\). This checks the orientation of the two contributions; the fermionic force contraction does not generically impose a pure site gauge variation.
