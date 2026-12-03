# A regular heavy Wilson curvature insertion has an AP secular term

This calculation isolates an obstruction to proving a relative bound for the full signed mixed Ward contrast by *pointwise small curvature and regular kernel locality alone*. The obstruction is in the actual zero-spatial-momentum Wilson propagator, not a sign counterexample for the mixed Ward mark.

## Actual homogeneous Wilson background

Use heavy mass \(m=-1/2\), unit temporal and third-spatial links, and uniform fundamental links whose adjoint rotations are \(R_1=e^{\epsilon L_1},R_2=e^{\epsilon L_2}\), where \(L_i v=e_i\times v\). The only nontrivial plaquette orientation is 12, with adjoint chord \(\epsilon^2\|[L_1,L_2]\|+O(\epsilon^3)\). For sufficiently small \(\epsilon\) the exact bad-site projection is zero. This is an admissible torus field for every \(N\).

At zero spatial momentum let \(z\) be the temporal shift symbol, so \(z^N=-1\) on the AP mesh. Write \(a=1/2\), \(a_\epsilon=a+\sum_{j=1,2}(1-\cosh \epsilon L_j)\), and \(V_\epsilon=\sum_{j=1,2}\gamma_j\sinh\epsilon L_j\). In the \(\gamma_0\) eigenspaces the diagonal blocks of the Wilson matrix are \(a_\epsilon-z^{-1}\) and \(a_\epsilon-z\). The spatial vector is entirely off-diagonal. The exact negative-spin Schur complement is
\[
\mathcal S_-(z)=a_\epsilon-z-(V_\epsilon)_{-+}(a_\epsilon-z^{-1})^{-1}(V_\epsilon)_{+-}.
\]
The relevant inverse is \(\mathcal S_-^{-1}\). It is the original regular Wilson inverse here, not a guessed positive-square phase.

At order \(\epsilon^2\), \(V^2=(L_1^2+L_2^2)+C\), where \(C=\gamma_1\gamma_2[L_1,L_2]=\gamma_1\gamma_2 L_3\). The \(a_\epsilon-a\) term is spin scalar. Hence the pure spatial spin component at coefficient \(\epsilon^2\) in \(\mathcal S_-^{-1}\) is exactly
\[
\frac{C}{(a-z)^2(a-z^{-1})}.
\]
In particular it is not only a simple change of residue. The same Schur near \(z=a\) is
\[
(a-z)I+\epsilon^2[(L_1^2+L_2^2)/6+(2/3)C]+O(\epsilon^4+\epsilon^2|z-a|).
\]
The six root shifts of order \(\epsilon^2\) are \(1/2,-5/6,-1/3\), each twice: \(L_3\) has eigenvalues \(i m\), \(m=-1,0,1\); \(L_1^2+L_2^2=-2I-L_3^2\); and \(\gamma_1\gamma_2\) has eigenvalues \(\pm i\) on the two-dimensional negative-spin subspace. Thus in particular the radius of the propagation mode is affected at order plaque chord. The Laurent calculation below does not depend on isolating any of these poles.

## Exact both-AP-arc calculation

Put \(A=(1-a^2)^{-1}\), \(B=a^2 A^2\). On \(|z|=1\) let \(h(z)=(a-z)^{-2}(a-z^{-1})^{-1}\). The expansions
\[
(a-z)^{-2}=\sum_{k\ge0}(k+1)a^k z^{-k-2},\qquad
(a-z^{-1})^{-1}=-\sum_{\ell\ge0}a^\ell z^{\ell+1}
\]
are absolutely convergent. The resulting Laurent coefficients are
\[
 [z^{-t}]h=-a^{t-1}(At+B)\quad(t\ge1),\qquad
 [z^j]h=-a^{j+1}A^2\quad(j\ge0).
\]
At \(1\le t<N\), the AP coefficient is the sum \(\sum_{k\in\mathbb Z}(-1)^k[z^{-t+kN}]h\). Summing both geometric progressions and dividing by the nonzero exact AP free coefficient \(-a^{t-1}/(1+a^N)\) gives
\[
 \frac{h^{\rm AP}_{-t}}{((a-z)^{-1})^{\rm AP}_{-t}}
 = At+B -\frac{AN a^N}{1+a^N}-A^2 a^{N-2t+2}.
\]
This includes the backward arc and agrees with direct exact multiplication in the ring \(z^N=-1\) for all 3,318 pairs \(4\le N\le82,\ 1\le t<N\), checked modulo \(10^9+7\) with all denominators invertible. Direct multiplication uses the coefficient vectors of \((a-z)^{-1}=-\sum_{k=0}^{N-1}a^k z^{-k-1}/(1+a^N)\) and its inverse-shift counterpart.

At the physical \(t=N/3\) the last two terms are exponentially small. The infinite-time centered slope ratio of the spin coefficient to the free centered slope is
\[
At+B+A(a+a^{-1})/(a-a^{-1})=\frac43t-\frac{16}{9},\qquad t\ge2.
\]
Indeed take the same centered difference of \(-a^{t-1}(At+B)\) and of \(-a^{t-1}\). The finite AP expression differs by \(O(Na^N+a^{N-2t})\) at \(t=N/3\), uniformly in admitted cutoffs.

## Consequence and limitation

There is no uniform \(O(\epsilon^2)\) relative estimate for even this selected regular Wilson spin kernel, or its centered slope, based just on one small curvature insertion plus localization. The exact second variation grows as \(t\) in free propagation units. Any putative bound with constant independent of \(N\) fails already by taking \(\epsilon\to0\) at every fixed lattice and then increasing \(N\). This identifies a genuine accumulation mechanism inside an actual regular history. A multiscale comparison that tracks the dressed propagation scale, rather than opening one curvature insertion against an absolute kernel envelope, is needed unless the physical marked pairing eliminates that mechanism.

The fixed exterior has no electric source and the explicit Clifford component is a purely spatial bivector. Thus mixed \(E/B\) source selection can annihilate it here. This does not rule out a uniform current-relative estimate from cancellations in the physical mixed spin traces, or an estimate in the signed ensemble. It is also not a score or a claim about the determinant orientation.

[Exact integer replay](check_heavy_native_ap_secular_curvature.mjs): 689 coefficients on the admitted periods 36–72 reproduce the finite AP formula.
