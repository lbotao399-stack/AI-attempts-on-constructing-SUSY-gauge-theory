# Local separator data do not determine the coherent Ward sign

A finite positive AP transfer obstruction, not a Wilson endpoint sign.
Use the conventions of the original two-sector Ward algebra:
\(D f=[f(t+1)-f(t-1)]/2\), \(b_\sigma=D C_\sigma/C_\sigma\),
\(r_\sigma=D Q_\sigma/C_\sigma\), where \(C_\sigma\) is the complete
current diagonal and \(Q_\sigma\) its real mixed electric row. Then
\[
 p=2C_+C_-(b_-r_+-b_+r_-),\qquad
 \delta=-2C_+C_-(r_++r_-),\qquad
 W=-2C_+C_-(b_++b_-).
\]
Each product multiplies independently normalized readings, not
two quantities in a single gauge history.

For clarity, this is the complete signed two-history wedge of
[the paired ratio certificate](../continuum/JOINT_SIGNED_WARD_RATIO_CERTIFICATE.md)
in sector coordinates: \(c_1=C_- - C_+\), \(c_2=C_-+C_+\),
\(s_1=Dc_2\), \(s_2=Dc_1\), and the gamma-swapped electric readout
\(\tau_2=DQ_- - DQ_+\), \(\tau_1=DQ_- + DQ_+\).
These substitutions give the two displayed wedges with no cross-clock
averaging. The known current quantity is \(W=c_1Dc_1-c_2Dc_2\).


Take \(6\mid N\), \(t=N/3\), \(V_s=N^3\). On the spatial torus
let \(S\) translate by one in direction one and let \(J\) multiply by
\((-1)^{x_1}\). Let \(P_0,P_\pi\) project onto the constant and the
first-direction staggered profiles. Take two independent color-singlet
CAR species indexed by output sector \(\sigma\). Their one-particle
transfer is \(q_\sigma=1-j_\sigma/N\) on \(P_0+P_\pi\), where
\(j_+=1,j_-=2\), and \(q_h=1/2\) otherwise. Second quantization
gives an even strictly positive Fock transfer. For the local CAR pins
\(X_{\sigma,x}\), normalization by its actual AP partition gives the
two-point matrix
\[
 G_\sigma(u)=g_h(u)I+[g_\sigma(u)-g_h(u)](P_0+P_\pi),\qquad
 g_q(u)=\frac{q^u+q^{N-u}}{1+q^N}.
\]
In the trace for one momentum the pin flips that mode's occupation;
all spectators cancel. This retains both AP arcs at all three clocks.
The full current is fixed in the following two experiments. Split it
into the fixed-range electric reader and complement
\[
 E_+^{(\pm)}=M_\pm X_+,\quad
 M_\pm=\tfrac12 I\pm\tfrac14(S+S^{-1}),\quad
 E_-=\tfrac12 X_-,\quad B_\sigma=X_\sigma-E_\sigma.
\]
The identity \(2Q_\sigma=C_\sigma+E_\sigma^{\rm norm}-B_\sigma^{\rm norm}\)
holds exactly for the complete lagged squared norms. This realizes
the positive AP sector/readout algebra and local source maps, not
the literal Wilson clover and chromoelectric field.

We have \(JG_\sigma J=G_\sigma\) and \(JM_+J=M_-\). Every row
matrix (current, electric, magnetic, mixed) of one experiment is
therefore conjugated by \(J\) to the corresponding one of the other.
Its site-matched diagonal at every site and time lag is identical,
as are its centered differences, spatially averaged diagonals,
singular values and ranks. The full-current matrices are already
identical. At each fixed displacement the difference for \(t,t\pm1\)
is at most \(C/V_s+C2^{-N/3}\): the soft terms have just two momentum
projectors per species, with entries bounded by \(1/V_s\), and the
hard terms have the indicated exponential operator norm. The hard
part is retained, not dropped.

At the designated coherent profile \(P_0\), \(C_\sigma=g_\sigma(t)\).
The electric weights are \(\kappa_+^{(+)}=1,\ \kappa_+^{(-)}=0\)
and \(\kappa_-=1/2\), hence \(r_\sigma=\kappa_\sigma b_\sigma\).
For \(q=e^{-a}\), \(b=-\sinh(a)\tanh((N-2t)a/2)<0\).
It follows that \(W>0\) is identical and both determinants are
positive, while
\[
 p^{(+)}=C_+C_-b_+b_->0,\qquad
 p^{(-)}=-C_+C_-b_+b_-<0 .
\]
All these margins are \(\Theta(N^{-1})\): \(C_\sigma\) has a
strictly positive limit and
\(Nb_\sigma\to-j_\sigma\tanh(j_\sigma/6)\).
Thus even the sign at the centered Ward scale is not determined
by local diagonal bounds, low soft rank, the full current, or
a regular determinant.

A separator argument requires additional mode-resolved data.
For any saturated rectangular offblock \(L_{AB}\) with
\(\|L_{AB}\|\le 1\) and actual coherent side vectors \(f_p,g_p\),
\[
 |f_p^*L_{AB}g_p|
 \le\|P_{\operatorname{ran}L_{AB}} f_p\|\,
      \|P_{\operatorname{ran}L_{AB}^*}g_p\|.
\]
A full orthonormal Fourier frame with bounded source column matrices
bounds the *sum* of these squared leverages by the rank times the
respective column norm squared. It does not bound either leverage at
\(p=0\); either concentrated projector illustrates the missing
estimate. A true pointwise bound on both cofactor range leverages
would control the magnitude of the offblock contribution (but not
give a signed floor without further information). Nothing here
extrapolates a fixed-negative-mass reference or changes the score.

