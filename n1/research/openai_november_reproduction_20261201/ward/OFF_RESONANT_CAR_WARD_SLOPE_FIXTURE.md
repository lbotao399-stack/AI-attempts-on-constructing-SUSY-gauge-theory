# Off-resonant CAR pin response at the Ward time-difference scale

In a positive finite AP CAR model, the complete off-resonant response,
**including** the literal symmetric mark contacts on both marked slots,
can contribute at order \(N^{-1}\) to the normalized Ward slope. Two
readers give opposite values with identical vacuum, current diagonal,
Wronskian and mixed base data. This is an obstruction to an inference
from transfer structure and CAR alone, not a counterexample in the
integrated Wilson–Majorana model.

Take \(6\mid N,\ t=N/3,\ q=(1-1/N,1-2/N,1/2)\), with three complex
canonical modes. Let
\[
 X=\Gamma(\operatorname{diag}(q)),\quad
 h=2I-(E_{13}+E_{31}),\quad H=\operatorname{tr}h-d\Gamma(h),
 \quad L_m=X^{1/2}e^{mH/2},\quad X_m=L_mL_m^\dagger .
\]
Here \(h\) is strictly positive with eigenvalues \(1,2,3\); \(H\)
is exactly a positive hole-number operator of bounded norm, not a
signed scalar perturbation. The trace denominator is the actual
\(Z_m=\operatorname{Tr}X_m^N\). Use odd real pins
\(\gamma_i=a_i+a_i^\dagger\) with marked slot
\(S_{A,m}=L_m A L_m^\dagger\). For the separated two-mark word read
\[
 G_m(A,B;u)=Z_m^{-1}\operatorname{Tr}
       (X_m^{N-u-1}S_{A,m} X_m^{u-1}S_{B,m}),\qquad
 D_m(A,B)=[G_m(A,B;t+1)-G_m(A,B;t-1)]/2.
\]
This retains both AP orientations; there is no midpoint or absolute
replacement of \(Z_m\). The marked contacts at zero are exactly
\(S'_{A,0}=X^{1/2}\{H,A\}X^{1/2}/2\); the pins themselves are fixed.

Use \(c_i(m)=G_m(\gamma_i,\gamma_i;t)\) and
\(d_i(m)=D_m(\gamma_i,\gamma_i)\), \(i=1,2\). In the two experiments set
\[
 \tau^{(\pm)}(m)=
    \big(D_m(\gamma_1,\gamma_1\pm\gamma_3),\,d_2(m)\big),\quad
 P^{(\pm)}=\det(\tau^{(\pm)},d),\quad W=\det(c,d).
\]
At \(m=0\) all distinct pin pairings vanish; a pin flips exactly its
own label. The two experiments have identical current diagonal norms,
reader diagonal norms, and mixed readings at each time lag. In
particular \(\tau^{(+)}(0)=\tau^{(-)}(0)=d(0)\), so both numerators
are exactly zero. Including the third pin as notation let
\[
 c_j(u)=G_0(\gamma_j,\gamma_j;u)=
       \frac{q_j^u+q_j^{N-u}}{1+q_j^N},\quad
 d_j=[c_j(t+1)-c_j(t-1)]/2\qquad(j=1,2,3).
\]
The ratio \(d_j/c_j(t)=-\sinh(a_j)\tanh((N-2t)a_j/2)\) with
\(a_j=-\log q_j>0\) is strictly decreasing in \(a_j\).
Thus \(W(0)<0\) (reverse the two rows if a positive W convention is
preferred), and \(W(0)=\Theta(N^{-1})\) in modulus.

## Transport calculation

The transfer-diagonal portion of \(H\) makes exactly zero contribution
to the mixed derivative \(D'_0(\gamma_1,\gamma_3)\): none of its
unmarked or marked pieces changes the distinct net flip labels, and
the base mixed reading multiplying \(Z'_0\) vanishes. All off-diagonal
entries come from \(d\Gamma(E_{13}+E_{31})\), at transfer log-gap of
absolute value \(\log(q_1/q_3)>0\). They all belong to the high scalar
band for \(2\Lambda<\log(q_1/q_3)\).
The complete high-scalar transport identity with contacts gives the
effective relative mark \([B,A]\), where
\[
 B=k\,d\Gamma(E_{13}-E_{31}),\qquad
 k=\frac{q_1+q_3}{2(q_1-q_3)}.
\]
To see this, a transfer transition replacing mode 3 by mode 1 has
spectral ratio \(q_1/q_3\); any spectator occupation contributes a
common factor. The exact odd multiplier in the transported contact
is \(\frac12\coth(\xi/2)\). Thus the CAR yield
\([B,\gamma_1]=-k\gamma_3\) and
\([B,\gamma_3]=k\gamma_1\). After including both marked slots one gets
\[
 G'_0(\gamma_1,\gamma_3;u)=k[c_1(u)-c_3(u)],\quad
 D'_0(\gamma_1,\gamma_3)=k(d_1-d_3),
 \qquad
 \left.\left(\frac{2P^{(\pm)}}{W}\right)'\right|_0
   =\pm\frac{2k(d_1-d_3)d_2}{W(0)} .
\]
Deleting either symmetric contact, or omitting the hard component
from the reader before taking the derivative, would not yield this
identity for the original word.

The hard component itself has \(c_3(t)=O(2^{-N/3})\) at the
original separated lag, and the same is true at either neighboring
lag. Thus the separated reflected diagonal and the base mixed
readout cannot distinguish the two reader signs (nor detect an
appreciable diagonal error if the hard component is discarded).
Nevertheless the unshifted mixed derivative has
\(G'_0(\gamma_1,\gamma_3;t)\to (3/2)\lim_{N	o\infty}c_1(t)\ne0\).
This distinguishes the propagating high-band tail from the
unheated virtual transition in the mass contact; only the latter
has to be controlled here.

Specifically let
\(C_j=(e^{-j/3}+e^{-2j/3})/(1+e^{-j})\) and
\(D_j=j(e^{-2j/3}-e^{-j/3})/(1+e^{-j})\) for \(j=1,2\).
Then \(c_j(t)\to C_j\), \(Nd_j\to D_j\), \(Nd_3\to0\), and
\(NW(0)\to C_1D_2-C_2D_1<0\).
Since \(k\to3/2\), the two signs give opposite nonzero limits for
\(N(2P/W)'(0)\). Current diagonal thermal squares are \(O(1)\);
multiplying every pin by a common positive \(\beta^{-1/2}\) makes
them \(O(\beta^{-1})\) and leaves the displayed ratio unchanged.
The obstruction survives an actual Wronskian at its physical
current-square × clock scale. It concerns the derivative of the
readout, not a nonzero value of the readout at this tuned finite
fixture. It neither disproves a Wilson-specific signed cancellation
nor replaces the missing interacting contact alignment estimate.
