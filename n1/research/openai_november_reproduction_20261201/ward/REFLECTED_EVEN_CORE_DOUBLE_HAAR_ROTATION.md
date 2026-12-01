# Full reflected double Ward response of a gauge-even plaquette core

Use the original even temporal period \(N\), link reflection
\(\theta t=1-t\bmod N\), and the positive-time half
\(I=[1,N/2]\). The two kinetic cuts are \(0\to1\) and
\(N/2\to N/2+1\). Use open temporal gauge with retained final holonomy
away from both cuts and outside \(I\). The reflection is the original
coherent order-reversing reflection with the same antiperiodic
ordinary trace. Choose a spatial plaquette \(p\) containing a fixed
edge \(e\), at a positive slice strictly away from both cuts. Let
\[
 P=1-q_p,\qquad \bar P=\Theta P,\qquad V=P J .
\]
For the gauge-even core take \(J=1\). The same calculation allows the
complete oriented native odd mark for \(J\) on the strictly supported
positive slab, including the full disjoint approximate-supercharge
defect. Form the original reflected word in its ordered coherent
convention, written \(\bar P P\,\mathscr J\), with
\(\mathscr J=(\Theta J)J\) (including its native Grassmann reflection
convention). Both cuts are empty. Use the actual positive reflected
norm
\(G=\langle\Theta V\,V\rangle_{\rm AP}>0\) with the unmodified \(Z_N\)
and the same source normalization throughout.

Apply the simultaneous arc Haar derivative \(D_a=D^I_a\) of the
ordered arc identity to edge \(e\). Its endpoint force
\(E_a=w_{-,a}-w_{+,a}\) contains the two original cut steps with
opposite signs. A literal reflected even core has \(\bar P\) on the
opposite half, hence \(D_a\bar P=0\). Neither odd probe, when present,
is replaced by a norm after differentiation. The Haar derivative is
even and does not interchange its ordering with the fermion pins.
For the plaquette trace at the positive slice,
\[
 \sum_{a=1}^3 D_a^2 P=\tfrac34 q_p .
\]
This follows by cyclic rearrangement and the fundamental
generator squared \((I_a/2)^2=-1/4\) also when the edge appears with
inverse orientation.

## Complete second variation, including derivative-on-defect

Write \(M=C D_W\) in the fixed original Grassmann orientation,
\(K\) for the whole original temporal scalar kernel and \(S_s\)
for the magnetic action contribution. Put
\(L_a=D_aS_s-\lambda^T(D_aM)\lambda/2\). Denote by \(H\) the original
nonkinetic factor with the reflected word. Then
\(\sum_a D_a^2H\) is the original integral
\(e^{S_s}\int d\lambda\,e^{-\lambda^TM\lambda/2}\bar P\) times the
following complete integrand:
\[
 \begin{aligned}
  &\tfrac34 q_p\,\mathscr J\\
  &+\sum_a\Big[
       2(D_aP)(D_a\mathscr J)+P D_a^2\mathscr J
      +2L_a(D_aP)\mathscr J+2L_a P D_a\mathscr J\\
  &\hspace{36mm}+(D_aL_a+L_a^2) P\mathscr J\Big].
 \end{aligned}
\]
In particular \(P D_a^2\mathscr J\) is the **complete**
derivative-on-defect term if \(J\) is the improved odd source, not a
derivative of only one transported clover coefficient. All shifts in
a varied clover are differentiated in their actual slots (membership
in \(I\) is not translation invariant at the cuts). \(D_aL_a\)
retains both second action contacts; \(L_a^2\) contains the full
four-gluino term as well as the gauge/fermion cross terms. No division
by the Pfaffian occurs. Integrating this complete term with \(K\) and
the same \(Z_N\) defines \(\mathcal H_2\), signed even for the even
core.

The exact Ward equation is
\[
 \frac{\langle |E|^2\,\Theta V V\rangle}{G}
 =\frac{3}{\beta}
 \left(\frac{\langle q_-\Theta V V\rangle}{G}
       +\frac{\langle q_+\Theta V V\rangle}{G}\right)
  +\frac4{\beta^2}\frac{\mathcal H_2}{G}.                     \tag{1}
\]
Under the actual positive reflection, each of \(q_-\) and \(q_+\)
is a separate central replacement of one of the two empty kinetic
cut steps. For either replacement the opposite cut stays unchanged.
Consequently each quotient is the expectation of the exact
kinetic ratio \(Q_\ell=\ell/\beta+r_\ell\) under that cut's own
original evolved-current probability. This does not assign a
positive probability to the full gauge weight or to \(|E|^2\) in
(1).

## One-sided absorption at the actual reflected source scale

On every kinetic representation,
\[
 1-Q_\ell\le 1-Q_0=1-r_0<4/\beta .
\]
To see monotonicity, \(Q_{\ell+1}-Q_\ell=(\log r_\ell)'\).
The modified Bessel ratio \(r_\ell=I_{\ell+2}/I_{\ell+1}\)
satisfies \(r_\ell'=1-(2\ell+3)r_\ell/\beta-r_\ell^2\), starts with
strictly positive derivative at zero, and at a hypothetical first
zero of \(r_\ell'\), its second derivative equals
\((2\ell+3)r_\ell/\beta^2>0\), ruling out that first crossing.
The recurrence and \(0<r_1<1\) give
\(r_0=(4/\beta+r_1)^{-1}>(1+4/\beta)^{-1}\).
Thus the scalar endpoint contacts have the genuine one-sided
current-relative estimate
\[
 \boxed{\ 
 \frac{\langle |E|^2\,\Theta V V\rangle}{G}
 -\frac6\beta
 \ \ge\
 \frac4{\beta^2}\frac{\mathcal H_2}{G}
 -\frac{24}{\beta^2}.
 \ }
\]
In the other direction \(Q_\ell\) is unbounded; (1) does not give a
two-sided small scalar residual without the actual evolved charge
weights. The exact lower bound applies to the original signed
evolved norm, not the unmarked partition scale; no reconstructed
SUSY is used. It is logarithmic on the running \(\beta=4\log N\),
and still requires control of \(\mathcal H_2\) in sign or size.
This reflected core equation is not the complete odd Ward
trajectory or an \(N^{-2}\) scale gain. No score credit.
