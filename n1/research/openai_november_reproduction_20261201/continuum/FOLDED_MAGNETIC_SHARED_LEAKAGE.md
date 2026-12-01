# A single folded leakage readout for the negative endpoint

Keep the exact positive-gap folding, full common-momentum spectrum,
physical Wilson AP partition, and separately integrated factors of
[the parent endpoint test](FOLDED_SPIN_MAGNETIC_ENDPOINT.md).
Use \(e,b,u=e+b,\Gamma,K,G,g_\pm,w,C\) from that test. Let
\(\Pi_\pm=(1\pm\Gamma)/2\), and denote by \(E=\|e\|_D^2\),
\(B_m=\|b\|_D^2\), and \(M=(u,b)_D=(G+B_m-E)/2\) the totals in
the original folded form. The additional positive readout needed
for the contrast is just
\[
 L=\|\Pi_+e\|_D^2+\|\Pi_-b\|_D^2 .
\]
Its spin labels are **those of the forward positive-gap column**:
in a real diagonal \(\Gamma\) basis the coherent reverse
adjunction is \(v_{sr}=A\overline{v_{rs}}\) with a unitary
\(A=-C_{\rm charge}\Gamma\) anticommuting with \(\Gamma\) in the
source convention. In particular
\(\Pi_\sigma v_{sr}=A\overline{\Pi_{-\sigma}v_{rs}}\).
Thus the reverse column uses electric minus and magnetic plus if
one records its components before folding. Equation (14) of the
[original endpoint source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec52621d5f3b68c565bc20562091d8332c18b6bb/n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/signed/full_spinor_endpoint_margin.md)
is the same spin assignment for the squared residual. Averaging
the same projected-spin labels in both directions would not measure
\(L\). The scalar weight remains the complete folded derivative
weight; zero-gap terms vanish there and need not vanish in \(c_2\).

## Shared-total interval test

The exact polarization identity in the \(\Pi_+\) sector gives
\(2m_+=g_++B_m-L\), with \(m_+=(u_+,b)_D\), and \(m_-=M-m_+\).
Substitute into the folded contrast and the perpendicular norm:
\[
 C=g_-B_m+g_+E-G L,\qquad
 \|b_\perp\|_D^2=B_m-\frac{M^2}{G}
                    -\frac{C^2}{4G g_+g_-}.
 \tag{1}
\]
For the second identity use
\(m_+/g_+=M/G+C/(2Gg_+)\) and
\(m_-/g_-=M/G-C/(2Gg_-)\); their cross terms cancel in the sum of
squared projections. The same contrast is the difference of the
spin-resolved net magnetic/electric populations:
\(C=g_-(\|\Pi_+b\|_D^2-\|\Pi_+e\|_D^2)
-g_+(\|\Pi_-b\|_D^2-\|\Pi_-e\|_D^2)\).

Suppose these original joint totals and \(g_\pm>0\) are available
at the prescribed negative endpoint, along with \(L\le L_{\rm up}\).
Set \(C_0=g_-B_m+g_+E-G L_{\rm up}\). If \(C_0>0\), then a
sufficient signed margin is
\[
 \left(1+\frac{|d-j|}{2g_\sigma}\right)C_0
 >G\sqrt{V_{\rm up}\!
       \left(B_m-\frac{M^2}{G}
                   -\frac{C_0^2}{4Gg_+g_-}\right)} ,
 \tag{2}
\]
where \(V_{\rm up},g_\sigma\) are the parent test's controls.
The radicand is nonnegative for consistent exact data and
consistent upper bounds. This uses the contrast estimate twice,
for its sign and to subtract its necessary share of the magnetic
square budget. It does not subtract independent uncertain numbers
as though they were exact. With intervals one must maximize the RHS
and minimize the LHS over a consistent common enclosure.

If only \(M\) and \(L\) are available, put
\(a_+=(u_+,e)_D/g_+\), \(a_-=(u_-,b)_D/g_-\).
Then \(M-g_+=-g_+a_++g_-a_-\) and
\(C=2g_+g_-(1-a_+-a_-)\). The exact joint variance identity
\[
 G(g_+ a_+^2+g_-a_-^2)
   =(M-g_+)^2+g_+g_-(a_++a_-)^2
\]
and \(g_+a_+^2+g_-a_-^2\le L\) yield the alternative lower bound
\[
 C\ \ge\
 2g_+g_-\left(1-\sqrt{\frac{G L-(M-g_+)^2}{g_+g_-}}\right).
 \tag{3}
\]
It is sharp within that joint norm budget and improves plain
Cauchy–Schwarz using only the same joint cap when the signed
total offset is nonzero. If separate spin budgets are also known,
use the stronger of the two bounds.

## Why shell-summed positive budgets and obvious symmetries cannot give \(L\)

For fixed \(G,g_\pm,B_m,M\), (1) gives the sharp symmetric bound
\[
 |C|\le2\sqrt{Gg_+g_-(B_m-M^2/G)}.
\]
Both ends are attained by vectors \(b\) in the span of \(u_\pm\);
each gives the same total \(E\). For a transfer example with actual
coherent spin reversal, take two CAR modes of equal positive
transfer gap, both at spatial momentum zero and color singlet.
Give their odd annihilation transitions forward spin \(+\) and
\(-\), respectively, in a four-component complex spinor. For real
forward column \(v\) put \(A\bar v\) on the creation transition.
Here one can choose a real gamma-diagonal basis with
\(A\bar A=I,\ A\Gamma=-\Gamma A\); this enforces the Majorana
reverse rule on the operator, not just on an arbitrary array.
The transfer is the positive second quantization of two equal
one-particle eigenvalues less than one. Its occupation-increasing
adjoint transitions have precisely the opposite spins in the
full AP pairing. If the odd states' spatial parity phases are
\(-i,+i\), with parity extended multiplicatively to the two-mode
Fock space, each full spinor operator transforms by \(i\Gamma\)
on the forward and reverse components. The spectator occupation
factors cancel in the normalized trace. Hence \(g_+=g_-\) for
equal forward amplitudes and \(K\) has the same positive value in
all marked transitions.

Choose \(b=\alpha u+\epsilon\Gamma u\) or
\(b=\alpha u-\epsilon\Gamma u\), with \(0<\epsilon<\alpha<1-\epsilon\)
and \(e=u-b\). These descriptions concern the forward components;
for each source the actual reverse spinor is set by the preceding
adjunction, not by imposing the same gamma multiplier on both arcs.
Both experiments have the same \(G\), \(B_m\), \(E\), \(M=\alpha G\),
full current, \(d=j=c_1=0\), and strictly positive \(W=c_2G\)
and determinant \(c_2(1-\alpha)G\). Yet the two values of \(C\)
are \(+\epsilon G^2\) and \(-\epsilon G^2\), with zero spin-orthogonal
residual and opposite Ward numerator signs. This is a finite
transfer obstruction respecting the folding and the cited parity,
not a Wilson-clover gauge field.

Spatial inversion in the original Wilson theory acts by \(i\Gamma\)
on the full source and commutes with the spin projections; it does
not send \(C\) to \(-C\). Fundamental SU(2) charge conjugation is a
proper global color rotation and provides no such sign either.
A spin operation anticommuting with \(\Gamma\) by itself is not
a symmetry at fixed nonzero Wilson scalar term; coherent adjunction
does reverse \(\Gamma\) but exchanges the sign of the gap too.
Thus the still-missing input is the shared-total positive folded
leakage upper at the physical fixed-negative endpoint, or a
separate direct control of \(C\). No actual endpoint sign is claimed.

