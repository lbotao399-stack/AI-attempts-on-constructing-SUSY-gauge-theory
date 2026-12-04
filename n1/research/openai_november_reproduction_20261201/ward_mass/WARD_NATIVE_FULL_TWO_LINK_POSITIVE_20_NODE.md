# Positive 20-node replay of the full flat-exterior native Ward conditional

On the original heavy \(N=36\) AP two-link fiber, each fixed-exterior clover source is linear in its own active link's vector part. In particular the complete raw mark vanishes identically at \(s_i=\pm1\), using its undivided Pfaffian cofactor definition. The angular-averaged mark has the known form \(s_0s_1G(s_0^2,s_1^2)\), of degree at most four in each squared scalar (see WARD_NATIVE_FULL_TWO_LINK_INTEGRAL). Set \(x_i=s_i^2\). The endpoint vanishing is an identity in the *other* coordinate, so \(G=(1-x_0)(1-x_1)H\) and \(\deg_{x_i}H\le3\).

For each link, fold the odd scalar measure to \(x\in(0,1)\). After absorbing the endpoint factor, the positive measure is
\[
 \frac{2e^{-\lambda}}{\pi}\sinh(\lambda\sqrt x)(1-x)^{3/2}\,dx,\qquad \lambda=6\beta.
\]
Its first four moments are \(t_j=M_j-M_{j+1}\) from the original exact \(M_0,\ldots,M_4\). The two-node Gaussian polynomial is \(X^2+aX+b\),
\[
 d=t_0t_2-t_1^2,\quad a=(t_1t_2-t_0t_3)/d,\qquad b=(t_1t_3-t_2^2)/d.
\]
The original angular average in \(u\) is degree at most nine, so the standard positive five-node Legendre rule for \(du/2\) is exact. The four radial pairs times five angles give 20 native mark calls (plus two separate old point regression calls in the standalone replay); there is no change to the exact scalar Wilson partition.

**Executed replay.** The new quadrature runs the complete native stencil on every new node, verifies positive interval pivots in the solves and positive interior radial roots/weights, and uses outward fixed-point arithmetic with scale \(10^{72}\). The radial scalar nodes are approximately \(0.9399442973203393,0.9817753105044239\). The raw intervals reproduce \(P\in[-10244410365,-10244410363]10^{-72}\) and \(\widehat\delta\in[10657459501,10657459503]10^{-72}\) in \(p(\mathrm{flat})^2\) units. After division by the same squared positive scalar partition they give \(P\in[-1.0410495412,-1.0410495409]\,10^{-50}\) and \(\widehat\delta\in[1.0830241007,1.0830241010]\,10^{-50}\). The distinct quadrature is a reproducible reduction from 225 to 20 stencil evaluations for the same observable; both quadratures share the native stencil implementation. No timing factor is assumed. Generic exteriors do not admit the common-rotation reduction, so this is not a general 20-call claim or a score increment.
