# Native filtered complex mass: a precise same-history phase subtraction

On an admitted native overlap history let \(a_i=h_i+m^2(1-h_i)\in[0,1]\) denote the physical \(D_m^\dagger D_m\) eigenvalue per skew singular pair, with \(n\) pairs. Put \(t=\mu^2>0\), \(z(t)^2=(m^2+it)/(1+it)\), choosing the positive-real continuation of the square root. The original \(k=2\) filtered weight \(P_{\mu,2}=\prod_i(a_i^2+t^2)^{1/4}\) equals \((1+t^2)^{n/4}|\operatorname{Pf}(CD_{z(t)})|\). Pair each nonreal eigenvalue of \(D\) with its conjugate by \(\gamma_5\), use real zero and unit endpoint factors separately, and continue the Pfaffian orientation from positive real mass. The continuous phase lift (not principal argument) is
\[
\phi_U(t)=\tfrac12\sum_i[\arctan(t/a_i)-\arctan t],
\]
with \(\arctan(t/0)=\pi/2\). At a massless zero the lift can also be obtained by taking positive real \(m\downarrow0\) at fixed \(t>0\). Charge skew and positivity at real positive mass suffice; no claim about the original sign at negative real \(m\). Differentiation is at the same actual history and \(m\) held fixed. Subtract the explicit smoothly regularized first phase response \(t\partial_t\phi_U(t)\), and add the constant \(\tfrac n2 d(t)\), where \(d(q)=\arctan q-q/(1+q^2)\). The resulting rephase is
\[
\Theta_U(t)=\tfrac12\sum_i d(t/a_i),\qquad
0\le\Theta_U(t)\le\tfrac\pi4 Q_\mu(U),\quad
Q_\mu(U)=\sum_i\frac{\mu^4}{a_i^2+\mu^4}=\partial_{\log\mu}\log P_{\mu,2}.
\]
Indeed \(d'(q)=2q^2/(1+q^2)^2\), and its ratio to the derivative of \(q^2/(1+q^2)\) is \(q\), hence \(d(q)/(q^2/(1+q^2))\) increases to \(\pi/2\). Also \(d(q)\le(2/3)q^3\): the hard sector \(a_i\ge a_*>0\) contributes at most \(n\mu^6/(3a_*^3)\), order \(N^{-2}\) at \(\mu\asymp N^{-1},n=O(N^4)\) and fixed \(a_*\). At \(m=0\) each actual zero pair contributes exactly \(\pi/4\), so none of these bounds hides a zero.

Let \(b(U)\) be a fixed nonnegative mark on the original history and \(Z_{b,\mu}=\int b\,P_{\mu,2}\,d\nu\) with the same positive Wilson–collar measure. When this normalizer is positive, let \(L=\log\lambda>0\), \(R_b=Z_{b,\lambda\mu}/Z_{b,\mu}\). Pointwise monotonicity of \(Q_\mu\) gives \(\mathbb E_{b,\mu}[e^{LQ_\mu}]\le R_b\). Thus using \(e^{LQ}-1\ge L^2Q^2/2\), the phase attenuation of the explicitly rephased Pfaffian has
\[
1-\Re\mathbb E_{b,\mu}e^{i\Theta_U}
 \le \frac{\pi^2}{16L^2}(R_b-1).
\]
For a frozen-in-scale real signed literal mark \(J\), apply the same result with \(b=|J|\): the absolute difference between \(\int J P_{\mu,2}\) and its rephased real part \(\int J P_{\mu,2}\cos\Theta_U\) is at most \(Z_{|J|,\mu}\pi^2(R_{|J|}-1)/(16L^2)\). The complex error without taking real part is at most \(Z_{|J|,\mu}(\pi/(4L))(R_{|J|}-1)\), by \(e^{LQ}-1\ge LQ\). The native marks are not retuned at the comparison complex or real mass. These estimates never divide by the possibly cancelling signed integral. A small true positive filtered pressure excess would control the rephased comparison; the octave pressure excess, original un-rephased complex Pfaffian phase cancellation, signed Ward denominator and actual source matching are not proved. No gate or score credit.

The residual phase has the same local control mechanism as the octave. As a function of \(s=\sqrt a\), put \(q=(\mu/s)^2\), \(g_\mu(s)=d(q)\). Direct differentiation gives \(|g_\mu'(s)|/[q^2/(1+q^2)]=(4/\mu)q^{3/2}/(1+q^2)\le4/\mu\), and \(g_\mu'(0)=0\). The weighted native Wilson sign resolvent thus bounds the local phase variation by \(C\mu^{-1}\operatorname{Tr}(W_e\mu^4/(|D_m|^4+\mu^4))\); summing gives \(C Q_\mu/\mu\). This estimate is for the explicit rephased residual, not for an unrephased replacement.
