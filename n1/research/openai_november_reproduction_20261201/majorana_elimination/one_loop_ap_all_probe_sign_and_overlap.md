# Monotone AP gauge stiffness at every periodic probe, and its momentum overlap

Use the AP time-summed [mass-and-momentum double difference](one_loop_majorana_gauge_first_ap_shape.md), with \(P=2\pi j\) and spatial frequencies \(\mathbf r=2\pi\mathbf n\). This strengthens the first-two-probe sign test to all \(j\ge1\) and identifies the coefficient in the overlap \(P\to\infty\) at fixed \(z=Nm\) *after* taking the fixed-\(j\) lattice scaling limit. It is the fermionic one-loop Hessian, not a sign result for the integrated Ward functional.

Set \(r=|\mathbf r|\), \(x=r^2+z^2\), \(u=\sqrt x\), \(T=\tanh(u/2)\), \(S=\operatorname{sech}^2(u/2)\). By permutation symmetry the three polarizations agree after summation; average them mode by mode, replacing \(w^2\) by \(r^2/3\). Define
\[
 a(x)=\frac{(x-r^2/3)T}{2x^{3/2}},\qquad
 b(x)=\frac{r^2 S}{12x},\qquad h_P(x)=\frac{P^2}{P^2+4x}.
\]
For \(r=0\) use \(b=0\) and \(a(0)=1/4\). The shape kernel is \(\bar B=-ha-b\) and
\[
 (a+b)'=\frac{x-r^2}{8x^2}\left(S-\frac{2T}{u}\right)
              -\frac{r^2ST}{24x^{3/2}}.
\]
Since \(2T/S=\sinh u>u\) for \(u>0\), the derivative is negative for \(x\ge r^2,\ x>0\). Also \(b'\le0\), \(a>0\), and \(h'<0\), so
\[
 \bar B'=-h(a+b)'-(1-h)b'-h'a>0.
\]
This avoids bounding the two terms in \(\bar B\) independently. By absolute summability at fixed \(P,z\), the stiffness \(\mathcal T_j(z)=-(2T_{\rm adj}/P^2)\sum\Delta_z\bar B\) strictly decreases in \(|z|\) for **every periodic probe \(j\ge1\)**. No large-\(P\) estimate is needed for the sign.

## Two contributions in the high-probe overlap

For fixed \(z\), write
\[
 \Delta_z\bar B= -h_P(x_z)\Delta_z a-\Delta_z b
 + \frac{4z^2P^2a(x_0)}{(P^2+4r^2)(P^2+4r^2+4z^2)}.
\]
For nonzero \(r\), \(|\Delta a|\le z^4/(8r^5)+z^2e^{-r}/(2r^2)\), from \(a'=-(x-r^2)T/(4x^{5/2})+(x-r^2/3)S/(8x^2)\). The \(\Delta b\) tail is exponential; thus the first two terms converge by domination to \(-\sum\Delta_z(a+b)\). The last term must not be taken pointwise under the sum. The zero mode contributes \(O_z(P^{-2})\); at nonzero \(r\), \(a(x_0)=\tanh(r/2)/(3r)\). Replacing it by \(1/(3r)\) costs \(O_z(P^{-2})\) after summation. Replacing \(P^2+4r^2+4z^2\) by \(P^2+4r^2\) costs \(O_z(P^{-2})\) because the positive unperturbed sum remains bounded. The resulting Riemann sum converges to
\[
 \frac{4 z^2}{3(2\pi)^3}\int_{\mathbf R^3}
 \frac{d^3y}{|y|(1+4|y|^2)^2}
 = \frac{z^2}{12\pi^2}.
\]
Indeed the kernel is integrable; the contribution at \(|y|<\varepsilon\) is bounded by \(C\varepsilon^2\) by lattice shell counts, and beyond \(|y|>L\) by \(C/L^2\). Ordinary Riemann convergence applies on the intervening annulus. Consequently,
\[
 \lim_{j\to\infty} P^2\mathcal T_j(z)
 =-2T_{\rm adj}\left[\frac{z^2}{12\pi^2}
             -\sum_{\mathbf n\in\mathbf Z^3}\Delta_z(a+b)\right].
\]
The \(z^2/(12\pi^2)\) term comes from \(r\sim P\), whereas the discrete AP coefficient retains the matched slow modes at \(r=O(1)\). Both terms inside brackets are strictly positive for \(z\ne0\). The continuum threshold evaluated with mass/probe ratio \(z/P\) gives only the former part at this order. Do not identify the sequential limit here with a uniform interacting double-scaling statement.

As a sign/magnitude check, grouping radii at a sup-norm cutoff 80, \(T_{\rm adj}=2\) gives limiting approximations \(-0.0291255,-0.111291,-0.385216,-1.15885\) for \(z=.5,1,2,4\). These are double-arithmetic partial sums, not interval results. \(\Delta b\) admits the derivative bound \(e^{-r}(1/(3r^2)+1/(6r))\); combined with the displayed \(\Delta a\) bound and \(24s^2+2\) points at sup-norm shell \(s\), the algebraic portion of the omitted sum is at most \(13z^4/[8(2\pi)^5\,80^2]\).
