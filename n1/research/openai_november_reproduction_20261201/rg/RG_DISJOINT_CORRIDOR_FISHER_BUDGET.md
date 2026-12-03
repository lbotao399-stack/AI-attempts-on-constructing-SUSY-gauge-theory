# Quadratic geometric matching budget along native loop corridors

Pick link-disjoint simple loops \(\gamma_i\) of lengths \(\ell_i\) on retained block shells. Along each prefix flow use the rotations in [the native loop Hessian](RG_NATIVE_AMBIENT_CLASS_ANGLE_BOUND.md) to shift its holonomy by angle \(\theta_i\). The flows are Haar preserving and commute because their variables are disjoint (neighboring Wilson plaquettes may still interact). On the original positive sea at gap parameter \(d\), the summed divergence-free generator \(X\) has
\[
\mathbb E[(X\log \mu)^2]=-\mathbb E X^2\log\mu
\le C[\beta+\log(2+d^{-1})+(Vd^2)^{-1}]\sum_i\theta_i^2/\ell_i.
\]
The equality is Haar integration by parts; it holds also conditional on frozen exterior links. Along a prefix orbit the linkwise left generators are fixed at their original transported values, so the fixed-angle Wilson/Pfaffian Hessian estimate applies to their sum. The Wilson action bound uses finite local incidence; the log-Pfaffian bound uses the squared massive Green convolution and the common sum of squared link angles, rather than independent corridor assumptions.

The square-root norm of the change of law is at most one half of the square root of this Fisher energy, by integrating the derivative along the Haar-preserving path; the pullback keeps that derivative norm fixed. Common retained history pushforward contracts Hellinger. With order-one many disjoint shifts on each dyadic scale and bounded angles the squared cost is \(O(\beta/\ell_0)\) in the weak-coupling regime, uniformly in depth. If \(\theta_i=b_i\sqrt{\ell_i/\beta}\), the scale budget is \(\sum b_i^2\), rather than the sum of absolute angle costs.

For the same transported *signed* density \(w\) and source \(F\), define \(R_\mu=\mathbb E_\mu wF/\mathbb E_\mu w\). The new ratio differs by
\((\mathbb E_\nu-\mathbb E_\mu)[w(F-R_\mu)]/\mathbb E_\nu w\).
Cauchy against the square-root change of law requires its true signed denominator and both complete centered \(L^2\) marks. This proves a geometric budget for the actual native positive sea, not that a proposed auxiliary or critical RG trajectory differs solely by these shifts or has the required signed-current control.
