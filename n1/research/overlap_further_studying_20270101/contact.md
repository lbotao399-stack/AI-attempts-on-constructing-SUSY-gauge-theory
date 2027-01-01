# The collapsed one-instanton profile as a distribution

Use [Quantum-BPS-Ring §10](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/10-instanton-measure.md) with the physical factor 9, collective vector and Berezin order there. Strip off $\mathcal N\Lambda^6$. We work on the collective half-space with $z=x_0$ the center relative to the insertion at zero and $\rho>0$ the size. Distributions at its boundary are defined by testing on the **closed** half-space, or equivalently by zero extension to negative sizes. The delta at the boundary has mass one.

## 1. Size law at finite separation

For a unit vector $e$ and separation $r>0$ put
\[
 P_r(z,\rho)=
 \frac{9\rho^9r^2}{(|z|^2+\rho^2)^4(|z-re|^2+\rho^2)^4}.
\]
The mass is $\pi^2/10$. Under the normalized law the following variables are independent in a Feynman parameter representation:
\[
 \alpha\sim {\rm Beta}(3,3),\qquad u\sim {\rm Beta}(5,1),
 \qquad \frac{\rho^2}{r^2}=\alpha(1-\alpha)\frac{u}{1-u}.
\]
Indeed, set $a=\alpha(1-\alpha)$. After center integration the density is proportional to $a^3r^2\rho^9(\rho^2+ar^2)^{-6}$. Substitute $u=\rho^2/(\rho^2+ar^2)$ to get a constant times $a^2u^4$. Given these parameters, $z$ is a convex combination of the two centers plus $\sqrt{\rho^2+ar^2}$ times an independent vector with density proportional to $(1+|v|^2)^{-8}$.

In particular the fraction retained between two sharp faces is $F(R/r)-F(\varepsilon/r)$ where
\[
 F(t)=30\int_0^1 a^2\left(\frac{t^2}{t^2+a}\right)^5\,d\alpha .
\]
As $t\downarrow0$, $F(t)\sim 5t^6$. Use symmetry, substitute $\alpha=t^2s$ on the first half and dominate the scaled integrand by $60s^2(1+s/2)^{-5}$. The coefficient is $60B(3,2)=5$. As $t\to\infty$, $1-F(t)=15/(14t^2)+O(t^{-4})$, by uniform expansion and $\mathbb E a=3/14$. Thus discarding the small-size region before taking the coincident limit can remove the entire separated coefficient.

For $-6<\Re p<2$ the Mellin moments are
\[
 \mathbb E(\rho/r)^p=
 \frac{B(3+p/2,3+p/2)}{B(3,3)}
 \frac{B(5+p/2,1-p/2)}{B(5,1)} .
\]
For example $\mathbb E\log(\rho/r)=31/120$ by logarithmic differentiation, using the harmonic sums at integers. The first moment and the conditional center law imply $\mathbb E(|z|+\rho)\le Cr$. Consequently for any bounded Lipschitz test $\phi$,
\[
 \left|\int P_r\phi-\frac{\pi^2}{10}\phi(0,0)\right|
                 \le C r\,\mathrm{Lip}(\phi).               \tag{1}
\]

## 2. Size and spatial flux in one box

Let $J=(J_z,J_\rho)$ be the current obtained by integrating the collective vector times $x_2$ against $\rho\,dU\,d^2\xi\,d^2\eta$ in the order of §10. In the interior $\operatorname{div}J=0$ by the divergence identity, $Q_L x_2=0$, and integration over the compact orientation and odd variables. Its size component is
\[
 J_\rho=-\frac12\frac{\rho^8}{(|z|^2+\rho^2)^6}.
\]
Moreover $|J_z|\le C\rho^7|z|/(|z|^2+\rho^2)^6$ since $Q_L z$ supplies one $\xi$ and one of the two remaining $\chi$ factors must supply $z\eta$. These components are locally integrable even at the vertex, being bounded by a constant times $(|z|^2+\rho^2)^{-2}$ in five dimensions.

For a center ball of radius $L$, the positive-direction size flux at $\rho$ is
\[
 B_L(\rho)=-\frac{\pi^2}{40}G\left(\frac{L^2}{L^2+\rho^2}\right),
 \qquad G(v)=10v^2-20v^3+15v^4-4v^5 .
\]
Substitute $v=|z|^2/(|z|^2+\rho^2)$ in the radial integral. The normalized derivative is $20v(1-v)^3$. The outward spatial flux from $\varepsilon$ to $R$ is exactly $B_L(\varepsilon)-B_L(R)$ by divergence in the finite cylinder. In particular for $\varepsilon\ll L\ll R$ it tends to $-\pi^2/40$. Sending $L$ to infinity at both fixed sizes instead gives zero spatial flux, consistently with the cancellation in §10. Dropping one face without specifying the order of limits changes the answer.

## 3. Contact with a common test

Let $\widetilde J$ be the zero extension. Integrate by parts first at $\rho\ge\varepsilon$ with a compact smooth test, then set $z=\varepsilon y$ on the lower face. The minus sign in the definition of the distributional divergence cancels the sign of the outward lower normal. Thus
\[
 \langle\operatorname{div}\widetilde J,\phi\rangle
   =\lim_{\varepsilon\downarrow0}\int J_\rho(z,\varepsilon)
                                      \phi(z,\varepsilon)\,d^4z
   =-\frac{\pi^2}{40}\phi(0,0).                           \tag{2}
\]
The face error is $O(\varepsilon\,\mathrm{Lip}(\phi))$ by the finite first moment of $(1+|y|^2)^{-6}$. Equations (1) and (2) give the common-test identity
\[
             P_r+4\operatorname{div}\widetilde J
                       \longrightarrow 0 .
\]
The factor four is fixed by the source profiles. For finite lower and upper size cuts the error in this comparison, replacing the divergence by the positive-direction lower-face density, is bounded by
\[
 C\big[(r+\varepsilon)\mathrm{Lip}(\phi)+
       \|\phi\|_\infty((\varepsilon/r)^6+(r/R)^2)\big],
 \qquad 0<\varepsilon\le r\le R .
\]
This compares distributions on **moduli space**. It does not put a factor four in the microscopic supersymmetry transformation. In particular (2) is the divergence of an extended current, whereas the ordinary interior variation of the displayed smooth $x_2$ is zero. Equating either of these quantities to a renormalized local $Q_{\rm physical}x_2$ would bypass the normal, BV, action, measure and composite terms of §13. Their joint contribution in the same prescription remains open.
