# Ward: explicit nonzero compensated second jet on a distant mirrored link pair

Keep the exact small chart and the compensated tangent of 22:42, with two parallel oriented spatial links on the identity AP exterior. Denote their starts by x,y, \(\mu\) their common direction, \(r=x-y\) their separation vector, and M the free Wilson sign mass in \(0<M<2\). Use midpoint inversion \(z\mapsto x+y+e_\mu-z\), which exchanges the oriented links with inverses. For now take the infinite identity-exterior reference and the massless free inverse \(S_0=D_0^{-1}\) in its exponentially weighted localized sense. Every expectation below is instead taken in the finite actual AP theory; the infinite kernel is a deterministic reference.

Write the two literal link derivatives of overlap \(V_x(u),V_y(v)\) at identity, with anti-Hermitian Lie generators \(T_a=-i\sigma_a/2\). Their joint zero-momentum vertex is
\[
 \widehat V_x(u)(0,0)=\widehat V_y(u)(0,0)
 =\frac{\gamma_\mu}{2M}\otimes\mathrm{ad}(u).
\]
One derivation is to sum translates of the one-link Wilson sign divided difference and differentiate the homogeneous momentum shift at p=0; the Wilson scalar term has zero derivative there. The commutator on these generators is the usual cross product, and no extra i enters its real adjoint matrix. Gapped free Wilson-sign resolvents imply a uniform bilateral exponential kernel bound for each such derivative about its link. In these anchored norms the mixed derivative \(V_{xy}(u,v)\) of the literal native D has absolute kernel sum \(O(e^{-c|r|}|u||v|)\): the Wilson stencil has no mixed link derivative, and both sign-resolvent terms contain a propagator between the two fixed-rank Wilson-link insertions, with uniform Combes–Thomas bound. Both outer resolvents retain their respective endpoint anchors. The imaginary-axis sign integral is convergent after differentiating twice.

The noncontact free massless inverse at large lattice separation z is
\[
 S_0(z)={M\over\pi^2}\frac{\gamma\cdot z}{|z|^4}+O(|z|^{-4}).
\]
Indeed in the stated convention the Fourier pole is \(-2Mi\gamma\cdot p/|p|^2\); with inverse Fourier phase \(e^{ipz}\), take minus the gradient of \(1/(4\pi^2|z|^2)\). The remainder bound follows by smooth low-momentum cutoff and dyadic integration by parts (symbol remainder is at least order zero); off a fixed low ball the symbol is smooth. Convolving with the two actual localized V kernels changes the leading kernel by \(O(|r|^{-4})\): when local offsets in the internal endpoints total less than \(|r|/2\), a first derivative of the leading continuum term and the finite first moments of the exponential anchors suffice; otherwise bound the free kernel uniformly and pay the exponential tail. It follows that the Born ordering \(V_x(u)S_0 V_y(v)\), contracted over both exterior constant legs, is
\[
 { \gamma_\mu(\gamma\cdot r)\gamma_\mu\over 4\pi^2 M |r|^4}
       \otimes \mathrm{ad}(u)\mathrm{ad}(v)
 +O(|r|^{-4}|u||v|).
\]
The reverse ordering has minus the displayed spatial spin matrix and reversed color factors. Therefore the actual mixed second derivative of the dressed \(T=\Delta D(I+S_0\Delta D)^{-1}\), after subtracting both Born orderings, is
\[
 L(u,v)=-{ \gamma_\mu(\gamma\cdot r)\gamma_\mu\over 4\pi^2 M |r|^4}
             \otimes \mathrm{ad}(u\times v)
         +O(|r|^{-4}|u||v|).
\]
The identity \([\mathrm{ad}(u),\mathrm{ad}(v)]=\mathrm{ad}(u\times v)\) uses the actual adjoint representation. There is no mixed contribution of the same order from the sign kernel, and no omitted orientation: the power tail is odd in the link order. The isolated second derivatives vanish for the exact zero jet by the inversion/GW argument of 22:42. Since \(u=(a+b)/\sqrt2,\ v=(b-a)/\sqrt2\), one has \(u\times v=a\times b\). The compensated \(X=a\partial_a\) leaves this mixed degree unchanged. In particular its leading real tensor B is nonzero for any sufficiently large separation in a fixed spatial direction and nonparallel color arguments.

For an explicit same-history readout choose \(r=R e_\nu\), and any fixed real linear functional \(\ell\) on the spin/color matrix with \(\ell(\gamma_\mu\gamma_\nu\gamma_\mu\otimes\mathrm{ad}(e_j))=\mathbf1_{j=3}\). Such a functional exists because these three nonzero matrices are real-linearly independent. In the original positive finite AP chart, the exact Wilson action Hessian is \(hI_6,\ h=3/2\), since touching plaquettes are disjoint. The exact same-history chart Laplace tensor of 22:42 now gives
\[
 \mathbb E[(\ell J_X)^2]
 =\frac{1}{18\pi^4 M^2 \beta^2 R^6}
  +O\!\left(\beta^{-2}R^{-7}+\beta^{-3}
        +(N^{-3}+|m|)\beta^{-3/2}+(N^{-3}+|m|)^2\beta^{-1}\right).
\]
There are two distinct-color ordered components of \(a\times b\), so the coefficient before simplifying is \(2(4\pi^2M)^{-2}h^{-2}\). The local Pfaffian chart estimates and Taylor constants are uniform in the separation: take the sum of the two fixed anchor weights, whose total is uniformly bounded; the uniform bounded free kernel and fixed small boxes control the localized inverse, orientation and derivatives. AP free comparison between these anchors still has error \(O(N^{-3})\) when \(R\le N/4\) (choose the coordinate lift avoiding the seam around both links); all deterministic gapped sign terms obey exponential image bounds. The same existing \(O(|m|)\) localized comparison suffices for \(m=O(N^{-1})\). Odd density corrections to fifth total chart degree integrate to zero as before. Thus the leading paired signal is strictly positive for large fixed \(R\) and sufficiently large N, or jointly \(1\ll R\ll\beta^{1/6}\) at \(\beta=4\log N\). No claim of a relative bound at macroscopic R, where isolated cubic chart terms and the finite-mass comparison would need refinement. No replacement of the squared original physical mark by a product of independent averages; no ambient Ward decomposition or score claim.
