# C07: matched interior thermal annulus removes the center singularity

Fix an arbitrary retained thermal exterior and the true one-link gauge cap \(q=c\exp(\theta\xi)\), with radius \(R=K\beta^{-1/2}\), original collar \(W\), and original radial law \(\mu\) of C07_NATIVE_RADIAL_HESSIAN_AND_COLLAR_COVARIANCE_1042.md. Write \(m(\theta)=d\mu/d\theta\). The genuine radial law has \(c_K\theta^2/R^3\le m(\theta)\le C_K\theta^2/R^3\) on \((0,R)\), not just in a quadratic replacement measure. Let \(p\) be the original real undivided signed coefficient, including actual overlap/source/contact; no sign or size estimate on it is assumed.

## Interior annulus defined entirely from the true gauge exterior

There is a unique interval \([a,b]\) of radial \(\mu\)-mass \(1/2\) for which \(\nu=2\,1_{[a,b]}\mu\) satisfies
\[
 \int \cot\theta\,d\nu=\int\cot\theta\,d\mu.
\]
Moreover \(\epsilon_K R\le a<b\le(1-\epsilon_K)R\) with fixed \(\epsilon_K>0\). To see this, put \(\theta=F^{-1}(u)\) in the true radial CDF, \(G(u)=R\cot F^{-1}(u)\), and \(M(v)=2\int_v^{v+1/2}G(u)du\). The function \(G\) is strictly decreasing and bounded by \(C_K u^{-1/3}\). Hence \(M\) is continuous and strictly decreasing on \([0,1/2]\), and its extreme values bracket \(\int_0^1 G\). The margins are uniform: \(F(Rt)\) is uniformly Lipschitz in \(t\), and \(-d(R\cot(Rt))/dt=R^2\csc^2(Rt)\ge1\), so \(G(u)-G(u+1/2)\ge c_K\) when \(0<u<1/2\). The continuity at endpoints is uniform by \(\int_E |G|\le C_K |E|^{2/3}\). The root \(v_*\) is bounded away from both endpoints and the density comparisons then give the stated uniform radial bounds. The full annular gauge law uses \(\nu\) and, conditionally at each radius, the unchanged angular density \(W/\overline W\). It is precisely the original gauge-cap law conditioned on this annulus, with a density ratio bounded by two, without an inferred Pfaffian-law mass.

## Positive kernel with an \(L^1\), not \(L^{3/2+}\), supplier

Set \(\sigma=\mu-\nu\), with both zero mass and zero \(\cot\)-moment. The same spherical Green identity as in 10:42, subtracted between the two probability laws, gives the exact identity
\[
 \mathbb E_{\rm cap,gauge}p-\mathbb E_{\rm ann,gauge}p
 =\int_0^R K(s)\overline{\Delta p}(s)\,ds
  +\int_0^R\frac{\operatorname{Cov}_{S^2}(W,p)(\theta)}{\overline W(\theta)}
       \,d\sigma(\theta),
 \quad
 K(s)=\sin^2s\int_s^R(\cot s-\cot\theta)\,d\sigma(\theta).
\]
The sign and central estimate are both explicit:
\[
   0\le K(s)/m(s)\le C_K s^2,\qquad 0<s<R.
\]
For positivity, in \(x=\cot\theta\) the signed difference of laws has signs \(+,-,+\) on the two tails and middle and vanishing mass and mean. Any convex function of \(x\) lies below its chord on the central interval and above the extended chord outside; subtracting the chord shows it has nonnegative integral against \(\sigma\). Apply this to \((\cot s-x)_+\). For the upper bound use the moment cancellations to equivalently write
\[
 K(s)=\sin^2s\int_0^s(\cot\theta-\cot s)\,d\sigma(\theta).
\]
Since \(|\sigma|=\mu\), \(0\le\cot\theta-\cot s\le 1/\theta\) on the integration interval and \(\sin^2s/m(s)\le C_KR^3\), the upper bound follows by integrating \(\theta/R^3\) from zero to \(s\). For \(s<a/2\), the two-sided density comparisons and \(\cot\theta-\cot s\ge c/\theta\) for \(0<\theta<s/2\) also give a matching \(c_Ks^2\) lower bound. Thus the coefficient mass is of order \(R^2\), and the regularity improvement over the point-center kernel is not from changing that overall scale.

Consequently the magnitude of the Hessian term is at most
\[
 C_K\,\mathbb E_{\rm cap,gauge}[\theta^2|\Delta p|]
 \le C_K\beta^{-1}\|\Delta p\|_{L^1({\rm cap,gauge})}.
\]
Angular Haar and conditional angular collar densities remain comparable on the true cap. There is no division by \(p\), nor any arbitrary total variation loss. The original centered angular covariance stays as written; its 10:42 bounds apply since \(|\sigma|=\mu\), e.g. \(O_K(\beta^{-5/2})\|\nabla p\|_\infty+O_K(\beta^{-3})\|\nabla^2p\|_\infty\), or with the original weighted even/odd finite-difference gains. In particular the positive kernel gives a one-sided Hessian transport whenever the *actual* angular Hessian has a sign, with only the separate collar covariance to control.

The comparator is a bounded-weight genuine thermal annulus rather than a single deterministic center: for original outside-link weight and actual full cap mass, this equality and the bounds hold on integration over all retained exteriors. Positivity or smallness of the original signed annular mean is still unproved. The cap/annulus adjustment is not a proof of smallness of the original complete signed numerator, its true Pfaffian normalization or the complementary exterior weight. This is a weaker local Hessian supplier, not C07 acceptance or a score increment.
