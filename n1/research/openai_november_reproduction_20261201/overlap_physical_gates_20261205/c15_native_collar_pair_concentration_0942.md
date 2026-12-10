# Exact intrinsic one-link concentration for the canonical gauge collar

This controls paired draws in the **bare** single-link conditional of the declared regulator, including frustrated exteriors, and identifies the exact density cost for transferring the result to the physical positive Pfaffian conditional. It is not a C15 gate.

Use the declared [gauge weight](../../overlap_adjoint_20261205/gauge_weight.md), \(w=f*f\). On the round unit \(S^3\) representation of \(\mathrm{SU}(2)\), the single-cap profile is \(f(t)=\exp[-1/(1-C+Ct)]\) for \(t>1-1/C\), and zero otherwise, with \(C=2\cdot240^2\) and \(t\) the dot product with the cap center. The function \(g(v)=\log f(e^v)\) on its support is increasing and concave:
\[
g'(v)=\frac{Ce^v}{(1-C+Ce^v)^2},\quad
g''(v)=\frac{Ce^v(1-C-Ce^v)}{(1-C+Ce^v)^3}<0.
\]
Let \(r_f=\arccos(1-1/C)\). Take two cap centers with signed angular separation \(\theta\), \(|\theta|\le\pi\), placed at polar angles \(\pm\theta/2\) in their two-plane. Projection of uniform \(S^3\) onto the plane is uniform on the unit disk (its squared projected radius is uniform by splitting four independent radial Gaussian coordinates into two two-dimensional pairs). In disk polar coordinates, and then \(s=-\log r\), the convolution integrand is proportional to
\[
\exp[-2s+g(-s+\log\cos(\phi-\theta/2))+g(-s+\log\cos(\phi+\theta/2))].
\]
The entire nonzero support lies in the common principal branches: the two centers must be within \(2r_f\) of one another, the projected point has angular distance less than \(r_f\) from each, and the branch can be chosen around the midpoint. Conversely those branches and the two scalar inequalities \(-s+\log\cos(\phi\pm\theta/2)>\log(1-1/C)\), with \(s\ge0\), encode the actual positive support. The joint support is convex and the joint integrand is log-concave after zero extension. [Prékopa's marginal theorem](https://acta.bibl.u-szeged.hu/14411/) gives log-concavity in signed \(\theta\) on the exact interval \((-2r_f,2r_f)\) and as a zero-extended function. Its evenness implies \(\log w\) is nonincreasing on its positive radial half. The case \(\theta=0\) follows directly by the same projection onto any plane containing the common center.

Now fix any exterior with nonempty strict single-link support, and let \(v_1,\ldots,v_m\) be the actual incident staples expressed as centers for that link. Write its bare Haar density as
\[
\nu(dq)\ \propto\ \exp(\beta\sum_{j=1}^m q\cdot v_j)\prod_j w(d(q,v_j))\,dq.
\]
The support is an intersection of round balls of radius \(2r_f<\pi/2\), hence geodesically convex. Radial distance from a center is convex within the ball, since the transverse Hessian is \(\cot(d)\) on the unit sphere. Therefore the nonincreasing concave log collar contributes a concave term along geodesics. The Wilson log factor has Hessian \(-\beta(\sum_jq\cdot v_j)\) times the round metric, at most \(-c\beta\) there. No minimizer or unconstrained Wilson center is assumed to be in the support.

Write a pair as \(q=\exp_m v,\ q'=\exp_m(-v)\), using its unique midpoint. Sending \(v\to v/2\) is injective, stays in the correct support, and has volume Jacobian bounded uniformly above and below on the relevant small-distance compact domain (the pair coordinate chart extends at \(v=0\)). Strong geodesic log-concavity compares the original pair density to that at the shortened pair by a factor at most \(\exp[-c\beta\|v\|^2]\). Integrating over \(2\|v\|\ge u\) and changing variables gives the exact uniform comparison
\[
(\nu\otimes\nu)\{d(q,q')\ge u\}\le C_0 e^{-c_0\beta u^2}.
\]
This proof tolerates arbitrarily thin or off-center nonempty collar intersections.

If the complete positive native conditional is \(\mu=R\nu\), with \(R=P_{\mathrm{full}}/\mathbb E_\nu P_{\mathrm{full}}\) and the original physical normalization, Hölder gives for all fixed \(n>0,p>1\)
\[
\mathbb E_{\mu\otimes\mu}d(q,q')^{2n}\le C_{n,p}\beta^{-n}\|R\|_{L^p(\nu)}^2.
\]
For \(n=1\), the entropy variational inequality applied to \(c'\beta d(q,q')^2\) gives \(C\beta^{-1}(1+2\mathrm{Ent}_\nu R)\). These are positive density moments, not inverse moments at a Pfaffian zero. The full native signed source correlation still requires its actual Pfaffian normalization and marked tilt bound on rough exteriors. Neither this conditional comparison nor the bare estimate proves that bound or the final clock transport.
